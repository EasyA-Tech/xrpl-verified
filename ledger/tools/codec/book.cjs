// Offline cross-check for BookExport.lean. Uses the same public identity and history helpers as history.cjs.
const fs = require('node:fs')
const path = require('node:path')
const crypto = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode,encodeForSigning} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname, '../../evidence')
const hex = x => x.toString('hex').toUpperCase()
const buf = x => Buffer.from(x,'hex')
const cat = (...xs) => Buffer.concat(xs)
const sha = (name,bytes) => crypto.createHash(name).update(bytes).digest()
const half = (...xs) => sha('sha512',cat(...xs)).subarray(0,32)
const be = (n,width) => buf(BigInt(n).toString(16).padStart(width*2,'0'))
const tag = x => Buffer.from(x+'\0','ascii')
const zero = Buffer.alloc(32)
const numberID = n => be(n,32)
function wire(obj) {
  const bytes = encode(obj)
  assert.deepEqual(decode(bytes),obj)
  return buf(bytes)
}
function frame(x) {
  assert(x.length<=12480)
  return cat(x.length<=192 ? be(x.length,1) : be(0xc100+x.length-193,2),x)
}
function merkle(leaves,depth=0) {
  assert(depth<64)
  const buckets = Array.from({length:16},()=>[])
  for (const [k,v] of leaves) buckets[parseInt(hex(k)[depth],16)].push([k,v])
  return half(tag('MIN'),...buckets.map(xs=>
    xs.length===0 ? zero : xs.length===1 ? xs[0][1] : merkle(xs,depth+1)))
}
const state = entries => merkle(entries.map(([k,x])=>[k,half(tag('MLN'),x,k)]))
const header = (n,drops,parent,tx,root,time) => cat(tag('LWR'),be(n,4),be(drops,8),
  parent,tx,root,be(time-10,4),be(time,4),Buffer.of(10,0))

const data = JSON.parse(fs.readFileSync(path.join(dir,'account-decoded.json'),'utf8'))
const [a,b] = data.keys.map(({id,account})=>{
  assert.equal(encodeAccountID(buf(id)),account)
  return {account,index:half(buf('0061'),buf(id))}
})
assert.equal(data.payments.length,2)
const payments = data.payments.map(({packet,id}) => {
  const {TxnSignature,...fields} = packet
  const pub = buf(fields.SigningPubKey)
  assert.equal(pub[0],0xed)
  assert.equal(fields.Account,a.account)
  assert.equal(fields.Destination,b.account)
  assert.equal(encodeAccountID(sha('ripemd160',sha('sha256',pub))),a.account)
  const key = crypto.createPublicKey({format:'der',type:'spki',
    key:cat(buf('302a300506032b6570032100'),pub.subarray(1))})
  assert(crypto.verify(null,buf(encodeForSigning(fields)),key,buf(TxnSignature)))
  const bytes = wire(packet)
  assert.equal(hex(half(tag('TXN'),bytes)),id)
  return {packet,wire:bytes,id:buf(id)}
})
const accountRows = rows => rows.map((x,i)=>[[a,b][i].index,wire(x)])
const hashes = (last,list) => wire({LedgerEntryType:'LedgerHashes',Flags:0,
  LastLedgerSequence:last,Hashes:list.map(hex)})
const fee = wire({LedgerEntryType:'FeeSettings',Flags:0,BaseFeeDrops:'10',
  ReserveBaseDrops:'1000000',ReserveIncrementDrops:'200000'})
const fk = half(buf('0065'))
const rk = half(buf('0073'))

const records = []
for (const p of payments) records.push(p.wire,p.id)
const proposed = merkle(payments.map(p=>[p.id,p.id]))
records.push(proposed)
let accounts = [a,b].map(({account},i)=>({
  LedgerEntryType:'AccountRoot',Account:account,Flags:i?65536:0,Sequence:i?3:1,
  OwnerCount:0,Balance:i?'2000000':'4000000',PreviousTxnLgrSeq:99,PreviousTxnID:hex(numberID(101+i))}))
const past = Array.from({length:254},(_,i)=>numberID(i+1))
const initial = state([...accountRows(accounts),[fk,fee],[rk,hashes(254,past)]])
const parent = header(255,6000000,past.at(-1),zero,initial,1000)
records.push(parent,half(parent))

const leaves = []
let drops = 6000000
for (const [index,{packet,wire:raw,id}] of payments.entries()) {
  const [src,dst] = accounts.map(x=>({...x}))
  assert.equal(src.Sequence,packet.Sequence)
  assert.equal(packet.TransactionType,'Payment')
  src.Sequence++
  src.Balance = String(Number(src.Balance)-Number(packet.Amount)-Number(packet.Fee))
  dst.Balance = String(Number(dst.Balance)+Number(packet.Amount))
  dst.Flags &= 0xfffeffff
  drops -= Number(packet.Fee)
  const next = [src,dst]
  const nodes = next.map((now,i)=>{
    now.PreviousTxnID = hex(id)
    now.PreviousTxnLgrSeq = 256
    const {LedgerEntryType,PreviousTxnID,PreviousTxnLgrSeq,...FinalFields} = now
    const old = accounts[i]
    const PreviousFields = Object.fromEntries(Object.keys(FinalFields)
      .filter(k=>old[k]!==now[k]).map(k=>[k,old[k]]))
    return {ModifiedNode:{LedgerEntryType,LedgerIndex:hex([a,b][i].index),FinalFields,PreviousFields,
      PreviousTxnID:old.PreviousTxnID,PreviousTxnLgrSeq:old.PreviousTxnLgrSeq}}
  })
  nodes.sort((l,r)=>Buffer.compare(buf(l.ModifiedNode.LedgerIndex),buf(r.ModifiedNode.LedgerIndex)))
  const metadata = wire({TransactionIndex:index,TransactionResult:'tesSUCCESS',AffectedNodes:nodes})
  const payload = cat(frame(raw),frame(metadata))
  records.push(metadata,payload)
  leaves.push([id,half(tag('SND'),payload,id)])
  accounts = next
}
assert.equal(drops,5999976)
assert.deepEqual(accounts.map(r=>r.Balance),['2949976','3050000'])
const rows = accountRows(accounts)
const next = hashes(255,[...past,half(parent)])
const root = state([...rows,[fk,fee],[rk,next]])
const committed = merkle(leaves)
assert(!proposed.equals(committed))
const child = header(256,drops,half(parent),committed,root,1010)
records.push(...rows.map(([k,payload])=>payload),fee,next,root,committed,child,half(child))
const lines = fs.readFileSync(path.join(dir,'book-bytes.txt'),'utf8').trim().split(/\r?\n/)
assert.equal(records.length,19)
assert.equal(lines.length,records.length)
for (const [i,expected] of records.entries()) {
  assert(lines[i]===hex(expected),'two-payment buffer '+(i+1)+' differs from JS')
}
console.log('PASS',records.length,'Lean buffers, two Ed25519 packets, proposed set and metadata roots, one child')
