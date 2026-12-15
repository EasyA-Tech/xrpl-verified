// Offline cross-check for PayExport.lean. All inputs are public test values.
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
const hk = half(buf('0073'),be(0,4))
const records = []

function perform(old,payment,paid,height) {
  const next = old.map(r=>({...r}))
  const src = next[0], dst = next[1]
  assert.equal(payment.packet.Sequence,src.Sequence)
  const amount = paid ? Number(payment.packet.Amount) : 0
  src.Balance = String(Number(src.Balance)-12-amount)
  src.Sequence++
  if (paid) {
    dst.Balance = String(Number(dst.Balance)+amount)
    dst.Flags &= 0xfffeffff
  }
  const list=[0,...(paid?[1]:[])]
  const changed=list.map(i=>{
    const prev=old[i], cur=next[i]
    cur.PreviousTxnID = hex(payment.id)
    cur.PreviousTxnLgrSeq = height
    const {LedgerEntryType,PreviousTxnID,PreviousTxnLgrSeq,...FinalFields} = cur
    const PreviousFields=Object.fromEntries(Object.keys(FinalFields)
      .filter(f=>prev[f]!==cur[f]).map(f=>[f,prev[f]]))
    return {ModifiedNode:{LedgerEntryType,PreviousTxnID:prev.PreviousTxnID,
      PreviousTxnLgrSeq:prev.PreviousTxnLgrSeq,LedgerIndex:hex([a,b][i].index),PreviousFields,FinalFields}}
  })
  changed.sort((x,y)=>Buffer.compare(buf(x.ModifiedNode.LedgerIndex),buf(y.ModifiedNode.LedgerIndex)))
  const metadata = {TransactionIndex:0,TransactionResult:paid?'tesSUCCESS':'tecINVARIANT_FAILED',AffectedNodes:changed}
  const meta = wire(metadata)
  const payload = cat(frame(payment.wire),frame(meta))
  const leaf = [payment.id,half(tag('SND'),payload,payment.id)]
  return {next,metadata,meta,payload,leaf}
}

function replay(seq,firstEnforced) {
  let rows = [a,b].map(({account},i)=>({LedgerEntryType:'AccountRoot',Account:account,
    Flags:i ? 65536 : 0,Sequence:i ? seq : 1,OwnerCount:0,Balance:i ? '2000000' : '4000000',
    PreviousTxnLgrSeq:99,PreviousTxnID:hex(numberID(101+i))}))
  let past = Array.from({length:254},(_,i)=>numberID(i+1))
  let origin = state([...accountRows(rows),[fk,fee],[rk,hashes(254,past)]])
  let parent = header(255,6000000,past.at(-1),zero,origin,1000)
  records.push(parent,half(parent))
  for (const [i,p] of payments.entries()) {
    const height = 256+i
    const paid = rows[1].Sequence !== 0 || (i===0 && !firstEnforced)
    const posted = perform(rows,p,paid,height)
    rows = posted.next
    const hash = half(parent)
    past.push(hash)
    const recent = hashes(height-1,past.slice(-256))
    const pages = i===1 ? [[hk,hashes(256,[hash])]] : []
    const accounts = accountRows(rows)
    const ar = state([...accounts,[fk,fee],[rk,recent],...pages])
    const tr = merkle([posted.leaf])
    const child = header(height,6000000-12*(i+1),hash,tr,ar,1010+10*i)
    records.push(...accounts.map(r=>r[1]),fee,recent,...pages.map(r=>r[1]),
      posted.meta,posted.payload,ar,tr,child,half(child))
    parent = child
  }
}

replay(3,true)
replay(0,false)
replay(0,true)
const lines = fs.readFileSync(path.join(dir,'signed-history.txt'),'utf8').trim().split(/\r?\n/)
assert.equal(records.length,69)
assert.equal(lines.length,records.length)
for (const [i,expected] of records.entries()) {
  assert(lines[i]===hex(expected),'signed history buffer '+(i+1)+' differs from JS')
}
console.log('PASS',records.length,'Lean buffers, six children, three histories, two signed packets')
