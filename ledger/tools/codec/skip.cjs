// Offline cross-check for SkipFixture.lean. All inputs are public test values.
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

const pub = 'ED866C9BE76E01F00A28491D90C32362B49966D29314446B1174FCEC0684BFF17B'
const accounts = [sha('ripemd160',sha('sha256',buf(pub))),buf('22EFB14FF23993D7D96139A3A3507F974C12D034')]
const keys = accounts.map(id=>half(buf('0061'),id))
const signed = {TransactionType:'Payment',Sequence:1,Amount:'1000000',Fee:'12',SigningPubKey:pub,
  Account:encodeAccountID(accounts[0]),Destination:encodeAccountID(accounts[1])}
const sig = 'F7CEA79BCF8CC306A2EB58037069F9CD59FB8CD010FE2B2A83DAF4A489E4A07D5EEB995EA2967CCBE5B1444E15767ED72404F8EDAD6CB2AE6301ED500AD08B00'
const key = crypto.createPublicKey({format:'der',type:'spki',
  key:cat(buf('302a300506032b6570032100'),buf(pub).subarray(1))})
assert(crypto.verify(null,buf(encodeForSigning(signed)),key,buf(sig)))
const tx = wire({...signed,TxnSignature:sig})
const txID = half(tag('TXN'),tx)
const initial = accounts.map((id,i)=>({LedgerEntryType:'AccountRoot',Account:encodeAccountID(id),
  Flags:i?65536:0,Sequence:i?3:1,OwnerCount:0,Balance:i?'2000000':'4000000',
  PreviousTxnLgrSeq:99,PreviousTxnID:hex(numberID(101+i))}))
const accountRows = rows => rows.map((x,i)=>[keys[i],wire(x)])

function payment(height) {
  const next = initial.map((old,i)=>({...old,Flags:0,
    Balance:String(Number(old.Balance)+(i?Number(signed.Amount):-Number(signed.Amount)-Number(signed.Fee))),
    Sequence:old.Sequence+(i?0:1),PreviousTxnID:hex(txID),PreviousTxnLgrSeq:height}))
  const nodes = next.map((row,i)=>{
    const {LedgerEntryType,PreviousTxnLgrSeq,PreviousTxnID,...FinalFields} = row
    const p = initial[i]
    const PreviousFields = Object.fromEntries(Object.keys(FinalFields)
      .filter(k=>FinalFields[k]!==p[k]).map(k=>[k,p[k]]))
    return {ModifiedNode:{LedgerEntryType,LedgerIndex:hex(keys[i]),PreviousFields,FinalFields,
      PreviousTxnID:p.PreviousTxnID,PreviousTxnLgrSeq:p.PreviousTxnLgrSeq}}
  })
  nodes.sort((a,b)=>Buffer.compare(buf(a.ModifiedNode.LedgerIndex),buf(b.ModifiedNode.LedgerIndex)))
  const meta = wire({TransactionIndex:0,TransactionResult:'tesSUCCESS',AffectedNodes:nodes})
  const payload = cat(frame(tx),frame(meta))
  return {next:accountRows(next),meta,payload,root:merkle([[txID,half(tag('SND'),payload,txID)]])}
}

const hashes = (last,list) => wire({LedgerEntryType:'LedgerHashes',Flags:0,
  LastLedgerSequence:last,Hashes:list.map(hex)})
const records = []
function replay(n) {
  const rk = half(buf('0073'))
  const hk = half(buf('0073'),be(n>>>16,4))
  const past = Array.from({length:n-1},(_,i)=>numberID(i+1))
  const old = hashes(n-1,past)
  const pages = n>256 ? [[hk,hashes(256,[numberID(256)])]] : []
  const before = [[rk,old],...pages]
  const priorRoot = state([...accountRows(initial),...before])
  const parent = header(n,6000000,past.at(-1),zero,priorRoot,1000)
  const id = half(parent)
  const paid = payment(n+1)
  const control = state([...paid.next,...before])
  const chain = [...past,id].slice(-256)
  const recent = hashes(n,chain)
  const updated = n%256===0 ? [[hk,hashes(n,[id])]] : pages
  const root = state([...paid.next,[rk,recent],...updated])
  assert(!control.equals(root))
  if (n===257) {
    assert.equal(chain.length,256)
    assert(chain[0].equals(numberID(2)))
  }
  const child = header(n+1,6000000-Number(signed.Fee),id,paid.root,root,1010)
  records.push(rk,hk,old,...pages.map(x=>x[1]),priorRoot,parent,id,...paid.next.map(x=>x[1]),
    paid.meta,paid.payload,recent,...updated.map(x=>x[1]),control,root,paid.root,child,half(child))
}
for (const seq of [99,256,257]) replay(seq)
const lines = fs.readFileSync(path.join(dir,'skip-bytes.txt'),'utf8').trim().split(/\r?\n/)
assert.equal(lines.length,records.length)
for (const [i,expected] of records.entries()) {
  assert(lines[i]===hex(expected),'Lean skip buffer '+(i+1)+' differs from JS')
}
console.log('PASS',records.length,'Lean buffers, recent update, history creation, eviction, three child headers')
