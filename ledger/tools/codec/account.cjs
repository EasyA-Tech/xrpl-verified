// Offline interoperability check using publicly reproducible test material.
// Neither derived account should ever be used to hold funds.
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
const crypto = require('node:crypto')
const {encode,decode,encodeForSigning} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname, '../../evidence')
const buffer = s => Buffer.from(s,'hex')
const hex = b => b.toString('hex').toUpperCase()
const cat = (...a) => Buffer.concat(a)
const sha = (name,b) => crypto.createHash(name).update(b).digest()
const hash = (...a) => sha('sha512',cat(...a)).subarray(0,32)
const tag = s => Buffer.from(s+'\0','ascii')
const be = (n,width) => buffer(BigInt(n).toString(16).padStart(width*2,'0'))
const zero = Buffer.alloc(32)

function identity(which) {
  const seed = sha('sha256',Buffer.from('XRPL offline public verification fixture '+which))
  const privateKey = crypto.createPrivateKey({format:'der',type:'pkcs8',
    key:cat(buffer('302e020100300506032b657004220420'),seed)})
  const publicKey = crypto.createPublicKey(privateKey)
  const key = cat(buffer('ed'),publicKey.export({format:'der',type:'spki'}).subarray(-32))
  const id = sha('ripemd160',sha('sha256',key))
  return {privateKey,publicKey,key,id,address:encodeAccountID(id),index:hash(buffer('0061'),id)}
}
const a = identity('source'), b = identity('destination')
function sign(seq,amount) {
  const fields = {TransactionType:'Payment',Sequence:seq,Amount:String(amount),Fee:'12',
    SigningPubKey:hex(a.key),Account:a.address,Destination:b.address}
  const signing = buffer(encodeForSigning(fields))
  const sig = crypto.sign(null,signing,a.privateKey)
  assert(crypto.verify(null,signing,a.publicKey,sig))
  const badMessage = Buffer.from(signing)
  badMessage[15] ^= 1
  const badSignature = Buffer.from(sig)
  badSignature[31] ^= 1
  assert(!crypto.verify(null,badMessage,a.publicKey,sig))
  assert(!crypto.verify(null,signing,a.publicKey,badSignature))
  assert(!crypto.verify(null,signing,b.publicKey,sig))
  const packet = {...fields,TxnSignature:hex(sig)}
  const wire = buffer(encode(packet))
  assert.deepEqual(decode(hex(wire)),packet)
  return {signing,sig,wire,id:hash(tag('TXN'),wire),packet}
}
const first = sign(1,1000000), second = sign(2,50000)
const row = (who,seq,value,flags,prev) => ({
  LedgerEntryType:'AccountRoot',Account:who.address,Flags:flags,Sequence:seq,
  OwnerCount:0,Balance:String(value),PreviousTxnLgrSeq:99,PreviousTxnID:hex(be(prev,32))
})
const original = [row(a,1,4000000,0,101),row(b,3,2000000,65536,102)]
const serialize = obj => {
  const binary = encode(obj)
  assert.deepEqual(decode(binary),obj)
  return buffer(binary)
}
function merkle(list,depth=0) {
  assert(depth<64)
  const nodes = Array.from({length:16},(_,i)=>{
    const entries=list.filter(([k])=>parseInt(hex(k)[depth],16)===i)
    return entries.length===0 ? zero : entries.length===1 ? entries[0][1] : merkle(entries,depth+1)
  })
  return hash(tag('MIN'),...nodes)
}
const state = rows => merkle(rows.map((r,i)=>{
  const k = [a,b][i].index
  return [k,hash(tag('MLN'),serialize(r),k)]
}))
function framed(data) {
  assert(data.length<=12480)
  let n=data.length
  if (n<=192) return cat(Buffer.of(n),data)
  n-=193
  return cat(Buffer.of(193+(n>>8),n&255),data)
}
const header = (seq,drops,parent,tx,state,t) => cat(tag('LWR'),be(seq,4),be(drops,8),
  parent,tx,state,be(t-10,4),be(t,4),Buffer.of(10,0))
const parent = header(99,6000000,zero,zero,state(original),1000)
function perform(old,payment,paid,index) {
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
    cur.PreviousTxnLgrSeq = 100
    const {LedgerEntryType,PreviousTxnID,PreviousTxnLgrSeq,...FinalFields} = cur
    const PreviousFields=Object.fromEntries(Object.keys(FinalFields)
      .filter(f=>prev[f]!==cur[f]).map(f=>[f,prev[f]]))
    return {ModifiedNode:{LedgerEntryType,PreviousTxnID:prev.PreviousTxnID,
      PreviousTxnLgrSeq:prev.PreviousTxnLgrSeq,LedgerIndex:hex([a,b][i].index),PreviousFields,FinalFields}}
  })
  changed.sort((x,y)=>Buffer.compare(buffer(x.ModifiedNode.LedgerIndex),buffer(y.ModifiedNode.LedgerIndex)))
  const metadata = {TransactionIndex:index,TransactionResult:paid?'tesSUCCESS':'tecINVARIANT_FAILED',AffectedNodes:changed}
  const meta = serialize(metadata)
  const payload = cat(framed(payment.wire),framed(meta))
  const leaf = [payment.id,hash(tag('SND'),payload,payment.id)]
  return {next,metadata,meta,payload,leaf}
}
const success=perform(original,first,true,0), reset=perform(original,first,false,0)
const again=perform(success.next,second,true,1)
const mixed=perform(success.next,second,false,1)
function outcome(z,leaves) {
  const sr=state(z.next), tr=merkle(leaves)
  const child=header(100,6000000-12*leaves.length,hash(parent),tr,sr,1010)
  return [...z.next.map(serialize),z.meta,z.payload,sr,tr,child,hash(child)]
}
const records=[a.id,b.id,a.index,b.index,first.wire,first.signing,first.id,
  ...original.map(serialize),state(original),parent,hash(parent),
  ...outcome(success,[success.leaf]),...outcome(reset,[reset.leaf]),
  second.wire,second.signing,second.id,
  ...outcome(again,[success.leaf,again.leaf]),...outcome(mixed,[success.leaf,mixed.leaf])]
const summary = {keys:[a,b].map(w=>({account:w.address,id:hex(w.id),index:hex(w.index)})),
  payments:[first,second].map(p=>({id:hex(p.id),packet:p.packet})),parent:hex(hash(parent)),
  outcomes:[success,reset,again,mixed].map((z,i)=>({
    trace:['paid','charged','paid then paid','paid then charged'][i],
    balances:z.next.map(n=>n.Balance),metadataBytes:z.meta.length,
    stateRoot:hex(records[[16,24,35,43][i]]),transactionRoot:hex(records[[17,25,36,44][i]]),
    headerHash:hex(records[[19,27,38,46][i]]),lastMetadata:z.metadata}))}
const arrays=JSON.parse('['+fs.readFileSync(path.join(dir,'account-bytes.txt'),'utf8').trim().replace(/\]\s*\[/g,'],[')+']')
assert.equal(arrays.length,records.length)
for (const [i,expected] of records.entries()) assert.deepEqual(arrays[i],[...expected],'record '+i)
assert.deepEqual(JSON.parse(fs.readFileSync(path.join(dir,'account-decoded.json'),'utf8')),summary)
console.log('PASS',records.length,'Lean buffers, two Ed25519 signatures, six negative signature checks, four child headers')
