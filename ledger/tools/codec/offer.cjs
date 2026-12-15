// Synthetic Offer objects built independently from the fixture inputs.
// No input to encode(), including directory addresses, comes from Lean.
const fs = require('node:fs')
const path = require('node:path')
const {createHash} = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')

const dir = process.argv[2] || path.resolve(__dirname,'../../evidence')
const expected = fs.readFileSync(path.join(dir,'offer-bytes.txt'),'utf8').trim().split(/\r?\n/)
const bytes = (n,width) => {
  const hex = BigInt(n).toString(16)
  assert(hex.length <= 2*width && hex[0] !== '-')
  return Buffer.from(hex.padStart(2*width,'0'),'hex')
}
const hex = b => b.toString('hex').toUpperCase()
const cat = (...args) => Buffer.concat(args)
const hash = b => createHash('sha512').update(b).digest().subarray(0,32)
const account = n => bytes(n,20)
const address = n => encodeAccountID(account(n))
const index = (prefix,...parts) => cat(bytes(prefix,2),...parts)
const domainInput = index(0x6d,account(7),bytes(19,4))
const domain = hash(domainInput)
const who = account(42)
const ownerInput = index(0x4f,who)
const owner = hash(ownerInput)
const results = [domainInput,domain]
const one = 85n*(2n**56n)+10n**15n
const memberRate = 79n*(2n**56n)+10n**15n
const u64max = 2n**64n-1n
const mptMax = 2n**63n-1n
const usd = {currency:cat(Buffer.alloc(12),Buffer.from('USD'),Buffer.alloc(5)),
  issuer:account(84),amount:{value:'1',issuer:address(84),currency:'USD'}}
const xrp = {currency:Buffer.alloc(20),issuer:account(0),amount:'1000000'}
function token(seq,issuer,value) {
  const id = cat(bytes(seq,4),account(issuer))
  return {id,amount:{value:value.toString(),mpt_issuance_id:hex(id)}}
}
const alpha = token(13,21,1)
function page(root,n) {
  if (BigInt(n) === 0n) return [root]
  const input = index(0x64,root,bytes(n,8))
  return [input,hash(input)]
}
function book(p,g,d,rate,node) {
  const body = p.id ? (g.id ? cat(Buffer.from([3]),p.id,g.id) :
    cat(Buffer.from([2]),p.id,g.currency,g.issuer)) :
    (g.id ? cat(Buffer.from([1]),p.currency,g.id,p.issuer) :
      cat(p.currency,g.currency,p.issuer,g.issuer))
  const input = index(0x42,body,d || Buffer.alloc(0))
  const digest = hash(input)
  const high = digest.subarray(0,24)
  const base = cat(high,Buffer.alloc(8))
  const key = cat(high,bytes(rate,8))
  return {fields:{BookDirectory:hex(key),BookNode:hex(bytes(node,8))},
    buffers:[input,digest,base,key,...page(key,node)]}
}
function check(seq,p,g,flags,ownerPage,bookPage,hybrid,sponsor) {
  const input = index(0x6f,who,bytes(seq,4))
  const primary = book(p,g,hybrid ? domain : undefined,hybrid ? memberRate : one,bookPage)
  const secondary = hybrid ? book(p,g,undefined,memberRate,0) : null
  const row = {
    LedgerEntryType:'Offer',Flags:flags,Sequence:seq,
    PreviousTxnLgrSeq:hybrid ? 103 : 103+seq,
    PreviousTxnID:hex(bytes(hybrid ? 4 : 4+seq,32)),
    OwnerNode:hex(bytes(ownerPage,8)),Account:encodeAccountID(who),
    TakerPays:p.amount,TakerGets:g.amount,...primary.fields
  }
  if (sponsor) row.Sponsor = address(sponsor)
  if (secondary) {
    assert.notEqual(primary.fields.BookDirectory,secondary.fields.BookDirectory)
    row.DomainID = hex(domain)
    row.Expiration = 1200
    row.AdditionalBooks = [{Book:secondary.fields}]
  }
  const b = encode(row)
  assert.deepEqual(decode(b),row)
  results.push(Buffer.from(b,'hex'),input,hash(input),ownerInput,owner,...page(owner,ownerPage),
    ...primary.buffers,...(secondary ? secondary.buffers : []))
  return b.length/2
}
const lengths = [
  check(12,usd,xrp,0x40000,0,0,true),
  check(13,usd,alpha,0,0,0,false),
  check(14,alpha,usd,0x30000,2,9,false,7),
  check(15,token(13,21,mptMax),token(4294967295,12,mptMax),0x20000,u64max,u64max,false)
]
assert.deepEqual(lengths,[270,208,231,193])
assert.equal(results.length,55)
assert.equal(results.length,expected.length)
results.forEach((result,i)=>assert.equal(hex(result),expected[i],'Offer buffer '+(i+1)))
console.log('PASS 55 Offer buffers, 4 rows, all four book tag cases, distinct hybrid directories')

