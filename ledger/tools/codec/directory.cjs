// Synthetic DirectoryNode rows, including both of the member offer's books.
const fs = require('node:fs')
const path = require('node:path')
const {createHash} = require('node:crypto')
const assert = require('node:assert/strict')
const {encode,decode} = require('ripple-binary-codec')
const {encodeAccountID} = require('ripple-address-codec')
const dir = process.argv[2] || path.resolve(__dirname,'../../evidence')
const expected = fs.readFileSync(path.join(dir,'directory-bytes.txt'),'utf8').trim().split(/\r?\n/)
const bytes = (n,width) => {
  const h = BigInt(n).toString(16)
  assert(h.length <= 2*width && h[0] !== '-')
  return Buffer.from(h.padStart(2*width,'0'),'hex')
}
const hex = b => b.toString('hex').toUpperCase()
const cat = (...args) => Buffer.concat(args)
const hash = (tag,...data) =>
  createHash('sha512').update(cat(bytes(tag,2),...data)).digest().subarray(0,32)
const account = n => bytes(n,20)
const u64 = n => hex(bytes(n,8))
const u256 = n => hex(bytes(n,32))
const owner = hash(0x4f,account(42))
const offer = seq => hex(hash(0x6f,account(42),bytes(seq,4)))
const domain = hash(0x6d,account(7),bytes(19,4))
const memberRate = 79n*(2n**56n)+10n**15n
const one = 85n*(2n**56n)+10n**15n
const max = 2n**64n-1n
const usd = {currency:cat(Buffer.alloc(12),Buffer.from('USD'),Buffer.alloc(5)),issuer:account(84)}
const xrp = {currency:Buffer.alloc(20),issuer:account(0)}
const alpha = {id:cat(bytes(13,4),account(21))}
const beta = {id:cat(bytes(4294967295,4),account(12))}
const owned = {Owner:encodeAccountID(account(42))}
const results = []
function row(root,page,ids,extra) {
  const key = BigInt(page) === 0n ? root : hash(0x64,root,bytes(page,8))
  const value = {LedgerEntryType:'DirectoryNode',Flags:0,RootIndex:hex(root),Indexes:ids,...extra}
  const packed = encode(value)
  const vector = encode({Indexes:ids})
  assert.deepEqual(decode(packed),value)
  assert.deepEqual(decode(vector),{Indexes:ids})
  assert.equal(vector.length/2,32*ids.length+(ids.length<=6 ? 3 : 4))
  results.push(hex(key),vector,packed)
}
function describe(side,asset) {
  if (asset.id) return {[side+'MPT']:hex(asset.id)}
  return {[side+'Currency']:hex(asset.currency),[side+'Issuer']:hex(asset.issuer)}
}
function book(seq,p,g,d,rate,page,previous) {
  const body = p.id ? (g.id ? cat(Buffer.from([3]),p.id,g.id) :
    cat(Buffer.from([2]),p.id,g.currency,g.issuer)) :
    (g.id ? cat(Buffer.from([1]),p.currency,g.id,p.issuer) :
      cat(p.currency,g.currency,p.issuer,g.issuer))
  const key = cat(hash(0x42,body,d || Buffer.alloc(0)).subarray(0,24),bytes(rate,8))
  const extra = {ExchangeRate:u64(rate),...describe('TakerPays',p),...describe('TakerGets',g)}
  if (d) extra.DomainID = hex(d)
  if (previous) extra.IndexPrevious = u64(previous)
  row(key,page,[offer(seq)],extra)
  return hex(key)
}
row(owner,0,[offer(12)],owned)
const primary = book(12,usd,xrp,domain,memberRate,0)
const secondary = book(12,usd,xrp,undefined,memberRate,0)
assert.notEqual(primary,secondary)
book(13,usd,alpha,undefined,one,0)
book(14,alpha,usd,undefined,one,9,3)
book(15,alpha,beta,undefined,one,max,max-1n)
row(owner,2,[offer(14)],{...owned,PreviousTxnLgrSeq:117,PreviousTxnID:u256(18),
  Sponsor:encodeAccountID(account(7)),IndexPrevious:u64(0),IndexNext:u64(0)})
for (const n of [0,6,7,32]) row(owner,0,Array.from({length:n},(_,i)=>u256(i)),owned)
const nft = {LedgerEntryType:'DirectoryNode',Flags:0,RootIndex:u256(10),
  NFTokenID:u256(11),Indexes:[u256(12)]}
const packedNFT = encode(nft)
assert.deepEqual(decode(packedNFT),nft)
results.push(packedNFT)
const addresses = [primary,secondary,hex(owner),offer(12)]
const unique = new Set(addresses).size === addresses.length
assert(unique)
results.push(...addresses,unique ? '01' : '00')
assert.equal(results.length,39)
assert.equal(results.length,expected.length)
results.forEach((result,i)=>assert.equal(result,expected[i],'Directory buffer '+(i+1)))
console.log('PASS 39 DirectoryNode buffers, 12 rows, 11 page addresses, 11 index fields, four distinct keys and separation bit')

