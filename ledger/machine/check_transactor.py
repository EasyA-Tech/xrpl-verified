"""Independent selection, eligibility, mutation and fee postconditions."""
from pathlib import Path
import hashlib, json, struct, sys
import z3 as z
from z3 import And, Or, Not, If, Extract
from verify import Image, query, flag, sx, bv, demand

def first(cases, default=0):
    def term(x):
        return bv(x) if isinstance(x, int) else x
    result = term(default)
    for condition, answer in reversed(cases):
        result = If(condition, term(answer), result)
    return result

def contracts():
    w = z.BitVec('observation',64)
    def bit(i):
        return Extract(i,i,w) == 1
    seq, ticket, acct, ledger, last, count, cleanup, sf = z.BitVecs(
        'txSequence ticket accountSequence ledger lastLedger ticketCount cleanup sponsorFlags',32)
    exists, haveTicket, live, cosign, proposal, match = [bit(i) for i in range(6)]
    useTicket = And(seq==0, haveTicket)
    args = [w,sx(seq),sx(ticket)]
    yield 'seq_value', args, sx(If(useTicket,ticket,seq))
    yield 'seq_ticket', args, flag(useTicket)
    yield 'check_seq', args+[sx(acct)], first([
        (Not(exists),-96),
        (And(haveTicket,seq!=0),-263),
        (And(Not(useTicket),z.UGT(seq,acct)),-92),
        (And(Not(useTicket),z.ULT(seq,acct)),-190),
        (And(useTicket,z.UGE(ticket,acct)),-88),
        (And(useTicket,Not(live)),-180),
        (And(useTicket,cosign,proposal,Not(match)),-82)])
    yield 'check_prior', [w,sx(ledger),sx(last)], first([
        (Not(exists),-96), (And(bit(6),Not(bit(7))),-189),
        (And(bit(8),z.UGT(ledger,last)),-187), (bit(9),-198)])
    args = args+[sx(acct),sx(count),sx(cleanup)]
    removed = And(useTicket,live,bit(10))
    erased = And(removed,exists,bit(11))
    deleteProposal = And(erased,cosign,proposal)
    yield 'consume_code', args, first([
        (And(useTicket,Not(erased)),-195),(deleteProposal,sx(cleanup))])
    yield 'consume_seq', args, sx(If(useTicket,acct,seq+1))
    yield 'consume_count', args, sx(If(erased,count-1,count))
    yield 'consume_present', args, flag(And(bit(11),Not(And(erased,count==1))))
    yield 'consume_erase', args, flag(erased)
    yield 'consume_cleanup', args, flag(deleteProposal)
    yield 'consume_owner', args, flag(erased)
    yield 'consume_dir', args, flag(removed)
    args = [w,sx(sf)]
    sponsored = And(bit(12),Extract(0,0,sf)==1)
    delegated = bit(13)
    funded = And(sponsored,bit(14))
    ordinary = If(delegated,bv(2),bv(1))
    payer = If(sponsored,bv(3),ordinary)
    yield 'payer_id', args, payer
    yield 'tx_payer', args, payer
    yield 'payer_type', args, first([(funded,3),(sponsored,2),(delegated,1)])
    yield 'payer_key', args, If(funded,ordinary+3,payer)
    yield 'payer_field', args, flag(funded)
    balance, fee, reserve, cap = z.BitVecs('balance fee reserve cap',64)
    args = args+[balance,fee,reserve,cap]
    row, present, limited, opened = [bit(i) for i in range(15,19)]
    amount = If(present,balance,bv(0))
    remaining = amount-fee
    prefundLimit = If(And(limited,cap<amount),cap,amount)
    free = If(amount>reserve,amount-reserve,bv(0))
    spendable = If(funded,prefundLimit,free)
    short = And(sponsored,fee>spendable)
    invalid = And(Not(present),Not(funded))
    update = And(row,fee!=0,Not(invalid),Not(short))
    yield 'fee_code', args, first([
        (Not(row),-192), (fee==0,0), (invalid,-192),
        (And(short,Not(opened),spendable>0),136), (short,-97)])
    yield 'fee_balance', args, If(update,remaining,balance)
    yield 'fee_present', args, flag(If(update,Not(And(funded,remaining==0)),present))
    yield 'fee_update', args, flag(update)

def main():
    path, folder = map(Path,sys.argv[1:])
    data=path.read_bytes()
    image=Image(data)
    folder.mkdir(parents=True,exist_ok=True)
    specs=list(contracts())
    records={}
    for name,args,spec in specs:
        solver,n=query(image,name,args,spec)
        (folder/(name+'.smt2')).write_text('(set-logic QF_BV)\n'+solver.to_smt2())
        result=solver.check()
        print(name,n,result,flush=True)
        if result == z.sat:
            print(solver.model(),flush=True)
        demand(result==z.unsat,'contract mismatch '+name)
        a,b=image.functions[name]
        records[name]=dict(start=hex(a),instructions=(b-a)//4,terminal_guards=n,query_result=str(result))
    demand(len(records)==len(specs) and set(records)==set(image.functions),'contract coverage')
    controls={}
    # Change the ordinary sequence increment by one in a private byte array.
    name='consume_seq'
    before,after=0x0015051b,0x0025051b
    a,b=image.functions[name]
    pc,=[p for p in range(a,b,4) if image.word(p)==before]
    changed=bytearray(data)
    struct.pack_into('<I',changed,image.offset(pc,True),after)
    _,args,spec=next(c for c in specs if c[0]==name)
    solver,_=query(Image(changed),name,args,spec)
    demand(solver.check()==z.sat,'sequence control not detected')
    controls[name]=dict(pc=hex(pc),original=hex(before),modified=hex(after),query_result='sat')
    report=dict(elf_sha256=hashlib.sha256(data).hexdigest(),z3=z.get_version_string(),
                functions=records,negative_controls=controls)
    (folder/'results.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    main()
