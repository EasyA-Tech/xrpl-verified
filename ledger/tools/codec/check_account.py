"""Independent checks of Lean export lengths, digests and node framing."""
import hashlib
import json
import sys
from pathlib import Path

def require(ok, label):
    if not ok:
        raise ValueError(label)

def half(*xs):
    return hashlib.sha512(b''.join(xs)).digest()[:32]

def num(x):
    return int.from_bytes(x, 'big')

def frame(bs):
    n = len(bs)
    require(n <= 12480, 'fixture VL')
    return (bytes([n]) if n <= 192 else (0xc100+n-193).to_bytes(2,'big')) + bs

def inner(leaves):
    # This fixture deliberately uses distinct high nibbles in each tree.
    by_branch = {k[0] >> 4 : v for k,v in leaves}
    require(len(leaves) == len(by_branch),'fixture branches')
    return half(b'MIN\0',*(by_branch.get(i,bytes(32)) for i in range(16)))

def check(transcript):
    original = [20,20,32,32,171,109,32,87,87,32,122,32]
    paid = [87,87,291,465,32,32,122,32]
    claim = [87,87,151,324,32,32,122,32]
    again = [87,87,286,460,32,32,122,32]
    arrays = [json.loads(line) for line in transcript.splitlines()]
    require([len(a) for a in arrays] == original+paid+claim+[171,109,32]+again+claim,'buffer lengths')
    require(all(type(x) is int and 0<=x<256 for a in arrays for x in a),'byte range')
    bs = list(map(bytes, arrays))
    src,dst,ka,kb,one,msg1,tid,sa,sb,parent_root,parent,parent_hash = bs[:12]
    two,msg2,qid = bs[28:31]
    require(ka!=kb and tid!=sa[24:56] and tid!=sb[24:56],'RootVector hash inequalities')
    for acct,key in [(src,ka),(dst,kb)]:
        require(half(b'\x00\x61',acct)==key,'account index')
    for packet,msg,key in [(one,msg1,tid),(two,msg2,qid)]:
        require(half(b'TXN\0',packet)==key,'transaction id')
        require(packet[61:63]==b'\x74\x40' and msg==b'STX\0'+packet[:61]+packet[127:],'signing layout')
        require(packet[-44:]==b'\x81\x14'+src+b'\x83\x14'+dst,'transaction accounts')
    def state(a,b):
        require(a[-20:]==src and b[-20:]==dst, 'state addresses')
        return inner([(k,half(b'MLN\0',r,k)) for r,k in [(a,ka),(b,kb)]])
    require(state(sa,sb)==parent_root==parent[80:112],'parent root')
    require(half(parent)==parent_hash and parent[:4]==b'LWR\0','parent digest')
    require(num(parent[4:8])==99 and num(parent[8:16])==6000000 and parent[16:80]==bytes(64),'parent fields')
    initial = None
    for pos,paid_now,seq in [(12,True,1),(20,False,1),(31,True,2),(39,False,2)]:
        a,b,meta,payload,sroot,troot,header,digest = bs[pos:pos+8]
        tx,key = (one,tid) if seq == 1 else (two,qid)
        require(a[24:56]==key and num(a[14:18])==100,'source thread')
        require(num(a[9:13])==seq+1,'sequence')
        require((b[24:56]==key and num(b[14:18])==100) if paid_now else b==(sb if seq==1 else bs[13]),'destination thread')
        require(state(a,b)==sroot,'state root')
        require(meta[:2]==b'\x20\x1c' and num(meta[2:6])==seq-1 and meta[-1]==(0 if paid_now else 147),'metadata')
        require(payload==frame(tx)+frame(meta),'framing')
        leaf = (key,half(b'SND\0',payload,key))
        if pos==12:
            initial=leaf
        require(inner([leaf] if seq==1 else [initial,leaf])==troot,'transaction root')
        require(header[:4]==b'LWR\0' and num(header[4:8])==100 and header[16:112]==parent_hash+troot+sroot,'child linkage')
        require(num(header[8:16])==6000000-12*seq,'burn')
        require(num(a[57:65])+num(b[57:65])-(1<<63)==num(header[8:16]),'balance sum')
        require(num(header[112:116])==1000 and num(header[116:120])==1010 and header[120:]==bytes([10,0]),'timing')
        require(half(header)==digest,'child hash')
    print('PASS independent SHA-512Half, framing, state and transaction roots, four child headers',flush=True)

if __name__ == '__main__':
    check(Path(sys.argv[1]).read_text())
