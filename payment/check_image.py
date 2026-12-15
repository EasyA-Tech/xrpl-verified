"""Compare the four complete symbol bodies with their Lean instruction lists."""
import hashlib
from pathlib import Path
import re
import struct

root = Path(__file__).resolve().parent
image = (root.parent/'ledger'/'machine'/'entry.elf').read_bytes()
if hashlib.sha256(image).hexdigest() != 'd3a122cb660ef9731f746f825f909aa009cd4a36f3cf3e92dda1c742e3bb5e9f':
    raise SystemExit('Unexpected entry.elf')
if image[:6] != b'\x7fELF\x02\x01' or struct.unpack_from('<HH',image,16) != (2,243):
    raise SystemExit('Expected a little-endian ELF64 RISC-V executable')
_,_,_,_,ph,sh,_,_,psz,pn,ssz,sn,_ = struct.unpack_from('<HHIQQQIHHHHHH',image,16)
segments = [struct.unpack_from('<IIQQQQQQ',image,ph+i*psz) for i in range(pn)]
sections = [struct.unpack_from('<IIQQQQIIQQ',image,sh+i*ssz) for i in range(sn)]
target = {'add_fits':'addFits','add_value':'addValue','sub_fits':'subFits','sub_value':'subValue'}
found = {}
for table in sections:
    if table[1] != 2:
        continue
    names = sections[table[6]][4]
    for i in range(table[4],table[4]+table[5],table[9]):
        p,info,_,j,addr,size = struct.unpack_from('<IBBHQQ',image,i)
        symbol = image[names+p:].split(b'\0')[0].decode('ascii')
        if symbol not in target:
            continue
        if symbol in found or info & 15 != 2 or size != 60 or addr%4:
            raise SystemExit('Unexpected function metadata')
        offsets = [off+addr-va for tp,flags,off,va,_,length,_,_ in segments
                   if tp==1 and flags&1 and va<=addr and addr+size<=va+length]
        if offsets != [sections[j][4]+addr-sections[j][3]]:
            raise SystemExit('Inconsistent executable mapping')
        words = struct.unpack_from('<15I',image,offsets[0])
        found[symbol] = words
        print(f'{symbol} 0x{addr:x} {len(words)} instructions')
if set(found) != set(target):
    raise SystemExit('Missing symbol')
source = (root/'PoolRV.lean').read_text()
for symbol,name in target.items():
    bodies = re.findall(r'^def '+name+r' : Code := \[([0-9a-fx,]+)\]$',source,re.M)
    if len(bodies)!=1 or tuple(int(x,16) for x in bodies[0].split(','))!=found[symbol]:
        raise SystemExit('Lean code mismatch for '+symbol)
