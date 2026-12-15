"""Preprocess the release's X-macros. Emit review data and kernel-checkable claims."""
import hashlib, json, re, subprocess, sys
from pathlib import Path
src,out = map(Path,sys.argv[1:])
out.mkdir(exist_ok=True,parents=True)
inc = src/'include/xrpl'
proto = inc/'protocol'
def require(cond,hint):
    if not cond: raise RuntimeError(hint)
def expand():
    macros = """
#define TRANSACTION_INCLUDE 0
#define TRANSACTION(tag,value,name,settings,fields) ["transactions",#tag,#value,#name,#settings,#fields],
#define LEDGER_ENTRY(tag,value,name,rpc,fields) ["ledger_entries",#tag,#value,#name,#rpc,#fields],
#define UNTYPED_SFIELD(name,kind,n,...) ["field",#name,#kind,#n],
#define TYPED_SFIELD(name,kind,n,...) ["field",#name,#kind,#n],
#define ARRAY_SFIELD(name,n,elt,...) ["field",#name,"ARRAY",#n,#elt],
#define XRPL_FEATURE(name,s,v) ["feature",#name,#s,#v],
#define XRPL_FIX(name,s,v) ["fix",#name,#s,#v],
#define XRPL_RETIRE_FEATURE(name) ["feature",#name,"retired","retired"],
#define XRPL_RETIRE_FIX(name) ["fix",#name,"retired","retired"],
#include "transactions.macro"
#include "ledger_entries.macro"
#include "sfields.macro"
#include "features.macro"
"""
    text = subprocess.check_output(['c++','-E','-P','-x','c++','-I',str(proto/'detail'),'-'],
                                   text=True,input=macros).strip()
    return json.loads('['+text.rstrip(',')+']')

def fields(s):
    names = re.findall(r'\{\s*(sf\w+)\s*,\s*(Soe\w+)\s*(?:,\s*(Soe\w+))?\s*\}', s)
    require(len(names)==len(re.findall(r'\bsf\w+',s)),s)
    return [dict(name=name,presence=presence,extra=extra) for name,presence,extra in names]
def unique(xs):
    xs=list(xs)
    require(len(set(xs))==len(xs),[v for v in set(xs) if xs.count(v)>1])

types = {n:int(i) for n,i in re.findall(r'STYPE\(STI_(\w+),\s*(-?\d+)\)',(proto/'SField.h').read_text())}
rows=expand()
catalog={'transactions':[], 'ledger_entries':[], 'fields':[], 'amendments':[]}
for kind,*row in rows:
    if kind=='field':
        name,typ,num,*element=row
        entry=dict(name=name,type=typ,type_id=types[typ],index=int(num),code=(types[typ]<<16)|int(num))
        if element: entry['element']=element[0]
        catalog['fields'].append(entry)
    elif kind in ('feature','fix'):
        name,support,vote=row
        canonical=('fix' if kind=='fix' else '')+name
        retired = support == 'retired'
        symbol = ('retired'+kind.capitalize() if retired else kind)+name
        if retired: support,vote='Supported::Yes','VoteBehavior::Obsolete'
        catalog['amendments'].append(dict(name=canonical,symbol=symbol,retired=retired,support=support,
            vote=vote,identifier=hashlib.sha512(canonical.encode()).hexdigest()[:64]))
    else:
        tag,code,name,settings,items=row
        entry=dict(tag=tag,id=int(code,0),name=name,fields=fields(items))
        if kind=='transactions':
            entry['settings']=settings
            am=re.findall(r'\.amendment\s*=\s*(\w+)',settings)
            require(len(am)==settings.count('.amendment'),settings)
            entry['gate']=am[0] if am else None
        else: entry['rpc']=settings
        catalog[kind].append(entry)

defs = {x['name']:x for x in catalog['fields']}
unique(x['name'] for x in catalog['fields'])
unique(x['name'] for x in catalog['amendments'])
amendments={x['symbol'] for x in catalog['amendments'] if not x['retired']}
for field in defs.values():
    if 'element' in field: require(defs[field['element']]['type']=='OBJECT',field)
schema=[]
for kind,file,constant in [('transactions','TxFormats','txType'),('ledger_entries','LedgerFormats','entryType')]:
    common=fields((src/('src/libxrpl/protocol/'+file+'.cpp')).read_text().split('return kCommonFields')[0])
    catalog[kind+'_common']=common
    entries=catalog[kind]
    unique(e['name'] for e in entries)
    unique(e['tag'] for e in entries)
    wrappers = inc/'protocol_autogen'/kind
    require({p.stem for p in wrappers.glob('*.h')}=={x['name'] for x in entries},kind+' wrappers')
    for e in entries:
        f=(wrappers/(e['name']+'.h')).read_text()
        tags=re.findall(r'static constexpr .*? '+constant+r'\s*=\s*(\w+)\s*;',f)
        require(tags==[e['tag']],(e['name'],tags))
        if e.get('gate'): require(e['gate'] in amendments,e['gate'])
        codes = [defs[field['name']]['code'] for field in e['fields']+common]
        schema.append((kind,e['name'],sorted(codes)))
        e['wrapper']=str((wrappers/(e['name']+'.h')).relative_to(src))
        e['behavioral_verification']='open'
counts={k:len(catalog[k]) for k in ['transactions','ledger_entries','fields','amendments']}
print(counts)
require(counts==dict(transactions=86,ledger_entries=32,fields=368,amendments=113),counts)
catalog['counts']=counts
(out/'catalog.json').write_text(json.dumps(catalog,indent=2)+'\n')
head = """import Std
-- Derived by tools/catalog.py from the XRPLF/rippled 3.5.0 X-macros.
namespace XRPL.Catalog
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def rises : List Nat → Bool
  | [] | [_] => true
  | a :: b :: xs => decide (a < b) && rises (b::xs)

theorem rises_strict (xs : List Nat) (h : rises xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      simp only [rises, Bool.and_eq_true, decide_eq_true_eq] at h
      have tail := ih h.2
      have all := (List.pairwise_cons.mp tail).1
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | rest
      · exact h.1
      · exact Nat.lt_trans h.1 (all c rest)

theorem unique_of_rises (xs : List Nat) (h : rises xs = true) : xs.Nodup :=
  (rises_strict xs h).imp (fun hlt => Nat.ne_of_lt hlt)

def encodable (c : Nat) : Bool :=
  decide (0 < c / 65536 ∧ c / 65536 < 256 ∧ 0 < c % 65536 ∧ c % 65536 < 256)

"""
lines=[head]
for key,xs in [('transactions',[e['id'] for e in catalog['transactions']]),
 ('entries',[e['id'] for e in catalog['ledger_entries']]),
 ('codes',[e['code'] for e in catalog['fields']]),
 ('amendments',[int(e['identifier'],16) for e in catalog['amendments']])]:
    lines.append(f'def {key} : List Nat := '+str(sorted(xs)))
    lines.append(f'theorem {key}_unique : {key}.Nodup := unique_of_rises _ (by decide)')
    lines.append(f'#print axioms {key}_unique\n')
lines+=['def formats : List (List Nat) := [']
for k,(kind,name,nums) in enumerate(schema):
    lines.append('  '+str(nums)+(',' if k+1<len(schema) else '')+' -- '+kind+'/'+name)
lines+=["""]

theorem schema_safety :
    formats.length = 118 ∧
    ∀ xs ∈ formats, xs.Nodup ∧ ∀ c ∈ xs, encodable c = true := by
  have h : formats.all (fun xs => rises xs && xs.all encodable) = true := by decide
  refine ⟨by decide, ?_⟩
  intro xs hx
  have h' := List.all_eq_true.mp h xs hx
  simp only [Bool.and_eq_true] at h'
  exact ⟨unique_of_rises _ h'.1,List.all_eq_true.mp h'.2⟩

theorem catalog_bounds :
    transactions.length = 86 ∧ entries.length = 32 ∧ codes.length = 368 ∧
    amendments.length = 113 ∧ (transactions ++ entries).all (· < 65536) = true ∧
    (codes.filter encodable).length = 364 := by decide

#print axioms schema_safety
#print axioms catalog_bounds
end XRPL.Catalog
"""]
(out/'Catalog.lean').write_text('\n'.join(lines))

# Preserve the actual order used by SOTemplate (unique fields before common).
styles={'SoeRequired':'required','SoeOptional':'optional','SoeDefault':'defaulted'}
def specList(fs):
    return '['+', '.join('⟨'+str(defs[f['name']]['code'])+', .'+styles[f['presence']]+'⟩' for f in fs)+']'

table=["""import Template
import Catalog
-- Generated from release declarations by tools/catalog.py.
namespace XRPL.Registry
open Template
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

structure Format where
  tx : Bool
  kind : Nat
  fields : List Spec

def tag (f : Format) : Nat := if f.tx then 65538 else 65537

def distinct : List Nat → Bool
  | [] => true
  | k::ks => !(ks.contains k) && distinct ks

theorem distinct_keys {ks : List Nat} (ok : distinct ks = true) : ks.Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp [distinct] at ok
    exact List.nodup_cons.mpr ⟨ok.1,ih ok.2⟩

def proper (f : Format) :=
  distinct (f.fields.map Spec.code) &&
  f.fields.all (fun s => Catalog.encodable s.code && !(discardable s.code)) &&
  f.fields.any (fun s => decide (s.code = tag f ∧ s.style = .required))

def countStyle (style : Style) (formats : List Format) : Nat :=
  (formats.map fun f => (f.fields.filter fun s => s.style == style).length).sum
"""]
for kind,flag in [('transactions','true'),('ledger_entries','false')]:
    common=kind+'Common'
    table.append('def '+common+' : List Spec := '+specList(catalog[kind+'_common']))
    table.append('def '+kind+' : List Format := [')
    for i,e in enumerate(sorted(catalog[kind],key=lambda x:x['id'])):
        end=',' if i+1<len(catalog[kind]) else ''
        table.append('  ⟨'+flag+', '+str(e['id'])+', '+specList(e['fields'])+' ++ '+common+'⟩'+end+' -- '+e['name'])
    table.append(']\n')
table.append("""def allFormats : List Format := transactions ++ ledger_entries

theorem counts :
    transactions.length = 86 ∧ ledger_entries.length = 32 ∧
    countStyle .required transactions = 591 ∧ countStyle .optional transactions = 1482 ∧
    countStyle .defaulted transactions = 1 ∧ countStyle .required ledger_entries = 246 ∧
    countStyle .optional ledger_entries = 195 ∧ countStyle .defaulted ledger_entries = 47 := by
  decide

theorem indices :
    (transactions.map Format.kind) = Catalog.transactions ∧
    (ledger_entries.map Format.kind) = Catalog.entries := by decide

theorem proper_all : allFormats.all proper = true := by decide

theorem checked {f : Format} (mem : f ∈ allFormats) :
    (f.fields.map Spec.code).Nodup ∧
    (∀ s ∈ f.fields, Catalog.encodable s.code = true ∧ discardable s.code = false) ∧
    (∃ s ∈ f.fields, s.code = tag f ∧ s.style = .required) := by
  have ok := List.all_eq_true.mp proper_all f mem
  simp only [proper,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    List.any_eq_true,decide_eq_true_eq] at ok
  exact ⟨distinct_keys ok.1.1,ok.1.2,ok.2⟩

end XRPL.Registry
""")
(out/'Registry.lean').write_text('\n'.join(table))


# Capture metadata which the list of field-presence styles intentionally omits.
decl=(proto/'detail/sfields.macro').read_text()
typed=set(re.findall(r'\bTYPED_SFIELD\(\s*(sf\w+)\s*,\s*(?:AMOUNT|ISSUE)\s*,',decl))
excluded=re.findall(r'\b(?:ARRAY|TYPED|UNTYPED)_SFIELD\(\s*(sf\w+)\s*,.*kNotSigning',decl)
require(typed=={x for x,d in defs.items() if d['type'] in ('AMOUNT','ISSUE')},'typed SFields')
require(len(excluded)==decl.count('kNotSigning')==7,'signing fields')
mask=sorted(defs[x]['code'] for x in excluded)
unique(mask)
(out/'SigningMask.lean').write_text("""import Catalog
-- Generated from sfields.macro by tools/catalog.py.
namespace XRPL.SigningMask
def excluded : List Nat := """+str(mask)+"""

theorem profile : excluded = [458756,458758,458770,917541,917542,983043,983071] ∧
    excluded.length = 7 ∧ excluded.all Catalog.encodable = true := by decide

end XRPL.SigningMask
""")
instances=[(e['id'],f) for e in sorted(catalog['transactions'],key=lambda item:item['id']) for f in e['fields']+catalog['transactions_common']]
require(all(not f['extra'] or (f['name'] in typed and f['extra']=='SoeMptSupported') for i,f in instances),'MPT overload')
relevant=[(i,defs[f['name']]['code']) for i,f in instances if f['name'] in typed]
supported=sorted((i,defs[f['name']]['code']) for i,f in instances if f['extra']=='SoeMptSupported')
unique(relevant)
unique(supported)
types=sorted(defs[x]['code'] for x in typed)
(out/'MptTable.lean').write_text("""import Registry
-- Generated from typed fields and transaction templates by tools/catalog.py.
namespace XRPL.MptTable
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
def typed : List Nat := """+str(types)+"""
def supported : List (Nat × Nat) := """+str(supported)+"""
def relevant : List (Nat × Nat) := """+str(relevant)+"""

theorem counts : typed.length = 34 ∧ supported.length = 37 ∧ relevant.length = 154 := by decide

theorem subset : ∀ slot ∈ supported, slot ∈ relevant := by
  have sub : supported.all (fun k => relevant.contains k) = true := by decide
  intro slot mem
  simpa using List.all_eq_true.mp sub _ mem

end XRPL.MptTable
""")


# Explicit InnerObjectFormats::add calls, with no implicit common fields.
innerSource = (src/'src/libxrpl/protocol/InnerObjectFormats.cpp').read_text()
calls=re.findall(r'add\((sf\w+)\.jsonName,\s*\1\.getCode\(\),\s*\{(.*?)\}\);',innerSource,re.S)
require(len(calls)==innerSource.count('add(')==19,'inner templates')
unique(n for n,_ in calls)
inner=[]
for name,body in calls:
    group=fields(body)
    require(defs[name]['type']=='OBJECT' and not any(f['extra'] for f in group),name)
    inner.append((defs[name]['code'],name,group))
inner.sort()
arrays=[f for f in catalog['fields'] if f['type']=='ARRAY']
require(len(arrays)==22,'arrays')
elements=[(f['code'],defs[f['element']]['code']) for f in arrays if 'element' in f]
require(len(elements)==19 and sum(len(g) for _,_,g in inner)==72,'object order')
objs=[f['code'] for f in catalog['fields'] if f['type']=='OBJECT']
nested=["""import Registry
-- Generated from InnerObjectFormats.cpp and sfields.macro.
namespace XRPL.InnerTable
open Template
def objects : List Nat := """+str(sorted(objs))+"""
def arrays : List Nat := """+str(sorted(f['code'] for f in arrays))+"""
def elements : List (Nat × Nat) := """+str(elements)+"""
def definitions : List (Nat × List Spec) := ["""]
for i,(k,n,g) in enumerate(inner):
    nested.append(f'  ({k}, {specList(g)})'+(',' if i+1<len(inner) else '')+' -- '+n)
nested.append("""]

theorem sizes : definitions.length = 19 ∧
    (definitions.map (fun row => row.2.length)).sum = 72 ∧
    arrays.length = 22 ∧ elements.length = 19 := by decide

theorem unique : (definitions.map Prod.fst).Nodup ∧ (elements.map Prod.fst).Nodup :=
  ⟨Registry.distinct_keys (by decide),Registry.distinct_keys (by decide)⟩

theorem nested_fields (row : Nat × List Spec) (mem : row ∈ definitions) :
    row.1 ∈ objects ∧ (row.2.map Spec.code).Nodup ∧
    ∀ s ∈ row.2, Catalog.encodable s.code = true ∧ discardable s.code = false := by
  have ok : definitions.all (fun r => objects.contains r.1 &&
      Registry.distinct (r.2.map Spec.code) &&
      r.2.all (fun s => Catalog.encodable s.code && !(discardable s.code))) = true := by decide
  have found := List.all_eq_true.mp ok row mem
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,Bool.not_eq_true'] at found
  exact ⟨found.1.1,Registry.distinct_keys found.1.2,found.2⟩

theorem typed_arrays : ∀ item ∈ elements, item.1 ∈ arrays ∧ item.2 ∈ objects := by
  have ok : elements.all (fun pair => arrays.contains pair.1 && objects.contains pair.2) = true := by decide
  intro r mem
  simpa using List.all_eq_true.mp ok r mem

end XRPL.InnerTable
""")
(out/'InnerTable.lean').write_text('\n'.join(nested))

