import OracleKey
import OraclePacket
import OracleOrigin

/-! Prove the output record is encodable from decoded input bounds. -/
namespace XRPL.OracleWidths

open OracleCheck OracleApply OracleExec OracleSeries OracleRow
open OracleWire (Good good)
open OracleRecord (Record VL Fits)

structure Meta where
  flags : Nat
  ledger : Nat
  previous : Nat
  deriving DecidableEq, Repr

def Meta.Valid (m : Meta) :=
  m.flags < 256^4 ∧ m.ledger < 256^4 ∧ m.previous < 256^32

def pack (m : Meta) (q : Row) : Record := ⟨m.flags,m.ledger,m.previous,q⟩

def Widths (r : Row) :=
  r.time < 256^4 ∧ r.doc.getD 0 < 256^4 ∧ r.page < 256^8 ∧
  Fits r.uri ∧ VL r.assetClass ∧ VL r.provider ∧ r.owner < 256^20 ∧ Good r.data

def Before (old : Option Row) := ∀ r, old = some r → Widths r

variable {r q : Row} {old : Option Row} {v : Env} {p : OraclePacket.Set} {m : Meta}

theorem unpack {rec : Record} (h : OracleRecord.Valid rec) : Widths rec.row := by
  obtain ⟨_,_,a,b,c,_,d,e,f,g,i⟩ := h
  exact ⟨a,b,c,d,e,f,g,i⟩

theorem packed (h : m.Valid) (w : Widths r) : OracleRecord.Valid (pack m r) := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := w
  exact ⟨h.1,h.2.1,a,b,c,h.2.2,d,e,f,g,i⟩

theorem cleared {e : Entry} (h : good e) : good (clear e) :=
  ⟨h.1,h.2.1,by change OracleWire.goodPrice none; decide,by change OracleWire.goodScale none; decide⟩

theorem valid_series (ok : AtKey p.tx.account p.tx.doc old) (w : Before old)
    (vp : OraclePacket.Valid p) (acc : (set p.tx old v).code = 0)
    (eq : (set p.tx old v).row = some q) : Good q.data := by
  have well := set_preserves (v := v) ok q eq
  have input := vp.2.2.2.2.2.2.2.2
  refine ⟨well.2.2.2.2.2.2.1, ?_⟩
  intro e he
  have g := (series_accepted acc).1
  cases old with
  | none =>
    obtain ⟨_,_,out⟩ := set_fresh acc
    rw [out] at eq
    cases eq
    exact input.2 e ((create_perm g v.ops.fixOrder).mem_iff.mp he)
  | some r =>
    rw [set_changed acc] at eq
    cases eq
    rcases (update_mem (simple ok r rfl) g).mp he with ⟨mem,_⟩|⟨a,mem,_,rfl⟩
    · exact input.2 e mem
    · exact cleared ((w r rfl).2.2.2.2.2.2.2.2 a mem)

theorem keep_uri {a b : Option (List Nat)} (x : Fits a) (y : Fits b) : Fits (a <|> b) := by
  cases a with
  | none => exact y
  | some _ => exact x

theorem width (ok : AtKey p.tx.account p.tx.doc old) (w : Before old)
    (vp : OraclePacket.Valid p) (acc : (set p.tx old v).code = 0)
    (pg : ∀ n, v.ops.page = some n → n < 256^8)
    (eq : (set p.tx old v).row = some q) : Widths q := by
  have gs := valid_series ok w vp acc eq
  obtain ⟨_,tm,d,ur,ac,pr,_,ow,_⟩ := vp
  have doc : q.doc.getD 0 < 256^4 := by
    rcases (set_preserves (v := v) ok q eq).2.1 with h | h <;> simp [h] <;> exact d
  cases old with
  | none =>
    obtain ⟨n,hp,out⟩ := set_fresh acc
    rw [out] at eq
    cases eq
    exact ⟨tm,doc,pg n hp,ur,ac,pr,ow,gs⟩
  | some r =>
    obtain ⟨_,_,page,uri,cls,prov,owner,_⟩ := w r rfl
    rw [set_changed acc] at eq
    cases eq
    exact ⟨tm,doc,page,keep_uri ur uri,cls,prov,owner,gs⟩

end XRPL.OracleWidths
