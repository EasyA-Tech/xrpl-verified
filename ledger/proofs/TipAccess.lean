import BookChoice
import StreamDomain

/-! Populate the candidate from the selected order bytes. Credential
    rows and owner funding observations remain separate inputs. -/
namespace XRPL.TipAccess
open Activation (Rules)
open OfferCreate (Amount)
open OfferState (Order)
open BookSnapshot (Data view tree peek)
open BookTip (Cursor step)
open BookChoice (Chosen)
open Stream (Book Tip Entry)
open OfferIndex (number)

structure Observations where
  credentials : CredAccess.State
  close : Nat
  frozen : Bool
  lpIn : Int
  lpOut : Int
  funds : Amount
  cancelFunds : Amount
  clipped : Option (Amount × Amount)
  effectiveQuality : Nat

def belongs (r : Rules) (f : Observations) (o : Order) :=
  o.row.domain.any (fun id => StreamDomain.member r f.credentials f.close id (some o.row))

def entry (r : Rules) (f : Observations) (o : Order) : Entry :=
  ⟨o.row.account,o.expiration,o.row.domain,o.pays,o.gets,f.frozen,f.lpIn,f.lpOut,
    belongs r f o,f.funds,f.cancelFunds,f.clipped,f.effectiveQuality⟩

noncomputable def read (r : Rules) (f : Observations) (v : Data) (s : Cursor) (fuel : Nat) : Option Tip :=
  let h := step s (view v fuel)
  if h.found then some ⟨h.tip.dir,h.tip.index,h.tip.quality,(peek (tree v) h.tip.index).map (entry r f)⟩
  else none

variable {r : Rules} {f : Observations} {v : Data} {s : Cursor} {fuel level q id : Nat}
  {k : OfferCancel.Key} {o : Order} {t : Tip} {b : Book}

theorem candidate (got : Chosen v s fuel level q k o) (yes : (step s (view v fuel)).found = true) :
    read r f v s fuel =
      some ⟨OfferIndex.page level q,number k,level % 2^64,some (entry r f o)⟩ := by
  obtain ⟨_,_,_,d,i,_,price⟩ := BookChoice.cursor got
  simp only [read,yes,if_true,d,i,price,got.decoded]
  rfl

theorem recovered (ok : BookSnapshot.Valid v) (range : BookSnapshot.Range v s fuel)
    (hit : read r f v s fuel = some t) :
    ∃ level q k o, Chosen v s fuel level q k o ∧ t.entry = some (entry r f o) ∧
      t.index = number k ∧ t.quality = level % 2^64 ∧ t.dir = OfferIndex.page level q := by
  cases h : (step s (view v fuel)).found with
  | false => simp [read,h] at hit
  | true =>
    obtain ⟨a,z,j,u,got⟩ := BookChoice.best ok range h
    rw [candidate got h] at hit
    obtain rfl := Option.some.inj hit
    exact ⟨a,z,j,u,got,rfl,rfl,rfl,rfl⟩

theorem membership (domain : o.row.domain = some id) :
    (entry r f o).member = StreamDomain.member r f.credentials f.close id (some o.row) := by
  simp only [entry,belongs,domain,Option.any]

theorem checked (ok : BookSnapshot.Valid v) (range : BookSnapshot.Range v s fuel)
    (hit : read r f v s fuel = some t)
    (active : Activation.Active r AmendmentTable.fixCleanup3_4_0.id)
    (domain : b.domain = some id) {a : Amount} (pass : Stream.judge r b t = .accept a) :
    ∃ level q k o, Chosen v s fuel level q k o ∧ o.row.domain = some id ∧
      CredAccess.access f.credentials f.close id o.row.account = 0 ∧
      (∀ n, o.expiration = some n → b.expire < n) ∧ a.positive = true := by
  obtain ⟨level,q,k,o,got,h,_⟩ := recovered ok range hit
  obtain ⟨e,g,eligible,rfl⟩ := StreamFilter.judged.mp pass
  obtain rfl := Option.some.inj (g.symm.trans h)
  have same : o.row.domain = some id := (StreamDomain.checked eligible active domain).1
  have result := StreamDomain.qualifies eligible active domain (row := o.row) rfl (membership same)
  exact ⟨level,q,k,o,got,same,result.2.2.2,eligible.1.1.1,eligible.1.2.2⟩

end XRPL.TipAccess
