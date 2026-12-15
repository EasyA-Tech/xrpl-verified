import TokenProjection
import MPTConservation

/-! Shared typed observations for issuance, public balance, confidentiality,
    clawback and transfer at a single stage. -/
namespace XRPL.MPTFacts
open InvariantCleanup (Event source target)
open InvariantMPTBalance (Word makeID)
open SHAMap (Key Blob)
open MPTIndex (Issue)
open FreezeLines (ID Flags flagged)
open Activation (Rules enabled)
open AmendmentTable (fixCleanup3_2_0 fixCleanup3_5_0)

structure Issuance where
  flags : Flags := 0
  coa : Option Word := none
  deriving Repr, DecidableEq

structure Cipher where
  inbox : Option Blob := none
  spending : Option Blob := none
  issuer : Option Blob := none
  auditor : Option Blob := none
  -- Result of the const optional-field accessor. The template supplies
  -- a present zero to that accessor when the default field is absent.
  version : Option (BitVec 32) := some 0
  deriving Repr, DecidableEq

def versionRead (raw : Option (BitVec 32)) : Option (BitVec 32) := some (raw.getD 0)

theorem version_equality (a b : Option (BitVec 32)) :
    versionRead a = versionRead b ↔ a.getD 0 = b.getD 0 := Option.some.injEq .. |>.to_iff

theorem version_default : versionRead none = ({} : Cipher).version ∧
    versionRead (some 0) = versionRead none := ⟨rfl,rfl⟩

structure Side extends Issuance where
  reference : Option (BitVec 256) := none
  cipher : Cipher := {}
  deriving Repr, DecidableEq

structure Fields where
  previous : Side := {}
  terminal : Side := {}
  low : ID := 0
  high : ID := 0
  deriving Repr, DecidableEq

structure Env where
  holder : Bool := false
  vault : ID → Bool := fun _ => false
  lookup : Issue → Option Issuance := fun _ => none

abbrev Row := Key × Event × (TokenProjection.Fields × Fields)

def publicData (v : Row) := v.2.2.1
def extra (v : Row) := v.2.2.2
def prior (v : Row) := (publicData v).old
def post (v : Row) := (publicData v).new
def old (v : Row) := (extra v).previous
def new (v : Row) := (extra v).terminal
def previous (v : Row) := v.2.1.edit.before.isSome
def deleted (v : Row) := v.2.1.edit.deleted
def oldToken (v : Row) := source v.2.1 == some 127
def newToken (v : Row) := target v.2.1 == 127
def oldIssue (v : Row) := source v.2.1 == some 126
def newIssue (v : Row) := target v.2.1 == 126
def newLine (v : Row) := target v.2.1 == 114

def issuer (id : Issue) : ID := id.extractLsb' 0 160
def legacy (r : Rules) := enabled r fixCleanup3_2_0.id
def modern (r : Rules) := enabled r fixCleanup3_5_0.id
def visitor (tr : Option Rules) : Rules := tr.getD ⟨[],[]⟩

theorem scopes (tr : Option Rules) :
    (legacy (visitor tr) = true ↔ ∃ r, tr = some r ∧ Activation.Active r fixCleanup3_2_0.id) ∧
    (modern (visitor tr) = true ↔ ∃ r, tr = some r ∧ Activation.Active r fixCleanup3_5_0.id) := by
  cases tr <;> simp [visitor,legacy,modern,Activation.enabled_iff,Activation.Active]

theorem issuer_id (s : InvariantMPTBalance.Side) : issuer (makeID s) = s.issuer :=
  MPTArithmetic.id_low s

def projection (a : Issuance) : MPTHolders.Issuance :=
  ⟨flagged a.flags 0x20,flagged a.flags 0x10,flagged a.flags 0x4⟩

def transferLookup (e : Env) (j : Issue) := (e.lookup j).map projection
def held (a : Issuance) := a.coa.getD 0
def privacy (a : Issuance) := flagged a.flags 0x80

theorem flag_bits (a : Issuance) :
    (projection a).canTransfer = a.flags.getLsbD 5 ∧
    (projection a).canTrade = a.flags.getLsbD 4 ∧
    (projection a).requireAuth = a.flags.getLsbD 2 ∧ privacy a = a.flags.getLsbD 7 :=
  ⟨FreezeLines.masked_bit a.flags 5 (by decide),FreezeLines.masked_bit a.flags 4 (by decide),
    FreezeLines.masked_bit a.flags 2 (by decide),FreezeLines.masked_bit a.flags 7 (by decide)⟩

def balance (v : Row) : InvariantMPTBalance.Row :=
  (v.1,v.2.1,TokenProjection.balance (publicData v))
def claw (v : Row) : InvariantClaw.Row := (v.1,v.2.1,TokenProjection.clawback (publicData v))
def transfer (v : Row) : MPTIndex.Row := (v.1,v.2.1,TokenProjection.transfer (publicData v))

theorem shared (v : Row) :
    (balance v).2.2.previous = (prior v).side ∧
    (balance v).2.2.terminal = (post v).side ∧
    (transfer v).2.2.prior.value = (prior v).side.amount ∧
    (transfer v).2.2.post.value = (post v).side.amount ∧
    (claw v).2.2.oldToken.issuance = (prior v).side.issuanceID ∧
    (claw v).2.2.newToken.account = (post v).holder := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def rows (x : InvariantView.Context) (t : InvariantView.Attempt)
    (token : Key → TokenProjection.Fields) (fields : Key → Fields) : List Row :=
  (StateTable.events x.base t.table (StateTable.domain t.ops [])).map
    fun kc => (kc.1,⟨kc.2,t.lookups kc.1⟩,token kc.1,fields kc.1)

theorem ordered (x : InvariantView.Context) (t : InvariantView.Attempt)
    (p : Key → TokenProjection.Fields) (s : Key → Fields) :
    (rows x t p s).map balance = InvariantMPTBalance.rows x t (TokenProjection.balance ∘ p) := by
  rw [rows,List.map_map]; rfl

theorem aligned (x : InvariantView.Context) (t : InvariantView.Attempt)
    (p : Key → TokenProjection.Fields) (s : Key → Fields) :
    (rows x t p s).map (fun v => v.2.1) = InvariantView.records x t := by
  rw [rows,List.map_map]; rfl

theorem distinct (x : InvariantView.Context) (t : InvariantView.Attempt)
    (p : Key → TokenProjection.Fields) (s : Key → Fields) :
    ((rows x t p s).map Prod.fst).Nodup := by
  rw [rows,List.map_map]; exact StateTable.event_unique ..

theorem size {x : InvariantView.Context} {t : InvariantView.Attempt} {rc fee : Int}
    (ok : InvariantView.Ready x t rc fee) (p : Key → TokenProjection.Fields) (s : Key → Fields) :
    (rows x t p s).length < 2^32 := by
  have hit := ok.size
  rw [← InvariantView.records_count,← aligned x t p s,List.length_map] at hit
  exact hit

end XRPL.MPTFacts
