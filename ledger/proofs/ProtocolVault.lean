import ProtocolIff
import VaultFeeWords

/-! Vault constraints on the particular journal and the field trees selected by dispatch. -/
namespace XRPL.ProtocolVault
open ProtocolInputs (Data vault vaults)
open ProtocolView (obs model view)
open InvariantRun (InputViews)
open InvariantFallback (Candidate)
open InvariantCommit (Posted)
open VaultData (Vault Shares enforce fix34 decode shared)
open VaultJournal (Delta scan)
open VaultBalance (lookup Sound)
open VaultTotals (Paired Exact)
open VaultTrade (pseudo recipient)
open VaultFlow (Reconciled)
open InvariantVault (Changed)

def context (x : InvariantView.Context) (d : Data) (i : InputViews) := vault x (obs x d i)
def rows (x : InvariantView.Context) (d : Data) (i : InputViews) := vaults x (view x d i) (obs x d i)
def journal (x : InvariantView.Context) (d : Data) (i : InputViews) :=
  scan (context x d i).env (rows x d i)

variable {x : InvariantView.Context} {d : Data} {i : InputViews} {z : Candidate}
  {r : VaultData.Row} {a b : Vault} {q : Shares}

theorem accepted (h : Posted x (model x d i) z) (success : z.code = 0) :
    InvariantVault.Good (context x d i) (journal x d i) :=
  (ProtocolView.meaning h).vaultCheck success

theorem backed (h : Posted x (model x d i) z) (success : z.code = 0)
    (on : enforce (context x d i) = true) (member : r ∈ rows x d i)
    (live : VaultData.newVault (context x d i).env r = some b) :
    ∃ q, lookup (context x d i) (journal x d i) b = some q ∧ Sound (context x d i) b q := by
  apply InvariantVault.live_balance (accepted h success) on
  rw [journal,(VaultJournal.scanned ..).2.1]
  exact List.mem_filterMap.mpr ⟨r,member,live⟩

theorem stable (h : Posted x (model x d i) z) (active : FieldPolicy.active x.rules = true)
    (modern : FieldPolicy.v11 x.rules = true) (member : r ∈ rows x d i)
    (selected : FieldPolicy.includeRow (shared r) = true)
    (tag : FieldPolicy.tag (shared r) = 132) :
    let e := (context x d i).env
    let old := decode e r.1 r.2.2.1.old
    let new := decode e r.1 r.2.2.1.new
    old.asset = new.asset ∧ old.pseudo = new.pseudo ∧ old.owner = new.owner ∧ old.share = new.share ∧
    old.fixed = new.fixed ∧ old.dates = new.dates := by
  have mem := List.mem_map_of_mem (f := shared) member
  unfold rows at mem
  rw [ProtocolInputs.vault_entries] at mem
  have fix := (ProtocolIff.retained h).journal.stable active _ mem selected
  rw [tag] at fix
  exact VaultData.identity (x := r) modern fix

theorem removed (h : Posted x (model x d i) z) (success : z.code = 0)
    (on : enforce (context x d i) = true) (tx : x.tx = 67) :
    let s := journal x d i
    ∃ v q, s.oldV = [v] ∧ s.newV = [] ∧ VaultBalance.find s.oldS v.share = some q ∧
      InvariantVault.Cleared v q ∧
      (InvariantWords.fits v.total → InvariantWords.fits v.available →
        VaultWords.removed (context x d i) v (some q) = 1) := by
  let c := context x d i
  let s := journal x d i
  have code : c.tx = 67 := tx
  obtain ⟨v,m,old,new,hit,zero⟩ := InvariantVault.deletion (accepted h success) on tx
  refine ⟨v,m,old,new,hit,zero,?_⟩
  intro t a
  have fits : c.tx < 65536 := by omega
  have eq := VaultWords.deletion c s v fits t a
  rw [hit,(InvariantVault.no_shares v m hit code).mpr zero] at eq
  exact eq

theorem deposit (h : Posted x (model x d i) z) (success : z.code = 0)
    (on : enforce (context x d i) = true) (tx : x.tx = 68) :
    let c := context x d i
    let s := journal x d i
    ∃ a b q, Changed c s a b q ∧
      (b.asset = .xrp → Exact c.env.math b.asset → fix34 c = true →
       Paired c s b c.sender true ∧
       ∃ e, Reconciled c s a b c.sender e ∧ 0 < e.value ∧ e.value ≤ c.env.amount) := by
  have code : (context x d i).tx = 68 := tx
  obtain ⟨a,b,q,w⟩ := InvariantVault.modification (accepted h success) on
    (by rw [code]; decide) (by omega) (by omega)
  refine ⟨a,b,q,w,?_⟩
  have act := w.2.2.2.2.2
  simp [VaultAction.Action,code] at act
  exact VaultFlow.deposit_xrp act.2

theorem withdrawal (h : Posted x (model x d i) z) (success : z.code = 0)
    (on : enforce (context x d i) = true) (tx : x.tx = 69) :
    let c := context x d i
    let s := journal x d i
    ∃ a b q, Changed c s a b q ∧
      (b.asset = .xrp → Exact c.env.math b.asset → fix34 c = true →
        Paired c s b c.sender false ∧
        match pseudo c s b with
        | none => a.total = a.loss ∧ b.available = a.available ∧
            VaultDelta.party c s .xrp (recipient c) = none
        | some e => Reconciled c s a b (recipient c) e ∧ e.value < 0 ∧
            (recipient c ≠ c.sender → VaultDelta.party c s .xrp c.sender = none)) := by
  have code : (context x d i).tx = 69 := tx
  obtain ⟨a,b,q,w⟩ := InvariantVault.modification (accepted h success) on
    (by rw [code]; decide) (by omega) (by omega)
  refine ⟨a,b,q,w,?_⟩
  have act := w.2.2.2.2.2
  simp [VaultAction.Action,code] at act
  intro native exactMath fix
  refine ⟨act.2.2.1,?_⟩
  split
  · exact (VaultFlow.writeoff act.2 native exactMath (by assumption)).2
  exact (VaultFlow.withdraw_xrp act.2 native exactMath fix (by assumption)).2

end XRPL.ProtocolVault
