import InvariantVault
import InvariantBroker
import InvariantAMM
import JointMPT
import JournalSupply

/-! A single observation source for each explicitly shared entry field
    and read. Backwards projection to the 28-check layer. -/
namespace XRPL.ProtocolInputs
open GuardRoute (Stage)
open JournalChecks (rows)
open SHAMap (Key)
open InvariantView (Context Attempt)
open InvariantRun (InputViews)

structure Detail where
  vault : VaultData.Env := {}
  brokers : InvariantBroker.Env := {}
  tokens : JointMPT.Env := {}
  token : Key → JointMPT.Fields := fun _ => {}
  pool : InvariantAMM.Env := {}
  beforeLP : Key → AMMPool.LP := fun _ => {}
  afterLP : Key → AMMPool.LP := fun _ => {}

structure Data where
  base : JournalChecks.Data
  give : Stage → Detail := fun _ => {}

def detail (d : Data) (s : Stage) : JournalChecks.Detail :=
  let prev := d.base.given s
  let inputs := d.give s
  {prev with
    holders := {prev.holders with lookup := MPTFacts.transferLookup inputs.tokens}
    debt := fun k => {prev.debt k with broker := inputs.brokers.broker, vault := inputs.brokers.vault}}

def earlier (d : Data) : JournalChecks.Data := ⟨d.base.prev,detail d⟩

structure Extra where
  prev : JournalChecks.Extra
  raw : Detail
  payer : ResetSafety.Input

def data (d : Data) (payer : ResetSafety.Input) (s : Stage) : Extra :=
  ⟨(earlier d).extra s,d.give s,payer⟩

def hash (o : Extra) := o.prev.proposals.hash

def vault (x : Context) (o : Extra) :=
  VaultData.load x.rules x.tx x.authorized o.payer (hash o) o.raw.vault

def vaults (x : Context) (t : Attempt) (o : Extra) : List VaultData.Row :=
  rows x t (fun k => (o.prev.fields k,o.prev.tokens k))

def brokerFields (o : Extra) (k : Key) : InvariantBroker.Fields :=
  ⟨(o.raw.token k).low,(o.raw.token k).high⟩

def brokers (x : Context) (t : Attempt) (o : Extra) : List InvariantBroker.Row :=
  rows x t (fun k => (o.prev.fields k,brokerFields o k))

def pool (o : Extra) : InvariantAMM.Env := {o.raw.pool with hash := hash o}

def pools (x : Context) (t : Attempt) (o : Extra) : List InvariantAMM.Row :=
  rows x t fun k => AMMTrace.project (o.prev.fields k) (o.raw.beforeLP k) (o.raw.afterLP k)

def tokenFields (o : Extra) (k : Key) : JointMPT.Fields :=
  let f := o.raw.token k
  let t := o.prev.fields k
  {f with
    previous := {f.previous with flags := FieldPolicy.flags t.old}
    terminal := {f.terminal with flags := FieldPolicy.flags t.new}}

def tokens (x : Context) (t : Attempt) (o : Extra) : List JointMPT.Row :=
  rows x t (fun k => (o.prev.tokens k,tokenFields o k))

theorem vault_entries (x : Context) (t : Attempt) (o : Extra) :
    (vaults x t o).map VaultData.shared = rows x t o.prev.fields := by
  rw [vaults,rows,List.map_map]; rfl

theorem broker_entries (x : Context) (t : Attempt) (o : Extra) :
    (brokers x t o).map InvariantBroker.shared = rows x t o.prev.fields := by
  rw [brokers,rows,List.map_map]; rfl

theorem pool_entries (x : Context) (t : Attempt) (o : Extra) :
    (pools x t o).map (fun e => e.2.2.flags) =
      (tokens x t o).map (fun e => e.2.2.2.terminal.flags) := by
  rw [pools,tokens,rows,rows,List.map_map,List.map_map]; rfl

theorem same_tokens (x : Context) (t : Attempt) (o : Extra) :
    (tokens x t o).map (fun e => (e.1,e.2.1,TokenProjection.balance e.2.2.1)) =
      JournalChecks.balances x t o.prev ∧
    (vaults x t o).map (fun e => (e.1,e.2.1,TokenProjection.balance e.2.2.2)) =
      JournalChecks.balances x t o.prev := by
  constructor
  · rw [tokens,rows,List.map_map]; rfl
  rw [vaults,rows,List.map_map]; rfl

theorem flags (o : Extra) (k : Key) :
    (tokenFields o k).previous.flags = FieldPolicy.flags (o.prev.fields k).old ∧
    (tokenFields o k).terminal.flags = FieldPolicy.flags (o.prev.fields k).new ∧
    (brokerFields o k).low = (tokenFields o k).low ∧
    (brokerFields o k).high = (tokenFields o k).high := ⟨rfl,rfl,rfl,rfl⟩

theorem linked (d : Data) (p : ResetSafety.Input) (s : Stage) :
    let o := data d p s
    o.prev.holders.lookup = MPTFacts.transferLookup o.raw.tokens ∧
    (∀ k, (o.prev.debt k).broker = o.raw.brokers.broker ∧
      (o.prev.debt k).vault = o.raw.brokers.vault) ∧
    (pool o).hash = o.prev.proposals.hash := ⟨rfl,fun _ => ⟨rfl,rfl⟩,rfl⟩

theorem keys (x : Context) (t : Attempt) (o : Extra) :
    (tokens x t o).map Prod.fst = (vaults x t o).map Prod.fst ∧
    (vaults x t o).map Prod.fst = (pools x t o).map Prod.fst ∧
    (pools x t o).map Prod.fst = (brokers x t o).map Prod.fst ∧
    ((brokers x t o).map Prod.fst).Nodup := by
  refine ⟨?_,?_,?_,JournalChecks.ordered ..⟩ <;>
    simp only [tokens,vaults,brokers,pools,rows,List.map_map,Function.comp_def]

end XRPL.ProtocolInputs
