import Closure
import TxMap

/- Build a child header with both roots from a supported run. System
   maintenance edits are parameters, and must be disjoint from accounts. -/
namespace XRPL.Seal
open Pipeline Settlement History Closure AccountJournal SHAMap TxMap
open scoped Classical
noncomputable section

structure Timing where
  close : Fin (256^4)
  resolution : Fin 256
  agreed : Bool

structure Block where
  header : Finality.Header
  state : State
  tx : Tree

def separate (e : Policy) (edits : List Mutation.Edit) : Prop :=
  ∀ edit ∈ edits, ∀ address, edit.key ≠ e.key address

structure Sealed (e : Policy) (h : Hash) (m : Meta) (parent : Finality.Header)
    (clock : Timing) (start : State) (items : List Item) (rs : List Receipt)
    (post : State) (edits : List Mutation.Edit) (b : Block) : Prop where
  origin : Represents h parent start
  ran : run e start items = some (rs,post)
  effects : Checked e start items rs post
  maintenance : Mutation.commit post.tree edits = some b.state.tree
  disjoint : separate e edits
  supply : b.state.supply = post.supply
  represents : Represents h b.header b.state
  transactions : Built h m rs b.tx
  txRoot : b.header.txs = root (txHash h) b.tx
  seq : b.header.seq.val = parent.seq.val + 1
  link : b.header.parent = h (Finality.preimage parent)
  prior : b.header.prior = parent.time
  time : b.header.time = clock.close
  resolution : b.header.resolution = clock.resolution
  flags : b.header.flags = (if clock.agreed then 0 else 1)

variable {e : Policy} {h : Hash} {m : Meta} {parent : Finality.Header}
    {clock : Timing} {s u : State} {items : List Item} {rs : List Receipt}
    {edits : List Mutation.Edit} {b : Block}

theorem construct (codec : CodecOK e) (start : Represents h parent s)
    (next : parent.seq.val + 1 < 256^4)
    (hr : run e s items = some (rs,u))
    (fit : Sized m rs) (ids : IDs h rs)
    (ready : Mutation.ready u.tree edits) (apart : separate e edits)
    (clock : Timing) :
    ∃ b, Sealed e h m parent clock s items rs u edits b := by
  have result := checked codec start.ok hr
  obtain ⟨tx,tm⟩ := build_chain codec start.ok result.chain fit ids
  obtain ⟨tree,done⟩ := (Mutation.ready_iff result.ok.1 ready.1).mp ready
  have ok := Mutation.commit_canonical result.ok done
  have initial := start.supply
  obtain ⟨lo,_,burn,pos⟩ := fees result.chain
  have nonneg := pos (by omega)
  have bound : u.supply.toNat < 256^8 := by
    have := parent.drops.isLt
    omega
  let child : Finality.Header :=
    ⟨⟨_,next⟩,⟨_,bound⟩,h (Finality.preimage parent),root (txHash h) tx,root h tree,
      parent.time,clock.close,clock.resolution,if clock.agreed then 0 else 1⟩
  exact ⟨⟨child,⟨tree,u.supply⟩,tx⟩,start,hr,result,done,apart,rfl,
       ⟨ok,rfl,by change u.supply = (u.supply.toNat : Int); omega⟩,
       tm,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem header_accounting (block : Sealed e h m parent clock s items rs u edits b) :
    Finality.linked h b.header [parent] ∧
    (b.header.drops.val : Int) + (rs.map fee).sum = (parent.drops.val : Int) ∧
    b.header.drops.val ≤ parent.drops.val ∧
    (b.header.drops = parent.drops ↔ (rs.map fee).sum = 0) := by
  have eq : (b.header.drops.val : Int) + (rs.map fee).sum = (parent.drops.val : Int) := by
    rw [← block.represents.supply,block.supply,block.effects.burn,block.origin.supply]
  have lo := (fees block.effects.chain).1
  refine ⟨⟨block.link,block.seq,True.intro⟩,eq,by omega,?_⟩
  rw [Fin.ext_iff]
  omega

theorem address_frame (block : Sealed e h m parent clock s items rs u edits b) (a : Nat) :
    lookup (e.key a) 0 b.state.tree = lookup (e.key a) 0 u.tree :=
  Mutation.untouched block.effects.ok.1 block.maintenance
    (fun edit hin => block.disjoint edit hin a)

theorem commitments (codec : CodecOK e)
    (block : Sealed e h m parent clock s items rs u edits b) :
    (∀ r ∈ rs, verifyProofPath (txHash h) (txID h r) b.header.txs
      (proofFor (txHash h) b.tx (txID h r)) = some (payload m r)) ∧
    (∀ a, verifyProofPath h (e.key a) b.header.state
      (proofFor h b.state.tree (e.key a)) = lookup (e.key a) 0 u.tree) ∧
    (∀ a, Roster.balance e b.state (e.key a) = Roster.balance e s (e.key a) +
      (rs.map fun r => Roster.delta e (posting r) (e.key a)).sum) ∧
    (∀ a, seqNo e b.state (e.key a) = seqNo e s (e.key a) +
      (rs.map (consumes e (e.key a))).sum) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [block.txRoot]
    exact block.transactions.proof
  · intro a
    rw [block.represents.digest,proofFor,complete,address_frame block a]
  · intro a
    rw [← (balances_along codec block.origin.ok block.effects.chain (e.key a)).1]
    simp only [Roster.balance,readAt,address_frame block]
  · intro a
    rw [← ((sequences codec block.origin.ok block.effects.chain).2.2 (e.key a)).1]
    simp only [seqNo,readAt,address_frame block]

theorem unique {v : State} {qs : List Receipt} {d : Block}
    (left : Sealed e h m parent clock s items rs u edits b)
    (right : Sealed e h m parent clock s items qs v edits d) :
    rs = qs ∧ u = v ∧ b = d := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (left.ran.symm.trans right.ran))
  have tx := Option.some.inj (left.transactions.done.symm.trans right.transactions.done)
  have tree := Option.some.inj (left.maintenance.symm.trans right.maintenance)
  have supply := left.supply.trans right.supply.symm
  have seq := Fin.ext (left.seq.trans right.seq.symm)
  have drops : b.header.drops = d.header.drops := by
    have a := left.represents.supply
    have c := right.represents.supply
    apply Fin.ext
    omega
  have rootEq := left.represents.digest.trans
    ((congrArg (root h) tree).trans right.represents.digest.symm)
  have txEq := left.txRoot.trans
    ((congrArg (root (txHash h)) tx).trans right.txRoot.symm)
  have link := left.link.trans right.link.symm
  have prior := left.prior.trans right.prior.symm
  have time := left.time.trans right.time.symm
  have res := left.resolution.trans right.resolution.symm
  have flags := left.flags.trans right.flags.symm
  refine ⟨rfl,rfl,?_⟩
  rcases b with ⟨⟨_,_,_,_,_,_,_,_,_⟩,⟨_,_⟩,_⟩
  rcases d with ⟨⟨_,_,_,_,_,_,_,_,_⟩,⟨_,_⟩,_⟩
  exact Block.mk.injEq .. |>.mpr
    ⟨Finality.Header.mk.injEq .. |>.mpr ⟨seq,drops,link,txEq,rootEq,prior,time,res,flags⟩,
      State.mk.injEq .. |>.mpr ⟨tree,supply⟩,tx⟩

/-- One compared header, possibly reached via two different executions. -/
theorem same_header {d : Block} {n : Meta} {qs : List Receipt} {t v : State}
    {ys : List Item} {es : List Mutation.Edit} {x : Finality.Header} {y : Timing}
    (left : Sealed e h m parent clock s items rs u edits b)
    (right : Sealed e h n x y t ys qs v es d) (same : b.header = d.header)
    (free : ∀ k, ¬ExceptionOn h b.state d.state k) :
    b.state = d.state ∧ ∀ r ∈ rs, (∃ q ∈ qs, packet r = packet q ∧ m r = n q) ∨
      txRootException h b.tx d.tx (txID h r) := by
  have rep := right.represents
  rw [← same] at rep
  have tx : root (txHash h) b.tx = root (txHash h) d.tx := by
    rw [← left.txRoot,← right.txRoot,same]
  exact ⟨starting_state left.represents rep free,
    fun _ hr => root_binding left.transactions right.transactions tx hr⟩

theorem observed {V : Type} {f : Ancestry.Family V} {a c : Ancestry.Cert V} {i : Nat}
    {d : Block} {n : Meta} {qs : List Receipt} {t v : State}
    {ys : List Item} {es : List Mutation.Edit} {x : Finality.Header} {y : Timing}
    (ev : Ancestry.Evidence f) (rules : Ancestry.Conditions f a)
    (oc : f.observed c) (later : a.height ≤ c.height) (pos : 0 < i) (lim : i ≤ a.height)
    (left : Sealed e f.h m parent clock s items rs u edits b)
    (right : Sealed e f.h n x y t ys qs v es d)
    (hb : a.ledger i = b.header) (hd : c.ledger i = d.header)
    (free : ∀ k, ¬ExceptionOn f.h b.state d.state k)
    (safe : ∀ k, ¬txRootException f.h b.tx d.tx k) :
    b.state = d.state ∧ ∀ r ∈ rs, ∃ q ∈ qs, packet r = packet q ∧ m r = n q := by
  have eq := (Ancestry.cross_height ev rules oc later).2 i pos lim
  rw [hb,hd] at eq
  obtain ⟨same,matching⟩ := same_header left right eq.symm free
  exact ⟨same,fun r hr => (matching r hr).resolve_right (safe _)⟩

end
end XRPL.Seal

