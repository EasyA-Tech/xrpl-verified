import PoolPostWords

namespace XRPL.PoolPostSeries
open PoolPostRows PoolPostWords
open PoolSwapSequence (live total)

structure Payment where
  market : PoolFillReplay.Market
  cfg : FlowRound.Config
  observe : FlowEngine.Observe
  ops : FlowCleanup.Query
  base : Nat
  slots : List Nat

def run (p : Payment) :=
  FlowEngine.execute p.cfg p.observe p.ops p.base p.slots

def attempt (p : Payment) (r : Rows) :=
  PoolPostPayment.postResult p.market r p.cfg.terms (run p)

def result (p : Payment) :=
  FlowFinish.publish p.base (FlowEngine.output p.cfg.terms (run p))

def amount (p : Payment) (r : Rows) : BookStep.Amounts :=
  if (attempt p r).isSome then (result p).amount else ⟨0,0⟩

def step (p : Payment) (r : Rows) := (attempt p r).getD r

def finish (r : Rows) : List Payment → Rows
  | [] => r
  | p :: ps => finish (step p r) ps

def net (r : Rows) : List Payment → BookStep.Amounts
  | [] => ⟨0,0⟩
  | p :: ps => StepTotal.plus (amount p r) (net (step p r) ps)

def charged (r : Rows) : List Payment → Prop
  | [] => False
  | p :: ps => (0 < (amount p r).pay ∧ 0 < p.market.pool.fee) ∨ charged (step p r) ps

def history (r : Rows) : List Payment → Prop
  | [] => True
  | p :: ps => Bounded (step p r) ∧ live (reserves (step p r)) ∧
    Words r (step p r) (amount p r).pay (amount p r).get ∧
    history (step p r) ps

variable {r u v : Rows} {x y a b : Nat}

theorem add (h : Exact r u x y) (k : Exact u v a b) : Exact r v (x+a) (y+b) := by
  unfold Exact at *
  exact ⟨by omega,by omega,by omega,by omega,h.2.2.2.2.1 ▸ k.2.2.2.2.1,
    k.2.2.2.2.2.trans h.2.2.2.2.2⟩

theorem one (p : Payment) (l : live (reserves r)) :
    let v := step p r
    Exact r v (amount p r).pay (amount p r).get ∧ live (reserves v) ∧
      total (reserves r) ≤ total (reserves v) ∧
      (0 < (amount p r).pay → 0 < p.market.pool.fee → total (reserves r) < total (reserves v)) := by
  unfold step amount
  cases e : attempt p r with
  | none =>
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,l,Nat.le_refl _,fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | some next =>
    obtain ⟨_,exactRows,_,live',ge,gt,_⟩ := PoolPostPayment.settled
      p.cfg p.observe p.ops p.base p.slots (market := p.market) l e
    exact ⟨exactRows,live',ge,gt⟩

theorem series (ps : List Payment) (h : Bounded r) (l : live (reserves r)) :
    let v := finish r ps
    let a := net r ps
    Exact r v a.pay a.get ∧ history r ps ∧ Bounded v ∧ live (reserves v) ∧
    total (reserves r) ≤ total (reserves v) ∧
    (charged r ps → total (reserves r) < total (reserves v)) := by
  induction ps generalizing r with
  | nil => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro,h,l,Nat.le_refl _,False.elim⟩
  | cons p ps ih =>
    obtain ⟨a,b,c,d⟩ := one p l
    have ok := preserve h (PoolPostRows.conserved a)
    obtain ⟨e,f,g,i,j,k⟩ := ih ok b
    refine ⟨add a e,⟨ok,b,words h a,f⟩,g,i,Nat.le_trans c j,?_⟩
    intro charge
    rcases charge with ⟨pay,fee⟩|tail
    · exact Nat.lt_of_lt_of_le (d pay fee) j
    · exact Nat.lt_of_le_of_lt c (k tail)

theorem cumulative (ps : List Payment) (h : Bounded r) (l : live (reserves r)) :
    let v := finish r ps
    let a := net r ps
    Conserved r v ∧ Words r v a.pay a.get ∧
      a.pay ≤ r.payer.row.balance ∧ a.get < (reserves r).b := by
  obtain ⟨e,_,_,positive,_,_⟩ := series ps h l
  refine ⟨PoolPostRows.conserved e,words h e,?_,?_⟩
  · have := e.1; omega
  · have := e.2.2.1; have := positive.2; omega

end XRPL.PoolPostSeries
