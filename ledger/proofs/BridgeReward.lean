import BridgeTransfer

/-! Distribute a fixed share in witness order inside the inner sandbox.
    Include failed attempts and self-transfers in the execution record. -/
namespace XRPL.BridgeReward
open BridgeTransfer

abbrev Event := Nat × Int

structure Result where
  code : Int
  accounts : Accounts
  events : List Event

def payment (payer recipient : Nat) (share : Int) : Request :=
  {src := payer,dst := recipient,amount := share}

def stop (code : Int) := code == 104 || code == 144

def run (e : Env) (s : Accounts) (payer : Nat) (share : Int) : List Nat → Result
  | [] => ⟨0,s,[]⟩
  | a::as =>
    let post := transfer e s (payment payer a share)
    if stop post.code then ⟨post.code,post.accounts,[(a,post.code)]⟩ else
    let tail := run e post.accounts payer share as
    ⟨tail.code,tail.accounts,(a,post.code)::tail.events⟩

def successes (events : List Event) :=
  (events.filter (fun z => z.2 == 0)).map Prod.fst

def distributed (share : Int) (events : List Event) : Int :=
  share * (successes events).length

def finish (s : Accounts) (pool share : Int) (as : List Nat) (r : Result) : Result :=
  if as.isEmpty then ⟨0,s,[]⟩
  else if r.code ≠ 0 then r
  else if distributed share r.events > pool then {r with code := 144}
  else r

def pay (e : Env) (s : Accounts) (payer : Nat) (pool share : Int) (as : List Nat) : Result :=
  finish s pool share as (run e s payer share as)

variable {e : Env} {s : Accounts} {payer a : Nat} {share pool : Int}
  {as xs : List Nat} {r : Result}

theorem stop_iff (c : Int) : stop c = true ↔ c = 104 ∨ c = 144 := by simp [stop]

theorem kept (e : Env) (s : Accounts) (payer : Nat) (pool share : Int) (as : List Nat) :
    let r := run e s payer share as
    let out := pay e s payer pool share as
    out.accounts = r.accounts ∧ out.events = r.events := by
  cases as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as =>
    simp only [pay,finish,List.isEmpty_cons,Bool.false_eq_true,if_false]
    split <;> first | exact ⟨rfl,rfl⟩ | split <;> exact ⟨rfl,rfl⟩

theorem empty (e : Env) (s : Accounts) (payer : Nat) (pool share : Int) :
    pay e s payer pool share [] = ⟨0,s,[]⟩ := rfl

theorem aborted (fatal : stop (transfer e s (payment payer a share)).code = true) (as : List Nat) :
    run e s payer share (a::as) =
      ⟨(transfer e s (payment payer a share)).code,s,
        [(a,(transfer e s (payment payer a share)).code)]⟩ := by
  have ne : (transfer e s (payment payer a share)).code ≠ 0 := by
    rw [stop_iff] at fatal
    omega
  simp only [run,fatal,if_true,failure ne]

theorem skipped (bad : (transfer e s (payment payer a share)).code ≠ 0)
    (soft : stop (transfer e s (payment payer a share)).code = false) (as : List Nat) :
    (run e s payer share (a::as)).accounts = (run e s payer share as).accounts ∧
    (run e s payer share (a::as)).code = (run e s payer share as).code ∧
    successes (run e s payer share (a::as)).events = successes (run e s payer share as).events := by
  simp [run,soft,failure bad,successes,bad]

theorem ignored_self (e : Env) (s : Accounts) (payer : Nat) (share : Int) (as : List Nat) :
    (run e s payer share (payer::as)).accounts = (run e s payer share as).accounts ∧
    successes (run e s payer share (payer::as)).events =
      payer :: successes (run e s payer share as).events := by
  simp [run,self e s (r := payment payer payer share) rfl,stop,successes]

theorem terminal (e : Env) (s : Accounts) (payer : Nat) (share : Int) (as : List Nat) :
    let r := run e s payer share as
    (r.code = 0 ∧ r.events.map Prod.fst = as ∧ ∀ ev ∈ r.events, stop ev.2 = false) ∨
    (stop r.code = true ∧ ∃ pre a tail,
      r.events = pre ++ [(a,r.code)] ∧ as = pre.map Prod.fst ++ a::tail ∧
        ∀ ev ∈ pre, stop ev.2 = false) := by
  induction as generalizing s with
  | nil => exact .inl ⟨rfl,rfl,by simp [run]⟩
  | cons a as ih =>
    let p := transfer e s (payment payer a share)
    cases hit : stop p.code with
    | true =>
      rw [aborted hit]
      exact .inr ⟨hit,[],a,as,rfl,rfl,by simp⟩
    | false =>
      simp only [run,show stop (transfer e s (payment payer a share)).code = false from hit,
        Bool.false_eq_true,if_false]
      rcases ih p.accounts with ⟨yes,all,rest⟩|⟨fatal,pre,last,tail,events,rewards,rest⟩
      · exact .inl ⟨yes,congrArg (List.cons a) all,List.forall_mem_cons.mpr ⟨hit,rest⟩⟩
      exact .inr ⟨fatal,(a,p.code)::pre,last,tail,congrArg (List.cons (a,p.code)) events,
        congrArg (List.cons a) rewards,List.forall_mem_cons.mpr ⟨hit,rest⟩⟩

theorem status (e : Env) (s : Accounts) (payer : Nat) (pool share : Int) (as : List Nat) :
    let out := pay e s payer pool share as
    out.code = 0 ∨ out.code = 104 ∨ out.code = 144 := by
  have codes : (run e s payer share as).code = 0 ∨
      stop (run e s payer share as).code = true :=
    (terminal e s payer share as).imp And.left And.left
  rw [stop_iff] at codes
  simp only [pay,finish]
  split
  · exact .inl rfl
  split
  · exact codes
  split
  · exact .inr (.inr rfl)
  exact codes

theorem accepted (e : Env) (s : Accounts) (payer : Nat) (pool share : Int) (as : List Nat) :
    let r := run e s payer share as
    (pay e s payer pool share as).code = 0 ↔
      r.code = 0 ∧ (as = [] ∨ distributed share r.events ≤ pool) := by
  cases as with
  | nil => simp [pay,finish,run]
  | cons a as =>
    simp only [pay,finish,List.isEmpty_cons,Bool.false_eq_true,if_false,List.cons_ne_nil,false_or]
    split
    · rename_i bad
      simp [bad]
    split <;> simp_all <;> omega

theorem within (ok : (pay e s payer pool share as).code = 0) (lo : 0 ≤ pool) :
    distributed share (pay e s payer pool share as).events ≤ pool := by
  rw [(kept ..).2]
  rcases ((accepted ..).mp ok).2 with rfl|bounded
  · simpa [distributed,run,successes]
  exact bounded

theorem length_bound (e : Env) (s : Accounts) (payer : Nat) (share : Int) (as : List Nat) :
    (successes (run e s payer share as).events).length ≤ as.length := by
  unfold successes
  rw [List.length_map]
  refine Nat.le_trans (List.length_filter_le ..) ?_
  rcases terminal e s payer share as with ⟨_,all,_⟩|⟨_,pre,a,rest,endAt,inputs,_⟩
  · simpa using Nat.le_of_eq (congrArg List.length all)
  rw [endAt]
  have len := congrArg List.length inputs
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at len ⊢
  omega

theorem budget (e : Env) (s : Accounts) (payer : Nat)
    (positive : 0 ≤ share) (enough : share * (as.length : Int) ≤ pool) :
    distributed share (run e s payer share as).events ≤ pool := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (length_bound ..)) positive) enough

theorem floor_budget (e : Env) (s : Accounts) (payer : Nat) (pool : Nat) (as : List Nat)
    (shareEq : share = (pool / as.length : Nat)) :
    distributed share (run e s payer share as).events ≤ pool := by
  subst share
  exact budget _ _ _ (Int.ofNat_nonneg _) (by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.div_mul_le_self ..))

theorem conserved_run (e : Env) (s : Accounts) (share : Int) (nd : xs.Nodup)
    (src : payer ∈ xs) (dst : ∀ d ∈ as, d ∈ xs) :
    total (run e s payer share as).accounts xs = total s xs := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    have step := BridgeTransfer.conserved (r := payment payer a share) e s nd src
      (dst a List.mem_cons_self)
    simp only [run]
    split
    · exact step
    exact (ih _ (fun d mem => dst d (List.mem_cons_of_mem _ mem))).trans step

theorem conserved (e : Env) (s : Accounts) (pool share : Int) (nd : xs.Nodup)
    (src : payer ∈ xs) (dst : ∀ d ∈ as, d ∈ xs) :
    total (pay e s payer pool share as).accounts xs = total s xs := by
  rw [(kept ..).1]
  exact conserved_run e s share nd src dst

def net (payer : Nat) (share : Int) (k : Nat) (events : List Event) : Int :=
  ((successes events).map (fun d =>
    (if k = d then share else 0) - (if k = payer then share else 0))).sum

theorem net_cons (a payer k : Nat) (share code : Int) (rest : List Event) :
    net payer share k ((a,code)::rest) =
      (if code = 0 then (if k = a then share else 0) - (if k = payer then share else 0)
        else 0) + net payer share k rest := by
  by_cases zero : code = 0 <;> simp [zero,net,successes]

theorem exact_run (e : Env) (s : Accounts) (payer : Nat) (share : Int) (as : List Nat) (k : Nat) :
    drops (run e s payer share as).accounts k =
      drops s k + net payer share k (run e s payer share as).events := by
  induction as generalizing s with
  | nil => simp [run,net,successes]
  | cons a as ih =>
    simp only [run]
    split
    · rw [net_cons]
      simpa only [net,successes,List.filter_nil,List.map_nil,List.sum_nil,Int.add_zero] using
        (BridgeTransfer.change e s (payment payer a share) k)
    rw [ih,BridgeTransfer.change,net_cons,Int.add_assoc]
    rfl

theorem amount (e : Env) (s : Accounts) (payer : Nat) (pool share : Int) (as : List Nat) (k : Nat) :
    drops (pay e s payer pool share as).accounts k =
      drops s k + net payer share k (pay e s payer pool share as).events := by
  rw [(kept ..).1,(kept ..).2]
  exact exact_run ..

end XRPL.BridgeReward
