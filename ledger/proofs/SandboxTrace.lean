import SandboxBalance

/-! Synthesize each payment's pre-credit observation from the running
    balance rather than assuming a relationship across completed tables. -/
namespace XRPL.SandboxTrace
open Sandbox SandboxMerge SandboxHook SandboxBalance

structure Movement where
  paid : Nat
  received : Nat
  make : Int → Event

def endAt (m : Movement) (n : Int) := n - m.paid + m.received

def realizes (q : Query) (m : Movement) :=
  ∀ n, q (record (m.make n)) = some ⟨m.paid,n⟩

def cost (xs : List Movement) : Nat := (xs.map Movement.paid).sum
def income (xs : List Movement) : Nat := (xs.map Movement.received).sum

def execute : List Movement → Int → List Event × Int
  | [],n => ([],n)
  | m::ms,n =>
    let rest := execute ms (endAt m n)
    (m.make n :: rest.1,rest.2)

def stack : List (List Movement) → Int → List Table × Int
  | [],n => ([],n)
  | g :: gs,n =>
    let (es,b) := execute g n
    let (ls,fin) := stack gs b
    (ls ++ [layer es],fin)

variable {q : Query} {n : Int} {ms : List Movement} {gs : List (List Movement)}

theorem execution (ms : List Movement) (n : Int) :
    (execute ms n).2 = n - cost ms + income ms := by
  induction ms generalizing n with
  | nil => simp [execute,cost,income]
  | cons m ms ih =>
    simp only [execute,ih,endAt,cost,income,List.map_cons,List.sum_cons]
    omega

theorem layer_first (f : projects q) (zero : q {} = none)
    (h : ∀ m ∈ ms, realizes q m) (n : Int) :
    q (layer (execute ms n).1) =
      if ms.isEmpty then none else some ⟨cost ms,n⟩ := by
  induction ms generalizing n with
  | nil => exact zero
  | cons m ms ih =>
    have a := h m List.mem_cons_self n
    have b := ih (fun z k => h _ (List.mem_cons_of_mem m k)) (endAt m n)
    have first : (execute (m::ms) n).1 = [m.make n] ++ (execute ms (endAt m n)).1 := rfl
    rw [first,split_layer,f,one,a,b]
    cases ms <;> simp [lift,holder,cost]

theorem extend (ss : List Table) (t : Table) (x y z : Int)
    (h : Consistent q ss z y) (k : Consistent q [t] y x) :
    Consistent q (ss ++ [t]) z x := by
  induction ss generalizing z with
  | nil =>
    rw [Consistent] at h
    subst z
    exact k
  | cons s ss ih =>
    rw [List.cons_append,Consistent]
    rw [Consistent] at h
    cases e : q s <;> rw [e] at h
    · exact ih _ h
    exact ⟨h.1,ih _ h.2⟩

theorem sum_join (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem accounting (f : projects q) (zero : q {} = none)
    (h : ∀ m ∈ gs.flatten, realizes q m) (n : Int) :
    let r := stack gs n
    Consistent q r.1 r.2 n ∧ bill q r.1 = cost gs.flatten ∧
    r.2 = n - cost gs.flatten + income gs.flatten := by
  induction gs generalizing n with
  | nil => simp [stack,bill,cost,income,Consistent]
  | cons g gs ih =>
    simp only [List.flatten_cons,List.forall_mem_append] at h
    have fact := layer_first f zero h.1 n
    obtain ⟨co,price,fin⟩ := ih h.2 (execute g n).2
    simp only [stack,List.flatten_cons]
    refine ⟨extend _ _ n _ _ co ?_,?_,?_⟩
    · rw [Consistent,fact,execution]
      cases g <;> simp [Consistent,cost,income] <;> omega
    · unfold bill cost at *
      rw [List.filterMap_append,List.map_append,sum_join,price,List.map_append,
          sum_join]
      cases g <;> simp [fact,Nat.add_comm]
    · rw [fin,execution]
      simp only [cost,income,List.map_append,sum_join]
      omega

theorem partition (f : projects q) (zero : q {} = none)
    (h : ∀ m ∈ gs.flatten, realizes q m) (n : Int) :
    let r := stack gs n
    available r.2 (total r.1 q r.2) = n - cost gs.flatten := by
  obtain ⟨ok,eq,_⟩ := accounting f zero h n
  exact (exact_debits ok).2.2.trans (by rw [eq])

def send (a b c amount : Nat) : Movement :=
  ⟨amount,0,fun original => .iou a b c amount original⟩

def receive (a b c amount : Nat) : Movement :=
  ⟨0,amount,fun original => .iou b a c amount (-original)⟩

theorem transfer {a b c : Nat} (ne : a ≠ b)
    (h : ∀ m ∈ gs.flatten, ∃ k, m = send a b c k ∨ m = receive a b c k) (n : Int) :
    let r := stack gs n
    iou r.1 a b c r.2 = if b = 0 then max 0 (n - cost gs.flatten) else n - cost gs.flatten := by
  let q : Query := fun s => adjust s a b c
  have ok : ∀ m ∈ gs.flatten, realizes q m := by
    intro m k v
    obtain ⟨t,rfl|rfl⟩ := h m k
    · exact SandboxRecord.sender
    · simp only [q,receive,SandboxRecord.receiver (Ne.symm ne),Int.neg_neg]
  have v := partition (lines a b c) rfl ok n
  simp only [iou,v]

end XRPL.SandboxTrace
