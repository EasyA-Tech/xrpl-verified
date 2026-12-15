import BookSet
import Ordering

/-! Derive every component of the canonical comparator from a candidate
    transaction tree and ordinary sequence-number payment packets. -/
namespace XRPL.BookOrder
open SHAMap (Digest Tree)
open PaymentPacket (Packet Valid encode)
open Ordering (Tx canon rank before)
open BookSet (key salt ids)

def word (d : Digest) : BitVec 256 := BitVec.ofNat 256 (Finality.number (List.ofFn d))
def item (p : Packet) : Tx Packet :=
  ⟨BitVec.ofNat 160 p.src,false,BitVec.ofNat 32 p.seq,word (key p),p⟩

def order (t : Tree) (ps : List Packet) :=
  (canon (word (salt t)) (ps.map item)).map Tx.data

def decode : List (List Nat) → Option (List Packet)
  | [] => some []
  | bs :: xs => do
    let p ← LocalPayment.checked bs
    let ps ← decode xs
    some (p::ps)

def prepare (xs : List (List Nat)) : Option (Tree × List Packet) := do
  let ps ← decode xs
  let t ← BookSet.build ps
  some (t,order t ps)

variable {ps qs : List Packet} {xs ys : List (List Nat)} {t : Tree} {p q : Packet}

theorem exact_word (d : Digest) : (word d).toNat = Finality.number (List.ofFn d) := by
  have h := (PayEncoding.put_number (List.ofFn d)).1
  rw [List.length_ofFn] at h
  exact Nat.mod_eq_of_lt h

theorem word_inj {d e : Digest} (he : word d = word e) : d = e := by
  have eq := congrArg BitVec.toNat he
  rw [exact_word,exact_word] at eq
  exact SHAMap.ofFn_unique (Finality.number_aux _ _ (by simp) 0 0 eq).2

theorem components (h : Valid p) : (item p).account.toNat = p.src ∧
    Ordering.proxy (item p) = p.seq ∧
    (item p).txid.toNat = Finality.number (List.ofFn (key p)) :=
  ⟨Nat.mod_eq_of_lt h.src.2,by simp [Ordering.proxy,item,Nat.mod_eq_of_lt h.seq],
    exact_word _⟩

theorem earlier (h : Valid p) (g : Valid q) (same : p.src = q.src) (lt : p.seq < q.seq)
    (s : BitVec 256) : before s (item p) (item q) = true := by
  have equal : (item p).account = (item q).account := by simp [item,same]
  simp only [before,equal,Nat.lt_irrefl,gt_iff_lt,if_false,
    (components h).2.1,(components g).2.1,lt,if_true]

theorem unique (nd : (ids ps).Nodup) (s : BitVec 256) :
    Ordering.Unique s (ps.map item) := by
  apply Ordering.distinct_ids_suffice
  rw [List.map_map]
  apply List.pairwise_map.mpr
  have diff : ps.Pairwise (fun a b => key a ≠ key b) := List.pairwise_map.mp nd
  exact diff.imp fun ne eq => ne (word_inj eq)

theorem perm (t : Tree) (ps : List Packet) : (order t ps).Perm ps := by
  simpa [item,Function.comp_def] using
    (Ordering.canon_perm (word (salt t)) (ps.map item)).map Tx.data

theorem invariant (h : ps.Perm qs) (nd : (ids ps).Nodup) (t : Tree) :
    order t ps = order t qs := by
  rw [order,order,Ordering.canon_invariant (unique nd _) (h.map item)]

theorem roundtrip (t : Tree) (ps : List Packet) :
    (order t ps).map item = canon (word (salt t)) (ps.map item) := by
  rw [order,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro x mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ((Ordering.canon_perm _ _).mem_iff.mp mem)
  rfl

theorem sorted (nd : (ids ps).Nodup) (t : Tree) :
    (order t ps).Pairwise (fun p q => before (word (salt t)) (item p) (item q) = true) := by
  have rel := Ordering.canon_strict (unique nd (word (salt t)))
  rw [← roundtrip] at rel
  exact List.pairwise_map.mp rel

theorem decode_iff : decode xs = some ps ↔ (∀ p ∈ ps, Valid p) ∧ xs = ps.map encode := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp [decode]
  | cons bs xs ih =>
    simp only [decode,Option.bind_eq_bind,Option.bind_eq_some]
    constructor
    · rintro ⟨p,hit,qs,tail,hs⟩
      obtain rfl := Option.some.inj hs
      obtain ⟨val,rfl⟩ := (LocalPayment.checked_iff _ _).mp hit
      obtain ⟨all,rfl⟩ := ih.mp tail
      exact ⟨List.forall_mem_cons.mpr ⟨val,all⟩,rfl⟩
    cases ps with
    | nil => simp
    | cons p ps =>
      simp only [List.map_cons,List.cons.injEq,List.forall_mem_cons]
      rintro ⟨⟨h,k⟩,rfl,rfl⟩
      exact ⟨_,(LocalPayment.checked_iff _ _).mpr ⟨h,rfl⟩,_,ih.mpr ⟨k,rfl⟩,rfl⟩

theorem reorder (h : xs.Perm ys) (ok : decode xs = some ps) :
    ∃ qs, decode ys = some qs ∧ ps.Perm qs := by
  obtain ⟨val,rfl⟩ := decode_iff.mp ok
  let read := fun bs => (LocalPayment.checked bs).getD ⟨0,0,0,[],[],0,0⟩
  have left (a : Packet) (mem : a ∈ ps) : read (encode a) = a := by
    simp [read,(LocalPayment.checked_iff _ _).mpr ⟨val a mem,rfl⟩]
  have same : (ps.map encode).map read = ps := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) left).trans (List.map_id _)
  have pm := h.map read
  rw [same] at pm
  refine ⟨_,decode_iff.mpr ⟨fun a m => val a (pm.mem_iff.mpr m),?_⟩,pm⟩
  rw [List.map_map]
  symm
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro bs mem
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr mem)
  exact congrArg encode (left p hp)

theorem prepare_iff : prepare xs = some (t,qs) ↔
    ∃ ps, xs = ps.map encode ∧ BookSet.Certified ps t ∧ qs = order t ps := by
  simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some]
  constructor
  · rintro ⟨ps,hit,u,tree,out⟩
    obtain ⟨h,g⟩ := decode_iff.mp hit
    cases Option.some.inj out
    exact ⟨ps,g,BookSet.certify h tree,rfl⟩
  rintro ⟨ps,rfl,cert,rfl⟩
  exact ⟨ps,decode_iff.mpr ⟨cert.valid,rfl⟩,t,(BookSet.build_iff cert.valid).mpr cert,rfl⟩

theorem move (h : xs.Perm ys) (hit : prepare xs = some (t,qs)) :
    prepare ys = some (t,qs) := by
  obtain ⟨ps,rfl,cert,rfl⟩ := prepare_iff.mp hit
  obtain ⟨rs,ok,pm⟩ := reorder h (decode_iff.mpr ⟨cert.valid,rfl⟩)
  obtain ⟨val,rfl⟩ := decode_iff.mp ok
  have built := (BookSet.build_iff cert.valid).mpr cert
  rw [BookSet.permutation pm] at built
  exact prepare_iff.mpr ⟨rs,rfl,BookSet.certify val built,invariant pm cert.unique _⟩

theorem permutation (h : xs.Perm ys) : prepare xs = prepare ys := by
  apply Option.eq_of_eq_some
  rintro ⟨_,_⟩
  exact ⟨move h,move h.symm⟩
end XRPL.BookOrder
