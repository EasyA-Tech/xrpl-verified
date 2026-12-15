import ProposalSpend
import ProposalCancel

/-! Concrete native Payment subset of the neutralized signing comparison. -/
namespace XRPL.ProposalStream
open ProposalHelpers ProposalPayload NativeWire
open PaymentPacket (Packet)

def arranged (p : Packet) (k : Nat) : List Part :=
  [(65538,putBE 2 0),(131076,putBE 4 0),(131113,putBE 4 k),
    (393217,amount p.amount),(393224,amount p.fee),(458755,[0]),
    (524289,account (some p.src)),(524291,account (some p.dst))]

theorem arranged_order (p : Packet) (k : Nat) : Strict (arranged p k) := by
  simp [Strict,arranged]

theorem arranged_perm (p : Packet) (k : Nat) :
    (fields (payment p k) ++ (payment p k).payload).Perm (arranged p k) := by
  have reorder := List.perm_append_comm (α := Part)
    (l₁ := [(458755,[0]),(524289,account (some p.src))])
    (l₂ := [(393217,amount p.amount),(393224,amount p.fee)])
  exact List.Perm.cons (65538,putBE 2 0) (List.Perm.cons (131076,putBE 4 0)
    (List.Perm.cons (131113,putBE 4 k)
      (reorder.append_right [(524291,account (some p.dst))])))

variable {p q : Packet} {k j : Nat}

theorem payment_selected (src : p.src < 2^160) (ticket : k < 2^32) :
    selected (payment p k) = arranged p k := by
  have ok := (payment_ok (p := p) src ticket).1
  exact ordered_eq (ordered ok) (arranged_order p k) ((parts ok).trans (arranged_perm p k))

theorem payment_stream (src : p.src < 2^160) (ticket : k < 2^32) :
    bytes (payment p k) =
      [0x12,0,0,0x24,0,0,0,0,0x20,41] ++ (putBE 4 k ++
      (amountField false p.amount ++ (amountField true p.fee ++
      ([0x73,0] ++ (accountField false p.src ++ accountField true p.dst))))) := by
  rw [bytes,payment_selected src ticket]
  simp only [arranged,emit,List.append_nil,amountField,accountField,List.cons_append]
  rfl

theorem amount_unique {u v : Int} (hu : fitsXRP u) (hv : fitsXRP v) :
    amount u = amount v ↔ u = v := by
  refine ⟨fun eq => ?_,congrArg amount⟩
  have a := (readAmount_iff (amount u ++ []) [] u).mpr ⟨hu,rfl⟩
  have b := (readAmount_iff (amount v ++ []) [] v).mpr ⟨hv,rfl⟩
  rw [eq,b] at a
  exact (Prod.mk.inj (Option.some.inj a)).1.symm

theorem account_unique {u v : Nat} (hu : u < 2^160) (hv : v < 2^160) :
    account (some u) = account (some v) ↔ u = v := by
  refine ⟨fun eq => ?_,fun e => by rw [e]⟩
  have a := (readAccount_iff (account (some u) ++ []) [] (some u)).mpr ⟨hu,rfl⟩
  have b := (readAccount_iff (account (some v) ++ []) [] (some v)).mpr ⟨hv,rfl⟩
  rw [eq,b] at a
  exact Option.some.inj (Prod.mk.inj (Option.some.inj a)).1.symm

theorem payload_equal (hp : PaymentPacket.Valid p) (hq : PaymentPacket.Valid q) :
    payloadMatches (payment p k) (payment q j) = true ↔
      p.src = q.src ∧ k = j ∧ p.amount = q.amount ∧ p.fee = q.fee ∧ p.dst = q.dst := by
  rw [payload_iff]
  simp only [payment,List.cons.injEq,Option.some.injEq,Prod.mk.injEq,true_and,and_true,
    amount_unique (legal_fits hp.amount) (legal_fits hq.amount),
    amount_unique (legal_fits hp.fee) (legal_fits hq.fee),account_unique hp.dst.2 hq.dst.2]

theorem stream_iff (hp : PaymentPacket.Valid p) (hq : PaymentPacket.Valid q)
    (hk : k < 2^32) (hj : j < 2^32) :
    bytes (payment p k) = bytes (payment q j) ↔
      p.src = q.src ∧ k = j ∧ p.amount = q.amount ∧ p.fee = q.fee ∧ p.dst = q.dst := by
  have left := payment_ok (p := p) hp.src.2 hk
  have right := payment_ok (p := q) hq.src.2 hj
  exact (bytes_iff left.1 right.1 left.2.1 right.2.1).trans (payload_equal hp hq)


def stored (p : Packet) (k owner expiration : Nat) : Row :=
  ⟨owner,binding (payment p k),some expiration,0,none⟩

theorem stored_bytes (hp : PaymentPacket.Valid p) (hk : k < 2^32) (owner expiration : Nat) :
    bytes (stored p k owner expiration).tx = bytes (payment p k) :=
  same_bytes (payment_ok hp.src.2 hk)

theorem payment_ticket (p : Packet) (k : Nat) : proxy (payment p k) = some (p.src,k) := rfl

theorem may_consume {lookup : Ticket → Option Row} {owner expiration : Nat}
    (hp : PaymentPacket.Valid p) (hq : PaymentPacket.Valid q)
    (hit : lookup (q.src,j) = some (stored p k owner expiration)) :
    canConsumeTicket lookup (payment q j) = true ↔
      p.src = q.src ∧ k = j ∧ p.amount = q.amount ∧ p.fee = q.fee ∧ p.dst = q.dst := by
  rw [reserved (payment_ticket q j) hit]
  exact payload_equal hp hq

theorem expiration_boundary (p : Packet) (k owner expiration account seq : Nat)
    (id : Nat) (nz : id ≠ 0) :
    ProposalCancel.claim id account expiration seq (some (stored p k owner expiration)) = 0 :=
  ProposalCancel.ended nz (terminal_iff.mpr (.inl ⟨expiration,rfl,Nat.le_refl _⟩)) _

theorem ledger_boundary (tx : Tx) (n : Nat) (endAt : tx.lastLedger = some n) :
    isTerminal 0 n none tx = false ∧ isTerminal 0 (n+1) none tx = true := by
  simp [isTerminal,expired,endAt]

theorem example_cancel :
    let row := stored PaymentPacket.fixture 9 31 300
    let f : DeleteFacts := ⟨true,true,true,true⟩
    ProposalCancel.execute 11 41 299 1 (some row) f = ⟨139,some row,0⟩ ∧
    ProposalCancel.execute 11 41 300 1 (some row) f = ⟨0,none,-5⟩ ∧
    ProposalCancel.execute 11 1 299 1 (some row) f = ⟨0,none,-5⟩ ∧
    ProposalCancel.execute 11 31 299 1 (some row) f = ⟨0,none,-5⟩ := by
  decide

theorem example_release :
    let row := stored PaymentPacket.fixture 9 31 300
    let lookup := fun ticket : Ticket => if ticket = (1,9) then some row else none
    let tx := payment PaymentPacket.fixture 9
    let changed := payment {PaymentPacket.fixture with fee := 14} 9
    canConsumeTicket lookup tx = true ∧
    canConsumeTicket lookup changed = false ∧
    canConsumeTicket (fun _ => none) changed = true := by
  decide

end XRPL.ProposalStream
