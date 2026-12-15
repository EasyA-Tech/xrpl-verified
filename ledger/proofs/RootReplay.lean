import RootView
import RootEffects

/-! Concrete required-field account writes and metadata for any already
    admitted chain. The result code for a fee-only claim is supplied. -/
namespace XRPL.RootReplay
open SHAMap AccountJournal Pipeline Settlement RootCodec RootEffects RootView
open scoped Classical
noncomputable section

abbrev Changes := List Footprint.Change

def put (k : Key) (x : Row) : Mutation.Edit := .update k (RootCodec.encode x)

def applyOne (e : Policy) (h : Hash) (height : Nat) (t : Tree) (r : Receipt) :
    Option (Tree × Changes) := do
  let id := TxMap.txID h r
  let src := e.key (packet r).src
  let x ← read t src
  if x.address ≠ (packet r).src ∨ ¬Compatible x id height then none else
  match r with
  | .paid p =>
    let dst := e.key p.dst
    let y ← read t dst
    if y.address ≠ p.dst ∨ ¬Compatible y id height ∨ src = dst then none else
    let v ← Mutation.commit t [put src (sent x p id height),put dst (received y p id height)]
    some (v,paymentChanges src dst x y p id height)
  | .charged p f =>
    let v ← Mutation.commit t [put src (charged x p f id height)]
    some (v,resetChanges src x p f id height)

def count : Receipt → Nat
  | .paid _ => 2
  | .charged _ _ => 1

structure Result (e : Policy) (h : Hash) (height : Nat) (rs : List Receipt)
    (t : Tree) (r : Receipt) (u : State) (v : Tree) (cs : Changes) : Prop where
  run : applyOne e h height t r = some (v,cs)
  post : Mirror e h height rs u v
  order : Sorted cs
  size : cs.length = count r
  ordinary : ∀ c ∈ cs, Footprint.Ordinary c
  frame : ∀ k, k ≠ e.key (posting r).src → k ≠ e.key (posting r).dst →
    lookup k 0 v = lookup k 0 t

variable {e : Policy} {h : Hash} {height : Nat} {rs : List Receipt} {s u : State}
  {t v : Tree} {r : Receipt} {cs : Changes} {bs : List Nat}
  {p : PaymentPacket.Packet} {a b : Account} {out : FeeOnly.Result}

theorem store_pair {src dst : Key} {x y : Row}
    (ok : Mutation.canonical t) (ne : src ≠ dst) (l : read t src = some x)
    (d : read t dst = some y) (sx dy : Row) :
    ∃ v, Mutation.commit t [put src sx,put dst dy] = some v ∧ Mutation.canonical v ∧
      lookup src 0 v = some (RootCodec.encode sx) ∧ lookup dst 0 v = some (RootCodec.encode dy) ∧
      ∀ k, k ≠ src → k ≠ dst → lookup k 0 v = lookup k 0 t := by
  have left := (RootView.read_iff.mp l).2
  have right := (RootView.read_iff.mp d).2
  have ready : Mutation.ready t [put src sx,put dst dy] := by
    simp [Mutation.ready,put,Mutation.Edit.key,Mutation.Edit.enabled,left,right,ne]
  obtain ⟨w,done⟩ := (Mutation.ready_iff ok.1 ready.1).mp ready
  have law := (Mutation.commit_correct ok.1 done).2
  refine ⟨w,done,Mutation.commit_canonical ok done,?_,?_,?_⟩
  · simp [law,Mutation.replay,put,Mutation.Edit.key,Mutation.Edit.value,Ne.symm ne]
  · simp [law,Mutation.replay,put,Mutation.Edit.key,Mutation.Edit.value]
  intro k hs hd
  simp [law,Mutation.replay,put,Mutation.Edit.key,Ne.symm hs,Ne.symm hd]

theorem store_one {src : Key} {x : Row} (ok : Mutation.canonical t)
    (l : read t src = some x) (sx : Row) :
    ∃ v, Mutation.commit t [put src sx] = some v ∧ Mutation.canonical v ∧
      lookup src 0 v = some (RootCodec.encode sx) ∧
      ∀ k, k ≠ src → lookup k 0 v = lookup k 0 t := by
  have left := (RootView.read_iff.mp l).2
  have ready : Mutation.ready t [put src sx] := by
    simp [Mutation.ready,put,Mutation.Edit.key,Mutation.Edit.enabled,left]
  obtain ⟨w,done⟩ := (Mutation.ready_iff ok.1 ready.1).mp ready
  have law := (Mutation.commit_correct ok.1 done).2
  refine ⟨w,done,Mutation.commit_canonical ok done,?_,?_⟩
  · simp [law,Mutation.replay,put,Mutation.Edit.key,Mutation.Edit.value]
  intro k hs
  simp [law,Mutation.replay,put,Mutation.Edit.key,Ne.symm hs]

theorem paid_step (codec : CodecOK e) (width : height < 2^32)
    (m : Mirror e h height rs s t) (mem : Receipt.paid p ∈ rs)
    (app : Applied e s bs p u a b) :
    ∃ v cs, Result e h height rs t (.paid p) u v cs := by
  have left : watched rs p.src := ⟨_,mem,Or.inl rfl⟩
  have right : watched rs p.dst := ⟨_,mem,Or.inr rfl⟩
  obtain ⟨x,hx,vx,nx,cx,rfl⟩ := extract m left app.source
  obtain ⟨y,hy,vy,ny,cy,rfl⟩ := extract m right app.dest
  let id := TxMap.txID h (.paid p)
  have one : Compatible x id height := cx _ mem
  have two : Compatible y id height := cy _ mem
  obtain ⟨cu,src,dst,other,_⟩ := effects codec m.abstractOk app
  have ne := app.checks.1
  have fit := app.checks.2.2.2.2.1
  obtain ⟨vs,vd⟩ := payment_valid (id := id) app vx vy width
  obtain ⟨v,done,cv,hs,hd,frame⟩ := store_pair m.storedOk ne hx hy
    (sent x p id height) (received y p id height)
  obtain ⟨len,all⟩ := payment_ordinary (e.key p.src) (e.key p.dst) x y p id height
  refine ⟨v,_,?_,?_,payment_sorted ne x y p id height,len,all,frame⟩
  · unfold id at one two done ⊢
    simp [applyOne,packet,hx,nx,one,hy,ny,two,ne,done]
  apply preserve m cu cv
  intro k
  by_cases l : k = e.key p.src
  · subst k
    exact Or.inr ⟨x,_,hx,vs,rfl,rfl,hs,by rw [project_sent fit,src]⟩
  by_cases d : k = e.key p.dst
  · subst k
    exact Or.inr ⟨y,_,hy,vd,rfl,rfl,hd,by rw [project_received,dst]⟩
  exact Or.inl ⟨frame k l d,by simp only [readAt,other k l d]⟩

theorem charged_step (codec : CodecOK e) (width : height < 2^32)
    (m : Mirror e h height rs s t) (mem : Receipt.charged out.packet out.fee ∈ rs)
    (app : FeeOnly.Claim e s bs out a) :
    ∃ v cs, Result e h height rs t (.charged out.packet out.fee) out.post v cs := by
  have left : watched rs out.packet.src := ⟨_,mem,Or.inl rfl⟩
  obtain ⟨x,hx,vx,nx,cx,rfl⟩ := extract m left app.ready.source
  let id := TxMap.txID h (.charged out.packet out.fee)
  have one : Compatible x id height := cx _ mem
  obtain ⟨cu,src,other⟩ := FeeOnly.source_only codec m.abstractOk app
  have fit := app.ready.checks.fits
  have vs := reset_valid (id := id) app vx width
  obtain ⟨v,done,cv,hs,frame⟩ := store_one m.storedOk hx (charged x out.packet out.fee id height)
  obtain ⟨len,all⟩ := reset_ordinary (e.key out.packet.src) x out.packet out.fee id height
  refine ⟨v,_,?_,?_,reset_sorted (e.key out.packet.src) x out.packet out.fee id height,
    len,all,fun k l _ => frame k l⟩
  · unfold id at one done ⊢
    simp [applyOne,packet,hx,nx,one,done]
  apply preserve m cu cv
  intro k
  by_cases l : k = e.key out.packet.src
  · subst k
    exact Or.inr ⟨x,_,hx,vs,rfl,rfl,hs,by rw [project_charged fit,src]⟩
  exact Or.inl ⟨frame k l,(other k l).2⟩

theorem step (codec : CodecOK e) (width : height < 2^32)
    (m : Mirror e h height rs s t) (mem : r ∈ rs) (app : Commit e s bs r u) :
    ∃ v cs, Result e h height rs t r u v cs := by
  cases app with
  | paid ap => exact paid_step codec width m mem ap
  | charged ap => exact charged_step codec width m mem ap

def replay (e : Policy) (h : Hash) (height : Nat) (code : Receipt → Nat) (t : Tree) :
    List Receipt → Option (List Record.Mark × Tree)
  | [] => some ([],t)
  | r :: rest => do
    let (w,changes) ← applyOne e h height t r
    let (ms,v) ← replay e h height code w rest
    some (⟨r,code r,Footprint.nodes changes⟩ :: ms,v)

def cap : Receipt → Nat
  | .paid _ => 291
  | .charged _ _ => 151

def Produced (z : Record.Mark) : Prop :=
  ∃ cs, Sorted cs ∧ cs.length = count z.receipt ∧
    (∀ c ∈ cs, Footprint.Ordinary c) ∧ z.body = Footprint.nodes cs

theorem bounded {z : Record.Mark} (gen : Produced z) :
    z.body.length + 11 ≤ cap z.receipt ∧ cap z.receipt ≤ 291 := by
  obtain ⟨changes,_,len,all,eq⟩ := gen
  rw [eq,← Metadata.length_encode 0 0]
  cases hz : z.receipt with
  | paid =>
    rw [hz] at len
    exact ⟨(Footprint.payment_bounds 0 0 (Nat.le_of_eq len)).2 all,by simp [cap]⟩
  | charged =>
    rw [hz] at len
    exact ⟨(Footprint.reset_bounds 0 0 (Nat.le_of_eq len)).2 all,by simp [cap]⟩

structure Trace (e : Policy) (h : Hash) (height : Nat) (code : Receipt → Nat)
    (watch : List Receipt) (t : Tree) (rs : List Receipt) (u : State)
    (ms : List Record.Mark) (v : Tree) : Prop where
  run : replay e h height code t rs = some (ms,v)
  post : Mirror e h height watch u v
  receipts : ms.map Record.Mark.receipt = rs
  generated : ∀ z ∈ ms, z.code = code z.receipt ∧ Produced z
  frame : ∀ k, k ∉ affected e rs → lookup k 0 v = lookup k 0 t

variable {watch : List Receipt} {code : Receipt → Nat} {ms : List Record.Mark}

theorem trace (codec : CodecOK e) (width : height < 2^32)
    (m : Mirror e h height watch s t) (sub : rs ⊆ watch)
    (chain : Chain e s rs u) (code : Receipt → Nat) :
    ∃ ms v, Trace e h height code watch t rs u ms v := by
  induction chain generalizing t with
  | nil => exact ⟨[],t,rfl,m,rfl,by simp,fun _ _ => rfl⟩
  | @cons s bs r w rs u app _ ih =>
    obtain ⟨mid,changes,first⟩ := step codec width m (sub List.mem_cons_self) app
    obtain ⟨ys,last,more⟩ := ih first.post (fun _ mem => sub (List.mem_cons_of_mem _ mem))
    refine ⟨⟨r,code r,Footprint.nodes changes⟩ :: ys,last,?_,more.post,?_,?_,?_⟩
    · simp [replay,first.run,more.run]
    · rw [List.map_cons,more.receipts]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ⟨rfl,changes,first.order,first.size,first.ordinary,rfl⟩
      exact more.generated z mem
    intro k outside
    simp only [affected,List.map_cons,Roster.participants,Roster.includeKey_mem,not_or] at outside
    exact (more.frame k outside.2.2).trans (first.frame k outside.1 outside.2.1)

theorem metadata_inputs (tr : Trace e h height code watch t rs u ms v)
    (nd : (rs.map wire).Nodup) (len : rs.length ≤ 2^32)
    (allowed : ∀ r ∈ rs, Indexed.Allowed r (code r)) :
    Indexed.Inputs rs (Record.result ms) (Record.nodes ms) := by
  have nd' : ((ms.map Record.Mark.receipt).map wire).Nodup := by rw [tr.receipts]; exact nd
  refine ⟨len,?_,?_⟩
  · intro r mem
    have orig := mem
    rw [← tr.receipts] at mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    rw [Record.result,Record.found nd' hz,(tr.generated z hz).1]
    exact allowed _ orig
  intro r mem
  rw [← tr.receipts] at mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  rw [Record.nodes,Record.found nd' hz]
  obtain ⟨bound,upper⟩ := bounded (tr.generated z hz).2
  omega

theorem metadata_at (tr : Trace e h height code watch t rs u ms v)
    (nd : (rs.map wire).Nodup) (len : rs.length ≤ 2^32)
    (allowed : ∀ r ∈ rs, Indexed.Allowed r (code r))
    {i : Nat} {z : Record.Mark} (hit : ms[i]? = some z) :
    Metadata.decode (Record.labels ms z.receipt) = some (i,code z.receipt,z.body) ∧
    (Record.labels ms z.receipt).length ≤ cap z.receipt ∧ Produced z := by
  have mem := List.mem_of_getElem? hit
  obtain ⟨label,gen⟩ := tr.generated z mem
  have nd' : ((ms.map Record.Mark.receipt).map wire).Nodup := by rw [tr.receipts]; exact nd
  have atIndex : rs[i]? = some z.receipt := by
    rw [← tr.receipts,List.getElem?_map,hit]
    rfl
  obtain ⟨_,_,_,eq,decoded⟩ := Indexed.indexed_entry (Indexed.distinct_packets nd)
    (metadata_inputs tr nd len allowed) atIndex
  rw [Record.labels,tr.receipts,eq]
  rw [eq] at decoded
  simp only [Record.result,Record.nodes,Record.found nd' mem,label] at decoded ⊢
  exact ⟨decoded,by rw [Metadata.length_encode]; exact (bounded gen).1,gen⟩

end
end XRPL.RootReplay
