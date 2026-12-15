import NativeMoves

/-! An executable projected trace. Keys use separate namespace markers.
    This is not a set of signed packets. -/
namespace XRPL.NativeExample
open NativeMix NativeMoves
open SHAMap (Key)
open EscrowTrace (Scheme Roster)
open SharedLedger (Action)
open RootCodec (Row)

def scheme : Scheme := ⟨fun bs _ => bs[1]?.getD 0,EscrowTrace.scheme.sha256⟩
def escrowKey : Key := fun _ => 0x75
def checkKey : Key := fun _ => 0x43
def channelKey : Key := fun _ => 0x78

def roster : Roster :=
  ⟨[1,2],[escrowKey,checkKey,channelKey],by decide,by
    have a : escrowKey ≠ checkKey := fun h =>
      (show (0x75 : Fin 256) ≠ 0x43 by decide) (congrFun h 0)
    have b : escrowKey ≠ channelKey := fun h =>
      (show (0x75 : Fin 256) ≠ 0x78 by decide) (congrFun h 0)
    have c : checkKey ≠ channelKey := fun h =>
      (show (0x43 : Fin 256) ≠ 0x78 by decide) (congrFun h 0)
    simp [a,b,c]⟩

def sender (amount : Int) (n : Nat) : Row := ⟨1,0,12,n,amount,0,fun _ => 0⟩
def receiver (amount : Int) : Row := ⟨2,0,5,0,amount,0,fun _ => 0⟩
def offer : ChannelRules.Offer := ⟨1,2,9,100,RootVector.pub,30,none,none,none⟩
def line (n : Nat) : ChannelRules.Line := ⟨offer,some 9,100,n,none,true⟩
def start : World :=
  ⟨{accounts := fun i => if i = 1 then some (sender 350 1)
          else if i = 2 then some (receiver 100) else none
    checks := fun _ => none
    escrows := fun _ => none
    dirs := fun _ _ => none
    approved := fun _ _ => false},
   fun k => if TreeUpdate.sameKey k channelKey then some (line 30) else none⟩

theorem one_channel (k : Key) :
    (start.lines k).isSome = true ↔ k = channelKey := by
  simp [start,TreeUpdate.sameKey_iff]

def lock : Action :=
  .escrow (.issue (EscrowTrace.testCtx 10) EscrowTrace.terms 1 false (some 3) (some 4))
def issue : Action :=
  .check (.issue ⟨⟨100,20⟩,11,true⟩ {CheckTrace.draft with seq := 10} 270 false (some 5) (some 6))
def redeem : Action :=
  .check (.collect ⟨⟨100,20⟩,12,true⟩ {actor := 2,id := checkKey,amount := some 80})
def finish : Action := .escrow (EscrowTrace.claim 20)

def view : ChannelRules.View :=
  {r := ChannelAuthorization.fromRules ⟨[],[]⟩, now := 20,preFee := 188,reserve := 140,
   reserveCheck := 0,srcRead := true,srcApply := true,dstExists := true,
   noIncoming := false,tagRequired := false,pseudo := false,ownerInsert := true,
   destInsert := true,ownerRemove := true,destRemove := true,read := fun _ => none,
   cleanupError := 0,depositAuth := false,direct := false,credentialCode := 0}

def env (flags : Nat) : ChannelDispatch.Env :=
  {crypto := ⟨fun _ => 0,fun _ _ _ => false,fun _ _ _ => false⟩
   snapshot := ⟨[],[]⟩
   valid := .valid
   base := ⟨{flags := flags,fee := some 0},0,false,0,false,false,false⟩
   details := ⟨.success,.success,.success,.success,.success,.calculated 0,fun _ => 0,0,false⟩
   observed := view}

def withdraw : ChannelDispatch.Body :=
  .claim ⟨indexID channelKey,1,some 80,none,none,none,false,false,none⟩
def close : ChannelDispatch.Body :=
  .claim ⟨indexID channelKey,2,none,none,none,none,false,false,none⟩

def s1 := localOp scheme start lock
def s2 := localOp scheme s1 issue
def s3 := deduct s2 (sender 270 3) 2
def s4 := localOp scheme s3 redeem
def s5 := channel s4 channelKey 1 2 (sender 188 2) (receiver 180) (env 0) withdraw
def s6 := localOp scheme s5 finish
def s7 := channel s6 channelKey 1 2 (sender 188 1) (receiver 310) (env 0x20000) close

def observe (s : World) :=
  (drops s 1,drops s 2,escrowed roster s,reserved roster s,((s.core.accounts 1).map Row.owners).getD 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem effects :
    [start,s1,s2,s3,s4,s5,s6,s7].map observe =
    [(350,100,0,70,1),(270,100,80,70,2),(270,100,80,70,3),(268,100,80,70,3),
     (188,180,80,70,2),(188,230,80,20,2),(188,310,0,20,1),(208,310,0,0,0)] := by
  decide


set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem lock_ok : visible scheme roster start lock := by
  intro _
  exact ⟨rfl,List.Mem.head _,List.Mem.head _⟩

theorem issue_ok : visible scheme roster s1 issue := True.intro

theorem redeem_ok : visible scheme roster s3 redeem := by
  intro _ row eq
  have hit : s3.core.checks checkKey =
      some (CheckLedger.record {CheckTrace.draft with seq := 10} (some 5) (some 6)) := rfl
  change s3.core.checks checkKey = some row at eq
  rw [hit] at eq
  cases eq
  exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩

theorem finish_ok : visible scheme roster s5 finish := by
  intro _
  refine ⟨List.Mem.head _,?_⟩
  intro row eq
  change s5.core.escrows escrowKey = some row at eq
  have hit : s5.core.escrows escrowKey =
      some (EscrowLedger.record (EscrowTrace.testCtx 10) EscrowTrace.terms 1 (some 3) (some 4)) := rfl
  rw [hit] at eq
  cases eq
  exact ⟨List.Mem.tail _ (List.Mem.head _),rfl⟩

theorem pay_ok :
    ChannelCall scheme roster s4 channelKey 1 2 (sender 188 2) (receiver 180) (env 0) withdraw := by
  refine ⟨⟨rfl,rfl,⟨rfl,rfl⟩,by decide,by decide⟩,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
    ⟨rfl,line 30,rfl,rfl,rfl,rfl⟩,⟨by decide,by decide,?_⟩,?_⟩
  · intro l h
    change some (line 30) = some l at h
    cases h
    decide
  · intro o h
    contradiction

theorem close_ok :
    ChannelCall scheme roster s6 channelKey 1 2 (sender 188 1) (receiver 310) (env 0x20000) close := by
  refine ⟨⟨rfl,rfl,⟨rfl,rfl⟩,by decide,by decide⟩,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
    ⟨rfl,line 80,rfl,rfl,rfl,rfl⟩,⟨by decide,by decide,?_⟩,?_⟩
  · intro l h
    change some (line 80) = some l at h
    cases h
    decide
  · intro o h
    contradiction

theorem trace : Path scheme roster start [0,0,2,0,0,0,0] s7 := by
  have feeOK : Move scheme roster s2 2 s3 :=
    .fee (a := sender 270 3) rfl (by decide) (by decide) (by decide) (by decide)
  exact .cons (.localStep lock_ok) (.cons (.localStep issue_ok) (.cons feeOK
    (.cons (.localStep redeem_ok) (.cons (.channelStep pay_ok)
      (.cons (.localStep finish_ok) (.cons (.channelStep close_ok) (.nil s7)))))))

theorem conserved : total roster s7 = 518 ∧ total roster s7 + 2 = total roster start := by
  have checked := (accounting trace).2.2
  have initial : total roster start = 520 := by decide
  simp only [List.sum_cons,List.sum_nil] at checked
  omega

end XRPL.NativeExample
