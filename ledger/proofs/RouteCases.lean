import RouteSample

/-! Tight normalization length and candidate failure precedence. -/
namespace XRPL.RouteCases
open RouteBuild
open FlowInterface (Query Element)

def request : Query :=
  ⟨0,7,8,.issue 10 84,none,some (.issue 12 23),[],true,false,.payment,7,false,none⟩

def allow : Make := fun _ _ _ _ _ => 0
def seq : List Step := [.direct 7 23 12,.book (.issue 12 23) (.issue 10 84),.direct 84 8 10]

theorem tight : norm request [] =
    [start request,account 23,offer request.deliver,account 84,account 8] := by decide

theorem built : one request allow [] = ⟨0,seq⟩ := by decide

def duplicate := {request with paths := [[account 23],[account 23,offer request.deliver]]}

theorem once : run duplicate allow = ⟨0,[seq],false⟩ := by decide

def soft : Make := fun _ d _ _ _ => if d then -94 else 0
def hard : Make := fun _ d _ _ _ => if d then 0 else -290

theorem optional : run duplicate soft = ⟨0,[seq],false⟩ := by decide
theorem abort : run duplicate hard = reject (-290) := by decide
theorem last : run duplicate (fun _ d _ _ _ => if d then -94 else 128) = reject 128 := by decide
theorem unavailable : run {request with defaultPath := false} allow = reject noPaths := rfl

end XRPL.RouteCases
