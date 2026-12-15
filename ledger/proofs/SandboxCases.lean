import SandboxXrp

namespace XRPL.SandboxCases
open Sandbox SandboxTrace

def transfers := [[receive 7 0 0 5000,send 7 0 0 20],[],[send 7 0 0 30,receive 7 0 0 500]]

theorem reuse : let (ls,n) := stack transfers 100
    n = 5550 ∧ iou ls 7 0 0 n = 50 := by decide

theorem overspent : let (ls,n) := stack transfers 40
    n = 5490 ∧ iou ls 7 0 0 n = 0 := by decide

def issue : Token := ⟨2,84⟩
def old := layer [.mpt 84 7 issue 20 1 100]
def recent := layer [.self issue 10 80,.mpt 7 84 issue 5 21 80]

theorem distinct :
    mpt [recent,old] 84 issue 85 = 80 ∧
    self [recent,old] issue 85 = 90 ∧
    mpt [recent,old] 7 issue 16 = 0 := by decide

def parent := layer [.iou 0 7 0 1 (-40)]
def child := layer [.iou 0 7 0 1 (-10)]

theorem inconsistent :
    iou [child,parent] 7 0 0 41 = 10 ∧ iou [combine parent child] 7 0 0 41 = 40 ∧
    ¬SandboxBalance.Consistent (fun s => adjust s 7 0 0) [child,parent] 41 40 := by
  refine ⟨by decide,by decide,?_⟩
  change ¬((10 : Int) - 0 ≤ 41 ∧ (40 : Int) - 0 ≤ 10 ∧ (40 : Int) = 40)
  decide

theorem ties :
    let s := layer [.owner 7 ⟨5,4,0⟩ ⟨3,3,1⟩,.owner 7 ⟨5,2,0⟩ ⟨3,0,0⟩]
    owner [s] 7 ⟨1,0,2⟩ = ⟨5,2,0⟩ := by decide

end XRPL.SandboxCases
