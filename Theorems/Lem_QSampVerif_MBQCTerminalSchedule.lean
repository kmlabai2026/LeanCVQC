import Theorems.Lem_QSampVerif_MBQCHonestCopySchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer BoundedStackExecution

namespace MBQCQuantumGrid

/-- The terminal column never uses its outgoing-edge workspace. Four of
these wires receive the padded downgrade message, and two start at zero. -/
def downgradePorts {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (row : Fin rows) (out : Fin cols) :
    MBQCDowngradePorts n where
  message := {
    toFun := fun j => L.work ((row,out),Fin.castLE (by decide : 4 ≤ 7) j)
    inj' := fun _ _ he => Fin.ext (congrArg (fun p => p.2.val) (L.work.injective he)) }
  angle := {
    command := {
      toFun := fun j => L.work ((row,out),(![4,1,3] : Fin 3 → Fin 7) j)
      inj' := by
        intro a b h
        have he := congrArg Prod.snd (L.work.injective h)
        fin_cases a <;> fin_cases b <;> simp_all }
    target := L.data (row,out)
    scratch := L.work ((row,out),6)
    commandTarget := fun j => (L.separate _ _).symm
    commandScratch := by
      intro j he
      have h := congrArg Prod.snd (L.work.injective he)
      fin_cases j <;> simp_all
    targetScratch := L.separate _ _ }
  fits := by
    intro j
    fin_cases j <;> rfl

/-- All unmeasured outputs are downgraded in row order, including outputs
from a private trap copy. An empty graph has no terminal rounds. -/
def downgradeSchedule {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) : List (RoundStep n) :=
  if h : 0 < cols then
    List.ofFn fun row : Fin rows => (L.downgradePorts row ⟨cols-1,by omega⟩).step
  else []

theorem downgradeSchedule_valid {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (step : RoundStep n)
    (hs : step ∈ L.downgradeSchedule) : step.inW.Nodup ∧ step.outW.Nodup ∧ ∀ l ∈ step.circ, LayerOk l := by
  by_cases h : 0 < cols
  · rw [downgradeSchedule,dif_pos h,List.mem_ofFn] at hs
    obtain ⟨j,rfl⟩ := hs
    exact MBQCDowngradePorts.step_valid _
  · simp [downgradeSchedule,h] at hs

theorem downgradeSchedule_count {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) :
    L.downgradeSchedule.length = if 0 < cols then rows else 0 := by
  by_cases h : 0 < cols <;> simp [downgradeSchedule,h]

end MBQCQuantumGrid

end QSampVerif
