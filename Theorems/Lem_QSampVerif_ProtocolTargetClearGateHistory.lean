import Theorems.Lem_QSampVerif_ProtocolTargetClearGateInstrument
import Theorems.Lem_QSampVerif_NativeTerminalReadChart

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3300000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

/-- The strict native refinement fibre at one original compiled gate.
The out-of-window value is unused by the finite gate history. -/
noncomputable def targetClearGateReadAt (v lam : ℕ) (C : TargetCircuit) (π : Equiv.Perm (Positions v))
    (i : ℕ) : Type :=
  if h : i < Last lam C then TargetStrictGateRead v π (compiledTargetWord lam C)[i] else Unit

theorem targetClearGateReadAt_eq (v lam : ℕ) (C : TargetCircuit) (π : Equiv.Perm (Positions v))
    (i : Fin (Last lam C)) :
    targetClearGateReadAt v lam C π i.val = TargetStrictGateRead v π (compiledTargetWord lam C)[i] := by
  unfold targetClearGateReadAt
  rw [dif_pos i.isLt]
  rfl

noncomputable instance targetClearGateReadAtFintype (v lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (i : ℕ) : Fintype (targetClearGateReadAt v lam C π i) := by
  unfold targetClearGateReadAt
  split
  · infer_instance
  · infer_instance

abbrev TargetClearGateHistory (v lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) :=
  TerminalReadWords (targetClearGateReadAt v lam C π) k h

noncomputable instance targetClearGateHistoryFintype (v lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (k h : ℕ) : Fintype (TargetClearGateHistory v lam C π k h) := by
  induction h generalizing k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    let : Fintype (TargetClearGateHistory v lam C π (k+1) h) := ih (k+1)
    exact inferInstanceAs (Fintype (targetClearGateReadAt v lam C π k × TargetClearGateHistory v lam C π (k+1) h))

/-- Carry the exact arbitrary live state through a particular sequence
of compatible fine native gate records. -/
noncomputable def targetClearGateHistoryRow {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j)) :
    (k h : ℕ) → k+h ≤ Last lam C → TargetClearGateHistory v lam C π k h →
      (TargetGateLivePast v lam C R k → ℂ) → TargetGateLivePast v lam C R (physicalReadPathEnd k h) → ℂ
  | _,0,_,_,ψ => ψ
  | k,h+1,hK,y,ψ =>
    let i : Fin (Last lam C) := ⟨k,by omega⟩
    let g := (compiledTargetWord lam C)[i]
    let r := (Equiv.cast (targetClearGateReadAt_eq v lam C π i)) y.1
    targetClearGateHistoryRow π split tracks q (k+1) h (by omega) y.2
      (targetClearGateBranch π split tracks i g rfl q r ψ)

/-- The original strict gate-history sum has the same scalar budget
when any terminal effect is dominated by its incoming clear mass. -/
theorem targetClearGateHistory_effect_le {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (q : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (k h : ℕ) (hK : k+h ≤ Last lam C)
    (ψ : TargetGateLivePast v lam C R k → ℂ)
    (effect : (TargetGateLivePast v lam C R (physicalReadPathEnd k h) → ℂ) → ℝ)
    (hEffect : ∀ x, effect x ≤ nativePlainMass x) :
    (∑ y : TargetClearGateHistory v lam C π k h,
      effect (targetClearGateHistoryRow π split tracks q k h hK y ψ)) ≤ nativePlainMass ψ := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, effect ψ) ≤ nativePlainMass ψ
    simpa using hEffect ψ
  | succ h ih =>
    let i : Fin (Last lam C) := ⟨k,by omega⟩
    let g := (compiledTargetWord lam C)[i]
    let e := Equiv.cast (targetClearGateReadAt_eq v lam C π i)
    let branch (r : TargetStrictGateRead v π g) := targetClearGateBranch π split tracks i g rfl q r ψ
    let next (r : targetClearGateReadAt v lam C π k) := branch (e r)
    let value (r : TargetStrictGateRead v π g) := nativePlainMass (branch r)
    change (∑ y : targetClearGateReadAt v lam C π k × TargetClearGateHistory v lam C π (k+1) h,
      effect (targetClearGateHistoryRow π split tracks q (k+1) h (by omega) y.2 (next y.1))) ≤ _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ r : targetClearGateReadAt v lam C π k, nativePlainMass (next r) :=
        Finset.sum_le_sum (fun r _ => ih (k+1) (by omega) (next r) effect hEffect)
      _ = ∑ r : TargetStrictGateRead v π g, value r := e.sum_comp value
      _ ≤ _ := targetClearGateBranch_mass_le π split tracks i g rfl q ψ

end QSampVerif
