import Theorems.Lem_QSampVerif_ProtocolTargetClearGateHistory
import Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalFineWords

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3650000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (Last lam C)
private abbrev GateEnd (lam : ℕ) (C : TargetCircuit) := physicalReadPathEnd 0 (Last lam C)

private theorem targetClearGateEnd_eq (lam : ℕ) (C : TargetCircuit) : GateEnd lam C = Last lam C := by
  change physicalReadPathEnd 0 (Last lam C) = _
  rw [physicalReadPathEnd_eq_add,Nat.zero_add]

/-- The fine clear data of all strict gate records and any full
terminal measurement word. Terminal answers can be recovered on
compatible original paths, but they are not needed for this sum. -/
abbrev TargetClearFineHistory (v lam : ℕ) (C : TargetCircuit) (π : Equiv.Perm (Positions v)) :=
  TargetClearGateHistory v lam C π 0 (Last lam C) × TargetTerminalFineWords v lam C

/-- At the final gate boundary the future bank is empty. Carry the
whole live/retired amplitude on the actual original terminal chart. -/
noncomputable def targetClearFineHistoryTerminalInput {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (ψ : TargetGateLivePast v lam C R (GateEnd lam C) → ℂ)
    (x : targetChronologicalBasis v lam C R hOut split tracks (Start lam C)) : ℂ :=
  let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl)
  let z := chart x
  ψ (Equiv.cast (congrArg (TargetGateLivePast v lam C R) (targetClearGateEnd_eq lam C).symm) (z.1,z.2.2))

private theorem targetClearFineHistoryTerminalInput_closed {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool) :
    ∀ ψ : TargetGateLivePast v lam C R (GateEnd lam C) → ℂ,
      targetClearFineHistoryTerminalInput R hOut split tracks ψ =
        targetClearLoadedGate orders (Last lam C)
          (ψ ∘ Equiv.cast (congrArg (TargetGateLivePast v lam C R) (targetClearGateEnd_eq lam C).symm)) ∘
          Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl) := by
  intro ψ
  funext x
  let chart := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl)
  let t := chart x
  have h (n : ℕ) (hn : n = 0) (z : targetGateFutureBasis v lam C (Last lam C) n) :
      targetClearGateFuture v lam C orders (Last lam C) n z = 1 := by
    cases hn
    rfl
  change _ = targetClearGateFuture v lam C orders (Last lam C) (Last lam C-Last lam C) t.2.1 * _
  rw [h _ (Nat.sub_self _),one_mul]
  rfl

/-- The final absolute gate clock transports the original arbitrary
carried state to the actual terminal input. -/
theorem targetClearFineHistoryTerminalInput_at {v lam : ℕ} {C : TargetCircuit}
    (R : Type) (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (orders : ℕ → Fin 3 → Bool)
    (flow : ∀ j, targetChronologicalBasis v lam C R hOut split tracks j → ℂ)
    (ψ : TargetGateLivePast v lam C R (GateEnd lam C) → ℂ)
    (h : flow (targetReadGateStart lam C (GateEnd lam C)) =
      targetClearLoadedGate orders (GateEnd lam C) ψ ∘ Equiv.cast
        (targetChronologicalBasis_boundary v lam C R hOut split tracks (GateEnd lam C) (targetClearGateEnd_eq lam C).le)) :
    flow (Start lam C) = targetClearFineHistoryTerminalInput R hOut split tracks ψ := by
  rw [targetClearFineHistoryTerminalInput_closed R hOut split tracks orders]
  have move (last : ℕ) (e : last = Last lam C) (φ : TargetGateLivePast v lam C R last → ℂ)
      (he : flow (targetReadGateStart lam C last) = targetClearLoadedGate orders last φ ∘
        Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks last e.le)) :
      flow (Start lam C) = targetClearLoadedGate orders (Last lam C)
        (φ ∘ Equiv.cast (congrArg (TargetGateLivePast v lam C R) e.symm)) ∘
          Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks (Last lam C) le_rfl) := by
    cases e
    exact he
  exact move _ (targetClearGateEnd_eq lam C) ψ h

/-- The reduced fine history weight. The original Fourier shifts are
applied at the actual gate and terminal clocks. -/
noncomputable def targetClearFineHistoryMass {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) (r : TargetClearFineHistory v lam C π) : ℝ :=
  let gates := targetClearGateHistoryRow π split tracks mask 0 (Last lam C) (by rw [Nat.zero_add]) r.1 ψ
  let terminal := targetClearFineHistoryTerminalInput R hOut split tracks gates
  nativePlainMass (targetChronologicalTerminalFineRow R hOut π split tracks
    (fun j => mask (Start lam C+j.val)) r.2 terminal)

/-- All reduced original gate histories and terminal fine rows share
one clear mass budget, even when the incoming reference is arbitrary. -/
theorem targetClearFineHistoryMass_sum_le {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (mask : ∀ j, NativeMeasuredWord (targetReadPadWidth v lam C j))
    (ψ : TargetGateLivePast v lam C R 0 → ℂ) :
    (∑ r : TargetClearFineHistory v lam C π, targetClearFineHistoryMass R hOut π split tracks mask ψ r) ≤
      nativePlainMass ψ := by
  let F (φ : TargetGateLivePast v lam C R (GateEnd lam C) → ℂ) :=
    ∑ w : TargetTerminalFineWords v lam C, nativePlainMass (targetChronologicalTerminalFineRow R hOut π split tracks
      (fun j => mask (Start lam C+j.val)) w (targetClearFineHistoryTerminalInput R hOut split tracks φ))
  have hF (φ : TargetGateLivePast v lam C R (GateEnd lam C) → ℂ) : F φ ≤ nativePlainMass φ := by
    unfold F
    rw [targetChronologicalTerminalFineRow_sum, targetClearFineHistoryTerminalInput_closed R hOut split tracks (fun _ _ => false),
      nativePlainMass_comp_equiv,targetClearLoadedGate_mass,nativePlainMass_comp_equiv]
  change (∑ r : TargetClearGateHistory v lam C π 0 (Last lam C) × TargetTerminalFineWords v lam C,
    targetClearFineHistoryMass R hOut π split tracks mask ψ r) ≤ _
  rw [Fintype.sum_prod_type]
  exact targetClearGateHistory_effect_le π split tracks mask 0 (Last lam C) (by rw [Nat.zero_add]) ψ F hF

end QSampVerif
