import Theorems.Lem_QSampVerif_NativeSourceTapePlacedStage
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

/-- A placed terminal circuit reads only its declared live register.
The remaining quantum chart contributes the full unnormalized sum of
spectator fibers, preserving entanglement with earlier source calls. -/
theorem nativeSourcePlacedTerminal_event_fibers {n m : ℕ} (e : Fin n ↪ Fin m)
    (W : Layered n) (decide : Qubits n → Bool) (ψ : QState m) :
    let split := wireSubsetBasisEquiv e
    (∑ x : Qubits m, if decide (x ∘ e) then ‖runLayered (Steane.embedCircuit e W) ψ x‖^2 else 0) =
      ∑ s : {i : Fin m // i ∉ Set.range e} → Bool, ∑ x : Qubits n,
        if decide x then ‖runLayered W (fun y => ψ (split.symm (y,s))) x‖^2 else 0 := by
  intro split
  let event (x : Qubits m) := if decide (x ∘ e) then ‖runLayered (Steane.embedCircuit e W) ψ x‖^2 else 0
  change ∑ x, event x = _
  rw [← split.symm.sum_comp event,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun u _ => ?_))
  let x := split.symm (u,s)
  have hx : split x = (u,s) := split.apply_symm_apply _
  have hData : x ∘ e = u := congrArg Prod.fst hx
  have hFiber (v : Qubits n) : Steane.replaceBits e x v = split.symm (v,s) := by
    apply split.injective
    rw [split.apply_symm_apply]
    apply Prod.ext
    · exact funext (Steane.replaceBits_inside e x v)
    · funext j
      exact (Steane.replaceBits_outside e x v j.val j.property).trans (congrFun (congrArg Prod.snd hx) j)
  change (if decide (x ∘ e) then ‖runLayered (Steane.embedCircuit e W) ψ x‖^2 else 0) = _
  rw [Steane.runEmbedded_apply,hData,funext (fun v => congrArg ψ (hFiber v))]

/-- The measured terminal suffix is evaluated against the original
grouped effect on the reduced live prover state. This is its exact
acceptance for a complete retained source path with spectators. -/
theorem nativeSourcePlacedTerminal_event_eq_effect {n m : ℕ} (e : Fin n ↪ Fin m)
    (W : Layered n) (decide : Qubits n → Bool) (E : Matrix (Qubits n) (Qubits n) ℂ)
    (hEffect : ∀ φ : QState n,
      (∑ x : Qubits n, if decide x then ‖runLayered W φ x‖^2 else 0) = (quad E φ).re)
    (ψ : QState m) :
    (∑ x : Qubits m, if decide (x ∘ e) then ‖runLayered (Steane.embedCircuit e W) ψ x‖^2 else 0) =
      (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [nativeSourcePlacedTerminal_event_fibers]
  simp_rw [hEffect]
  rw [← Complex.re_sum,referenceMarginal_quad_trace]

end QSampVerif.HNTest.NativeLabel
