import Theorems.Lem_QSampVerif_RSPTagRoundEffect
import Theorems.Lem_QSampVerif_NativeAcceptedDistinguisherEffect
import Theorems.Lem_QSampVerif_HNNativeTwirlCpa

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix

/-- Keeping the protected classical rows outside a suffix allows the
physical accepting bit to be joined with any previous measured guard.
Each spectator assignment keeps the full incoming quantum fiber. -/
theorem nativeSourceSuffixFiber_readout {n m : ℕ} (e : Fin n ↪ Fin m)
    (G : Layered n) (answer : Fin n) (ψ : QState m)
    (guard : ({i : Fin m // i ∉ Set.range e} → Bool) → Bool) :
    let split := wireSubsetBasisEquiv e
    (∑ y : Qubits m, if guard (split y).2 && y (e answer) then
      ‖runLayered (Steane.embedCircuit e G) ψ y‖^2 else 0) =
    ∑ r : {i : Fin m // i ∉ Set.range e} → Bool,
      if guard r then nativeWordReadout G answer
        (Matrix.vecMulVec (fun y => ψ (split.symm (y,r))) (star (fun y => ψ (split.symm (y,r))))) else 0 := by
  intro split
  rw [← split.symm.sum_comp (fun y => if guard (split y).2 && y (e answer) then
    ‖runLayered (Steane.embedCircuit e G) ψ y‖^2 else 0),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [nativeWordReadout_dyad]
  by_cases hr : guard r = true
  · rw [if_pos hr]
    apply Finset.sum_congr rfl
    intro y _
    let x := split.symm (y,r)
    have hSplit : split x = (y,r) := split.apply_symm_apply _
    have hLive : x ∘ e = y := congrArg Prod.fst hSplit
    have hAnswer : x (e answer) = y answer := congrFun hLive answer
    have hReplace (z : Qubits n) : Steane.replaceBits e x z = split.symm (z,r) := by
      apply split.injective
      rw [split.apply_symm_apply]
      apply Prod.ext
      · funext i
        exact Steane.replaceBits_inside _ _ _ _
      · funext j
        exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨i,hi⟩ => j.2 ⟨i,hi⟩)).trans
          (congrFun (congrArg Prod.snd hSplit) j)
    change (if guard (split x).2 && x (e answer) then ‖runLayered (Steane.embedCircuit e G) ψ x‖^2 else 0) = _
    rw [hSplit,hAnswer,hr,Steane.runEmbedded_apply,hLive]
    simp only [hReplace, Bool.true_and]
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro y _
    rw [split.apply_symm_apply]
    simp [hr]

/-- Inserting the same exact physical suffix into every original raw
history preserves its unnormalized accepted expectation. This includes
arbitrary entanglement with the entire prefix environment. -/
theorem nativeSourceSuffixFiber_original {n m : ℕ} (e : Fin n ↪ Fin m)
    (G : Layered n) (answer : Fin n) (ψ : QState m) (D : QDistinguisher)
    (V : ClassicalVerifier) (P : Prover) (x tape : Str) (start rounds : ℕ)
    (guard : ({i : Fin m // i ∉ Set.range e} → Bool) → Bool)
    (hist : ({i : Fin m // i ∉ Set.range e} → Bool) → Transcript)
    (φ : ({i : Fin m // i ∉ Set.range e} → Bool) → QState P.n)
    (hOriginal : ∀ r, guard r = true →
      nativeWordReadout G answer
        (Matrix.vecMulVec (fun y => ψ ((wireSubsetBasisEquiv e).symm (y,r)))
          (star (fun y => ψ ((wireSubsetBasisEquiv e).symm (y,r))))) =
      acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape start rounds (hist r) (Matrix.vecMulVec (φ r) (star (φ r))) z).re)) :
    let split := wireSubsetBasisEquiv e
    (∑ y : Qubits m, if guard (split y).2 && y (e answer) then
      ‖runLayered (Steane.embedCircuit e G) ψ y‖^2 else 0) =
    ∑ r : {i : Fin m // i ∉ Set.range e} → Bool, if guard r then
      acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape start rounds (hist r) (Matrix.vecMulVec (φ r) (star (φ r))) z).re) else 0 := by
  intro split
  rw [nativeSourceSuffixFiber_readout]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : guard r = true
  · rw [if_pos h,if_pos h,hOriginal r h]
  · rw [if_neg h,if_neg h]

end QSampVerif.HNTest.NativeMeasurement
