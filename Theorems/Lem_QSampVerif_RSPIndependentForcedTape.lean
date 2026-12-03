import Theorems.Lem_QSampVerif_RSPIndependentMarkedRunCompiler
import Theorems.Lem_QSampVerif_NativeFairTape

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate
open scoped Classical

/-- The original private tape is followed by one new independently
uniform eight-axis field per original attempt. -/
def independentForcedTapeEquiv (original attempts bits : ℕ) :
    Qubits (original + attempts * tagSampleBits bits) ≃
      Qubits original × (Fin attempts → Qubits (tagSampleBits bits)) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.refl _) (rspCoinTapeBlocks attempts (tagSampleBits bits))))

/-- The placed old tape does not include any fresh forced draw. -/
def independentForcedOriginalWires {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) : Fin original ↪ Fin m :=
  (coreWire original (attempts * tagSampleBits bits)).trans e

/-- Select only the new field for the current original attempt. -/
def independentForcedAttemptWires {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (i : Fin attempts) :
    Fin (tagSampleBits bits) ↪ Fin m :=
  let index : Fin (tagSampleBits bits) ↪ Fin (attempts * tagSampleBits bits) :=
    ⟨fun j => finProdFinEquiv (i,j),fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  index.trans ((packetWire original (attempts * tagSampleBits bits)).trans e)

theorem independentForcedTapeEquiv_original {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (x : Qubits m) :
    (independentForcedTapeEquiv original attempts bits (x ∘ e)).1 =
      x ∘ independentForcedOriginalWires e := rfl

theorem independentForcedTapeEquiv_current {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (i : Fin attempts) (x : Qubits m) :
    (independentForcedTapeEquiv original attempts bits (x ∘ e)).2 i =
      x ∘ independentForcedAttemptWires e i := rfl

theorem independentForcedAttemptWires_disjoint {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (i : Fin attempts)
    (j : Fin original) (a : Fin (tagSampleBits bits)) :
    independentForcedOriginalWires e j ≠ independentForcedAttemptWires e i a := by
  intro he
  have h := congrArg Fin.val (e.injective he)
  change j.val = original + (finProdFinEquiv (i,a)).val at h
  have hj := j.isLt
  omega

/-- Hadamards on the joint private tape give exactly independent fair
original and auxiliary fields. The body may depend on them and on all
other reports, provided it preserves the tape itself. -/
theorem independentForcedTape_event {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m)
    (body : Layered m) (event : Qubits m → Bool)
    (preserved : ∀ a x, runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x ≠ 0 → x ∘ e = a) :
    let ψ := runLayered body (runLayered (fairTapeCircuit e) (zeroState m))
    let tape := independentForcedTapeEquiv original attempts bits
    let branch (orig : Qubits original) (fresh : Fin attempts → Qubits (tagSampleBits bits)) :=
      runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) (tape.symm (orig,fresh))))
    (∑ x : Qubits m, if event x then ‖ψ x‖^2 else 0) =
      (2 ^ original : ℝ)⁻¹ * (2 ^ (attempts * tagSampleBits bits) : ℝ)⁻¹ *
        ∑ orig : Qubits original, ∑ fresh : Fin attempts → Qubits (tagSampleBits bits),
          ∑ x : Qubits m, if event x then ‖branch orig fresh x‖^2 else 0 := by
  intro ψ tape branch
  have h := fairTapeCircuit_event e body (fun x => x ∘ e) event preserved
  dsimp only at h
  rw [h]
  let value (t : Qubits original × (Fin attempts → Qubits (tagSampleBits bits))) :=
    ∑ x : Qubits m, if event x then ‖branch t.1 t.2 x‖^2 else 0
  have hSum : (∑ a, value (tape a)) = ∑ orig, ∑ fresh, value (orig,fresh) := by
    rw [tape.sum_comp value,Fintype.sum_prod_type]
  have hValue (a : Qubits (original + attempts * tagSampleBits bits)) : value (tape a) =
      ∑ x : Qubits m, if event x then
        ‖runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x‖^2 else 0 := by
    simp only [value,branch,Prod.eta,Equiv.symm_apply_apply]
  simp_rw [← hValue]
  rw [hSum,pow_add,mul_inv_rev]
  change ((2 : ℝ) ^ (attempts * tagSampleBits bits))⁻¹ * ((2 : ℝ)^original)⁻¹ *
      (∑ orig, ∑ fresh, value (orig,fresh)) =
    ((2 : ℝ)^original)⁻¹ * ((2 : ℝ) ^ (attempts * tagSampleBits bits))⁻¹ *
      (∑ orig, ∑ fresh, value (orig,fresh))
  ring

end QSampVerif.HNTest
