import Theorems.Lem_QSampVerif_HNPauliGenerators
import Theorems.Lem_QSampVerif_HNEvenProductSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem overlapCentralPhase {k : ℕ} (a b : Qubits k) :
    (∑ i, ((2 * (a i && b i).toNat : ℕ) : ZMod 4)) =
      ((2 * (dotBits a b).toNat : ℕ) : ZMod 4) := by
  rw [← Nat.cast_sum, ← Finset.mul_sum]
  apply ZMod.val_injective
  simp only [ZMod.val_natCast]
  have h : (dotBits a b).toNat = (∑ i, (a i && b i).toNat) % 2 :=
    sumBool_toNat_modTwo Finset.univ (fun i => a i && b i)
  rw [h]
  omega

theorem pauliPhasePower_add_even {n k : ℕ} (B : RoundStep n) (j : Fin k) (p : ZMod 4) (b : Bool) :
    pauliPhasePower B j (p + if b then 2 else 0) = answerSign b • pauliPhasePower B j p := by
  cases b
  · simp [answerSign]
  · obtain ⟨hs, hr⟩ := phaseBits_add_two p
    have hSign (t : Bool) : answerSign (!t) = -answerSign t := by
      cases t <;> simp [answerSign]
    simp only [if_true, pauliPhasePower, hs, hr, hSign, neg_smul, show answerSign true = -1 from rfl, one_smul]

theorem compiledPauliMatrix_gWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (a : Qubits k) :
    compiledPauliMatrix B j (ExtendedPauli.gWord a) = pauliBasisMatrix B G a := by
  simp [compiledPauliMatrix, pauliNormalMatrix, ExtendedPauli.gWord, pauliPhasePower_zero, pauliBasisMatrix_zero]

/-- The G-generator multiplication error is exactly one Z/G interchange
preceded by an isometric physical prefix. -/
theorem compiledPauliMatrix_mul_gWord_defect {n k : ℕ} (B : RoundStep n) (j : Fin k)
    (g : ExtendedPauli k) (a : Qubits k) :
    let u := fun i => (g.word i).x
    let v := fun i => (g.word i).g
    let z := fun i => (g.word i).z
    let px := pauliPhasePower B j g.phase * pauliBasisMatrix B X u * pauliBasisMatrix B G v
    let Zg := pauliBasisMatrix B Z z
    let Ga := pauliBasisMatrix B G a
    compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.gWord a) -
        compiledPauliMatrix B j (g * ExtendedPauli.gWord a) =
      px * (Zg * Ga - answerSign (dotBits z a) • (Ga * Zg)) := by
  let u := fun i => (g.word i).x
  let v := fun i => (g.word i).g
  let z := fun i => (g.word i).z
  let P := pauliPhasePower B j g.phase
  let Xg := pauliBasisMatrix B X u
  let Gg := pauliBasisMatrix B G v
  let Zg := pauliBasisMatrix B Z z
  let Ga := pauliBasisMatrix B G a
  let p := dotBits z a
  have hPhase : (g * ExtendedPauli.gWord a).phase = g.phase + (if p then 2 else 0) := by
    rw [ExtendedPauli.mul_phase]
    have hTwist (i : Fin k) :
        ExtendedPauliLetter.phaseTwist (g.word i) ((ExtendedPauli.gWord a).word i) =
          ((2 * (z i && a i).toNat : ℕ) : ZMod 4) := by
      simp [ExtendedPauli.gWord, ExtendedPauliLetter.phaseTwist, z]
    simp_rw [hTwist]
    rw [overlapCentralPhase]
    rw [show (ExtendedPauli.gWord a).phase = 0 from rfl, add_zero]
    change g.phase + ((2 * p.toNat : ℕ) : ZMod 4) = _
    cases p <;> rfl
  have hX : (fun i => ((g * ExtendedPauli.gWord a).word i).x) = u := by
    funext i
    simp [u, ExtendedPauli.gWord, ExtendedPauliLetter.product]
  have hG : (fun i => ((g * ExtendedPauli.gWord a).word i).g) = fun i => xor (v i) (a i) := by
    funext i
    rfl
  have hZ : (fun i => ((g * ExtendedPauli.gWord a).word i).z) = z := by
    funext i
    simp [z, ExtendedPauli.gWord, ExtendedPauliLetter.product]
  have hNormal : compiledPauliMatrix B j (g * ExtendedPauli.gWord a) =
      (P * Xg * Gg) * (answerSign p • (Ga * Zg)) := by
    simp only [compiledPauliMatrix, pauliNormalMatrix, hPhase, hX, hG, hZ, pauliPhasePower_add_even,
      ← pauliBasisMatrix_xor, P, Xg, Gg, Ga, Zg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [compiledPauliMatrix_gWord, hNormal]
  change (P * (Xg * Gg * Zg)) * Ga - (P * Xg * Gg) * (answerSign p • (Ga * Zg)) =
    (P * Xg * Gg) * (Zg * Ga - answerSign p • (Ga * Zg))
  simp only [Matrix.mul_sub, Matrix.mul_assoc]

/-- HN's tested full Z/G relation closes the G-generator case of the
right-multiplication estimate for the actual randomized representation. -/
theorem compiledPauliMatrix_mul_gWord_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) (g : ExtendedPauli 9) (a : Qubits 9) :
    sourceQuestionError S κ L first prep q
      (compiledPauliMatrix B j g * compiledPauliMatrix B j (ExtendedPauli.gWord a) -
        compiledPauliMatrix B j (g * ExtendedPauli.gWord a)) ≤ 42432 * sourceLocalLoss bits ε η + 5920 * η := by
  let u := fun i => (g.word i).x
  let v := fun i => (g.word i).g
  let z := fun i => (g.word i).z
  let W := pauliBasisMatrix B Z z * pauliBasisMatrix B G a -
    answerSign (dotBits z a) • (pauliBasisMatrix B G a * pauliBasisMatrix B Z z)
  have hW := largeParity_relation_error S κ L bits first B prep decode ε η hη hChsh hScore hHide
    wire hOut q hFit true 0 2 (by decide) z a
  change sourceQuestionError S κ L first prep q W ≤ _ at hW
  rw [compiledPauliMatrix_mul_gWord_defect]
  have hIsoX := pauliBasisMatrix_isometry B X u
  have hIsoG := pauliBasisMatrix_isometry B G v
  have hIsoP := pauliPhasePower_isometry B j g.phase
  have hSame : sourceQuestionError S κ L first prep q
      (pauliPhasePower B j g.phase * pauliBasisMatrix B X u * pauliBasisMatrix B G v * W) =
      sourceQuestionError S κ L first prep q W := by
    simp only [sourceQuestionError, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      bornWeight_isometry _ hIsoP, bornWeight_isometry _ hIsoX, bornWeight_isometry _ hIsoG]
  exact (le_of_eq hSame).trans hW

end QSampVerif.HNTest
