import Theorems.Lem_QSampVerif_HNAxisSignRemoval

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem fWord_normal {k : ℕ} (a : Qubits k) :
    fWord a = central k (hammingWeight a) * gWord a * zWord a := by
  apply ExtendedPauli.ext
  · simp [fWord, ExtendedPauli.mul_phase, central, gWord, zWord, ExtendedPauliLetter.phaseTwist,
      ExtendedPauliLetter.identity]
  · funext i
    simp [fWord, central, gWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

theorem yWord_normal {k : ℕ} (a : Qubits k) :
    yWord a = central k (hammingWeight a) * (xWord a * zWord a) := by
  apply ExtendedPauli.ext
  · simp [yWord, ExtendedPauli.mul_phase, central, xWord, zWord, ExtendedPauliLetter.phaseTwist,
      ExtendedPauliLetter.identity]
  · funext i
    simp [yWord, central, xWord, zWord, ExtendedPauliLetter.product, ExtendedPauliLetter.identity]

private noncomputable abbrev canonicalRepresentation (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ := minusSectorRepresentation

private theorem canonicalAdjoint (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    ((canonicalRepresentation k A) g)ᴴ = (canonicalRepresentation k A) g⁻¹ := minusSectorAction_adjoint g

private theorem canonicalCentral (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (canonicalRepresentation k A) (central k 2) = -1 := minusSectorAction_centralTwo

/-- The sign correction is supported on the F and G coordinates. -/
def pureSignMask (w : Axis) (a : Qubits 9) : Qubits 9 :=
  if w = F ∨ w = G then a else fun _ => false

def mixedSignMask (axes : Fin 9 → Axis) (a : Qubits 9) : Qubits 9 :=
  fun i => a i && decide (axes i = F ∨ axes i = G)

noncomputable def canonicalAxisParity {A : Type*} [Fintype A] [DecidableEq A] (w : Axis) (a : Qubits 9) :
    Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  minusSectorAction (pauliAxisWord w a) * signedAxisWord (pureSignMask w a)

noncomputable def canonicalMixedParity {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (a : Qubits 9) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  minusSectorAction (mixedAxisWord axes a) * signedAxisWord (mixedSignMask axes a)

private theorem undo_sign {M : Type*} [Monoid M] (R C D : M) (h : R = C * D) (hD : D * D = 1) :
    R * D = C := by rw [h, mul_assoc, hD, mul_one]

private theorem correctedG_word {k : ℕ} (A : Type*) [Fintype A] [DecidableEq A] (a : Qubits k) :
    minusSectorAction (A := A) (gWord a) * signedAxisWord (A := A) a =
      canonicalGWord (canonicalRepresentation k A) (canonicalAdjoint k A) (canonicalCentral k A) a := by
  let ρ := canonicalRepresentation k A
  let C := canonicalGWord ρ (canonicalAdjoint k A) (canonicalCentral k A) a
  let D := signedAxisWord (A := A) a
  have h : ρ (gWord a) = C * D := gWord_factorization ρ (canonicalAdjoint k A) (canonicalCentral k A) a
  have hD : D * D = 1 := signedAxisWord_square (A := A) a
  exact undo_sign _ _ _ h hD

private theorem correctedF_word {k : ℕ} (A : Type*) [Fintype A] [DecidableEq A] (a : Qubits k) :
    minusSectorAction (A := A) (fWord a) * signedAxisWord (A := A) a =
      canonicalFWord (canonicalRepresentation k A) (canonicalAdjoint k A) (canonicalCentral k A) a := by
  let ρ := canonicalRepresentation k A
  let C := canonicalFWord ρ (canonicalAdjoint k A) (canonicalCentral k A) a
  let D := signedAxisWord (A := A) a
  have h : ρ (fWord a) = C * D := by
    rw [fWord_normal]
    exact fWord_factorization ρ (canonicalAdjoint k A) (canonicalCentral k A) a
  have hD : D * D = 1 := signedAxisWord_square (A := A) a
  exact undo_sign _ _ _ h hD

theorem canonicalAxisParity_G {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits 9) :
    canonicalAxisParity (A := A) G a =
      canonicalGWord (canonicalRepresentation 9 A) (canonicalAdjoint 9 A) (canonicalCentral 9 A) a := by
  have hMask : pureSignMask G a = a := if_pos (Or.inr rfl)
  have hWord : pauliAxisWord G a = gWord a := rfl
  unfold canonicalAxisParity
  rw [hMask, hWord]
  exact correctedG_word A a

theorem canonicalAxisParity_F {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits 9) :
    canonicalAxisParity (A := A) F a =
      canonicalFWord (canonicalRepresentation 9 A) (canonicalAdjoint 9 A) (canonicalCentral 9 A) a := by
  have hMask : pureSignMask F a = a := if_pos (Or.inl rfl)
  have hWord : pauliAxisWord F a = fWord a := rfl
  unfold canonicalAxisParity
  rw [hMask, hWord]
  exact correctedF_word A a

theorem canonicalAxisParity_pauli {A : Type*} [Fintype A] [DecidableEq A] (w : Axis) (a : Qubits 9)
    (h : w ≠ F ∧ w ≠ G) :
    canonicalAxisParity (A := A) w a = minusSectorAction (pauliAxisWord w a) := by
  have hMask : pureSignMask w a = fun _ => false := if_neg (not_or.mpr h)
  have hNoSigns : signedAxisWord (A := A) (fun _ : Fin 9 => false) = 1 :=
    axisSignWord_one (canonicalRepresentation 9 A) (canonicalAdjoint 9 A) (canonicalCentral 9 A)
  unfold canonicalAxisParity
  rw [hMask, hNoSigns, Matrix.mul_one]

theorem mixedAxisWord_eq_product (axes : Fin 9 → Axis) (a : Qubits 9) :
    let W (w : Axis) := pauliAxisWord w (axisRestriction axes a w)
    mixedAxisWord axes a = W X * (W Y * (W Z * (W F * W G))) := by
  simp only [mixedAxisWord, testedParityGroupProduct, mixedBasisTestedParities, List.map_cons, List.prod_cons,
    List.map_nil, List.prod_nil, mul_one]
  rfl

private theorem mixedSignMask_eq_xor (axes : Fin 9 → Axis) (a : Qubits 9) :
    mixedSignMask axes a = fun i => xor (axisRestriction axes a F i) (axisRestriction axes a G i) := by
  funext i
  have hFG : (F : Axis) ≠ G := by decide
  by_cases hf : axes i = F
  · simp [mixedSignMask, axisRestriction, hf, hFG]
  · by_cases hg : axes i = G
    · simp [mixedSignMask, axisRestriction, hg, hFG.symm]
    · simp [mixedSignMask, axisRestriction, hf, hg]

/-- The mixed correction is the product of the physical canonical parities
on the five disjoint coordinate masks. -/
theorem canonicalMixedParity_eq_product {A : Type*} [Fintype A] [DecidableEq A]
    (axes : Fin 9 → Axis) (a : Qubits 9) :
    let C (w : Axis) := canonicalAxisParity (A := A) w (axisRestriction axes a w)
    canonicalMixedParity (A := A) axes a = C X * (C Y * (C Z * (C F * C G))) := by
  let R (w : Axis) := minusSectorAction (A := A) (pauliAxisWord w (axisRestriction axes a w))
  let C (w : Axis) := canonicalAxisParity (A := A) w (axisRestriction axes a w)
  let SF := signedAxisWord (A := A) (axisRestriction axes a F)
  let SG := signedAxisWord (A := A) (axisRestriction axes a G)
  have hx : C X = R X := canonicalAxisParity_pauli _ _ (by decide)
  have hy : C Y = R Y := canonicalAxisParity_pauli _ _ (by decide)
  have hz : C Z = R Z := canonicalAxisParity_pauli _ _ (by decide)
  have hf : C F = R F * SF := by rfl
  have hg : C G = R G * SG := by rfl
  have hRep : minusSectorAction (A := A) (mixedAxisWord axes a) = R X * (R Y * (R Z * (R F * R G))) := by
    rw [mixedAxisWord_eq_product]
    simp only [minusSectorAction_mul, R]
  have hComm : SF * R G = R G * SF :=
    (signedAxisWord_commutes (axisRestriction axes a F) (pauliAxisWord G (axisRestriction axes a G))).eq
  change canonicalMixedParity (A := A) axes a = C X * (C Y * (C Z * (C F * C G)))
  unfold canonicalMixedParity
  rw [hx, hy, hz, hf, hg, hRep, mixedSignMask_eq_xor, ← signedAxisWord_xor]
  change (R X * (R Y * (R Z * (R F * R G)))) * (SF * SG) =
    R X * (R Y * (R Z * ((R F * SF) * (R G * SG))))
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R G) SF, ← hComm, Matrix.mul_assoc]

/-- Pure and mixed original readouts intertwine the same signed dilation
with the canonical axes after removing the empirically small signs. -/
theorem sourceCanonicalParities_rigidity_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (j : Fin 9) :
    let V := sourceSignedDilation B j
    let ρ := sourceQuestionDensity S κ L first prep q
    let loss := 1022 * globalSignLoss bits ε η
    (∀ (w : Axis) (a : Qubits 9), refMass ρ (V *ₘ pauliBasisMatrix B w a - canonicalAxisParity w a *ₘ V) ≤
      2 * (pureRigidityLoss bits ε η + loss)) ∧
    (∀ (axes : Fin 9 → Axis) (a : Qubits 9), refMass ρ
      (V *ₘ mixedParityMatrix B axes a - canonicalMixedParity axes a *ₘ V) ≤ 2 * (mixedRigidityLoss bits ε η + loss)) := by
  have hSign := sourceSignWord_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j
  have hPure := sourcePureParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    (hHide.mono (by unfold mixedRigidityGateBudget; omega)) hComb wire hOut q hFit j
  have hMixed := sourceMixedParity_rigidity_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
    hHide hComb wire hOut q hFit j
  constructor
  · intro w a
    exact sourceSignedParity_remove_le S κ L first B prep q j _ _ (pureSignMask w a) _ _ (hPure w a) (hSign _)
  · intro axes a
    exact sourceSignedParity_remove_le S κ L first B prep q j _ _ (mixedSignMask axes a) _ _ (hMixed axes a) (hSign _)

end QSampVerif.HNTest
