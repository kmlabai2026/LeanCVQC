import Theorems.Lem_QSampVerif_HNGlobalSigns

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

noncomputable def signedAxisWord {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    Matrix (MinusBasis k A) (MinusBasis k A) ℂ :=
  axisSignWord (minusSectorRepresentation (n := k) (A := A)) (minusSectorAction_adjoint (n := k) (A := A))
    (minusSectorAction_centralTwo (n := k) (A := A)) a

theorem signedAxisWord_eq_list {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    signedAxisWord (A := A) a =
      ((List.finRange k).map fun i => if a i then (signedCoordinateAxes A i).axisSign else 1).prod :=
  axisSignWord_eq_list _ _ _ a

theorem signedAxisWord_square {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    signedAxisWord (A := A) a * signedAxisWord (A := A) a = 1 :=
  axisSignWord_square _ _ _ a

theorem signedAxisWord_adjoint {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a : Qubits k) :
    (signedAxisWord (A := A) a)ᴴ = signedAxisWord (A := A) a := axisSignWord_adjoint _ _ _ a

theorem signedAxisWord_xor {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a b : Qubits k) :
    signedAxisWord (A := A) a * signedAxisWord (A := A) b = signedAxisWord (fun i => xor (a i) (b i)) :=
  axisSignWord_mul _ _ _ a b

theorem signedAxisWord_commutes {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (a : Qubits k) (g : ExtendedPauli k) : Commute (signedAxisWord (A := A) a) (minusSectorAction g) :=
  axisSignWord_commutes_rep (minusSectorRepresentation (n := k) (A := A))
    (minusSectorAction_adjoint (n := k) (A := A)) (minusSectorAction_centralTwo (n := k) (A := A)) a g

theorem signedAxisWords_commute {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (a b : Qubits k) :
    Commute (signedAxisWord (A := A) a) (signedAxisWord (A := A) b) := by
  show signedAxisWord (A := A) a * signedAxisWord b = signedAxisWord b * signedAxisWord a
  rw [signedAxisWord_xor, signedAxisWord_xor]
  congr 1
  funext i
  exact Bool.xor_comm (a i) (b i)

private theorem signedCoordinateSign_isometry {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A] (i : Fin k) :
    ((signedCoordinateAxes A i).axisSign)ᴴ *ₘ (signedCoordinateAxes A i).axisSign = 1 := by
  rw [ExactCoordinateAxes.axisSign_adjoint]
  exact ExactCoordinateAxes.axisSign_square _

/-- Removing the represented signs on any mask has bounded error on the
same ensemble as the original test and preparation questions. -/
theorem sourceSignWord_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor : Fin 9) (a : Qubits 9) :
    refMass (sourceQuestionDensity S κ L first prep q)
      ((signedAxisWord a - 1) *ₘ sourceSignedDilation B anchor) ≤ 1022 * globalSignLoss bits ε η := by
  let V := sourceSignedDilation B anchor
  let U (i : Fin 9) := if a i then (signedCoordinateAxes (Qubits n) i).axisSign else 1
  let loss := globalSignLoss bits ε η
  have hIso (i : Fin 9) : (U i)ᴴ *ₘ U i = 1 := by
    unfold U
    cases hi : a i
    · simp only [Bool.false_eq_true, if_false, Matrix.conjTranspose_one]
      exact Matrix.one_mul _
    · simpa only [hi, if_true] using signedCoordinateSign_isometry (A := Qubits n) i
  have hNonneg : 0 ≤ loss := globalSignLoss_nonneg bits ε η hε hη
  have hOne (i : Fin 9) :
      refMass (sourceQuestionDensity S κ L first prep q) ((U i - 1) *ₘ V) ≤ loss := by
    cases hi : a i
    · unfold U
      simp only [hi, Bool.false_eq_true, if_false, sub_self, Matrix.zero_mul]
      rw [sourceQuestionDensity_mass]
      simpa [bornWeight] using hNonneg
    · have h := sourceCoordinateSign_error_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
        hHide hComb wire hOut q hFit anchor i
      simpa only [U, hi, if_true] using h
  have h := sourceSignProduct_error_le S κ L first prep q V U hIso loss hOne (List.finRange 9)
  rw [List.length_finRange] at h
  rw [signedAxisWord_eq_list]
  exact h.trans (le_of_eq (by norm_num [loss]))

/-- Replacing a represented parity by the parity with its sign removed
costs only the accumulated sign loss and the original intertwining loss. -/
theorem sourceSignedParity_remove_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (q : Question 9) (anchor : Fin 9)
    (M : Matrix (Qubits n) (Qubits n) ℂ) (g : ExtendedPauli 9) (a : Qubits 9) (δ α : ℝ)
    (hRigidity : refMass (sourceQuestionDensity S κ L first prep q)
      (sourceSignedDilation B anchor *ₘ M - minusSectorAction g *ₘ sourceSignedDilation B anchor) ≤ δ)
    (hSign : refMass (sourceQuestionDensity S κ L first prep q)
      ((signedAxisWord a - 1) *ₘ sourceSignedDilation B anchor) ≤ α) :
    refMass (sourceQuestionDensity S κ L first prep q)
      (sourceSignedDilation B anchor *ₘ M - (minusSectorAction g *ₘ signedAxisWord a) *ₘ
        sourceSignedDilation B anchor) ≤ 2 * (δ + α) := by
  let V := sourceSignedDilation B anchor
  let T := minusSectorAction (A := Qubits n) g
  let U := signedAxisWord (A := Qubits n) a
  let D := V *ₘ M - T *ₘ V
  let A := (U - 1) *ₘ V
  have hEq : V *ₘ M - (T *ₘ U) *ₘ V = D - T *ₘ A := by
    have hDiff : (U - 1) *ₘ V = U *ₘ V - V := by
      have h := Matrix.sub_mul U (1 : Matrix (MinusBasis 9 (Qubits n)) _ ℂ) V
      rw [Matrix.one_mul] at h
      exact h
    rw [show A = U *ₘ V - V from hDiff]
    have hDist : T *ₘ (U *ₘ V - V) = T *ₘ (U *ₘ V) - T *ₘ V := Matrix.mul_sub _ _ _
    have hAssoc : (T *ₘ U) *ₘ V = T *ₘ (U *ₘ V) := Matrix.mul_assoc _ _ _
    rw [hDist, hAssoc]
    unfold D
    abel
  rw [hEq]
  have h := sourceDensity_operator_sub_le S κ L first prep q D (T *ₘ A)
  dsimp only at h
  have hLeft := sourceDensity_operator_left_isometry S κ L first prep q T A (signedSectorAction_isometry (A := Qubits n) g)
  rw [hLeft] at h
  change refMass (sourceQuestionDensity S κ L first prep q) (D - T *ₘ A) ≤ _
  linarith only [h, hRigidity, hSign]

end QSampVerif.HNTest
