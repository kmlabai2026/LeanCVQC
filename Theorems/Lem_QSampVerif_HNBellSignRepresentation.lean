import Theorems.Lem_QSampVerif_HNBellRepresentedSigns
import Theorems.Lem_QSampVerif_HNSignBellProjection

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

private theorem projectorProduct_left_eigen {I J : Type*} [Fintype I] [DecidableEq I]
    (A : J → Matrix I I ℂ) (T : Matrix I I ℂ) (j : J) (s : ℂ)
    (hc : ∀ i, T * A i = A i * T) (he : T * A j = s • A j)
    (l : List J) (hj : j ∈ l) :
    T * projectorProduct A l = s • projectorProduct A l := by
  induction l with
  | nil => exact (List.not_mem_nil hj).elim
  | cons i l ih =>
    change T * (A i * projectorProduct A l) = s • (A i * projectorProduct A l)
    rcases List.mem_cons.mp hj with rfl | ht
    · rw [← Matrix.mul_assoc, he, Matrix.smul_mul]
    · rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, ih ht, Matrix.mul_smul]

private theorem controlProjection_left_eigen {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ) (hT : T * T = 1) (b : Bool) :
    T * controlProjection T b = answerSign b • controlProjection T b := by
  cases b <;> simp [controlProjection, answerSign, Matrix.mul_add, hT] <;> module

/-- The complete decoded Bell projector satisfies each original per-pair
XX or ZZ eigenvalue equation, with the literal decoded bit. -/
theorem signedBellProjection_eigen {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (lab : Str) (k : BellCoordinate shifted) :
    minusSectorAction (A := A) (bellPairWord shifted k) * signedBellProjection shifted lab =
      answerSign (bellRecordedBit shifted k.1 k.2 lab) • signedBellProjection (A := A) shifted lab := by
  let T := minusSectorAction (A := A) (bellPairWord shifted k)
  have hTsq : T * T = 1 := by
    calc
      _ = minusSectorAction (A := A) (bellPairWord shifted k * bellPairWord shifted k) :=
        (minusSectorAction_mul _ _).symm
      _ = _ := by rw [bellPairWord_square, minusSectorAction_one]
  have hComm (l : BellCoordinate shifted) : T * bellPairEffect shifted lab l = bellPairEffect shifted lab l * T := by
    let R := minusSectorAction (A := A) (bellPairWord shifted l)
    have hTR : T * R = R * T := by
      calc
        _ = minusSectorAction (A := A) (bellPairWord shifted k * bellPairWord shifted l) :=
          (minusSectorAction_mul _ _).symm
        _ = minusSectorAction (A := A) (bellPairWord shifted l * bellPairWord shifted k) := by rw [bellPairWord_commute]
        _ = _ := minusSectorAction_mul _ _
    change T * controlProjection R (bellRecordedBit shifted l.1 l.2 lab) =
      controlProjection R (bellRecordedBit shifted l.1 l.2 lab) * T
    simp only [controlProjection, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hTR]
  apply projectorProduct_left_eigen (bellPairEffect shifted lab) T k (answerSign (bellRecordedBit shifted k.1 k.2 lab))
    hComm (controlProjection_left_eigen T hTsq _)
  exact List.mem_ofFn.mpr ⟨(bellProjectionIndex shifted).symm k, (bellProjectionIndex shifted).apply_symm_apply k⟩

theorem bellPairWord_coordinates (shifted : Bool) (i : Fin (bellCount 9 shifted)) (zAxis : Bool) :
    let p := bellRows 9 shifted i
    bellPairWord shifted (zAxis, i) =
      if zAxis then zWord (axisMask p.1) * zWord (axisMask p.2)
      else xWord (axisMask p.1) * xWord (axisMask p.2) := by
  dsimp only
  cases zAxis
  · exact (xWord_mul _ _).symm
  · exact (zWord_mul _ _).symm

private def bellLocalFWord (j : Fin 9) : ExtendedPauli 9 :=
  central 9 1 * gWord (axisMask j) * zWord (axisMask j)

theorem signBellWord_coordinates (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) :
    let p := bellRows 9 shifted i
    signBellWord shifted mixed i =
      if mixed then
        if shifted then bellLocalFWord p.1 * gWord (axisMask p.2)
        else gWord (axisMask p.1) * bellLocalFWord p.2
      else gWord (axisMask p.1) * gWord (axisMask p.2) := by
  cases mixed
  · exact (gWord_mul _ _).symm
  · cases shifted <;> fin_cases i <;> apply ExtendedPauli.ext
    all_goals first | rfl | (funext j; fin_cases j <;> rfl)

private theorem signBellWord_square (shifted mixed : Bool) (i : Fin (bellCount 9 shifted)) :
    signBellWord shifted mixed i * signBellWord shifted mixed i = 1 := by
  cases shifted <;> cases mixed <;> fin_cases i <;> apply ExtendedPauli.ext
  all_goals first | rfl | (funext j; fin_cases j <;> rfl)

private theorem bellRows_ne (shifted : Bool) (i : Fin (bellCount 9 shifted)) :
    (bellRows 9 shifted i).1 ≠ (bellRows 9 shifted i).2 := by
  cases shifted <;> revert i <;> decide

private noncomputable abbrev bellRepresentation (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    ExtendedPauli k →* Matrix (MinusBasis k A) (MinusBasis k A) ℂ :=
  minusSectorRepresentation (n := k) (A := A)

private theorem bellRepresentation_apply (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A]
    (g : ExtendedPauli k) : (bellRepresentation k A) g = minusSectorAction (A := A) g := rfl

private theorem bellRepresentedAdjoint (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] (g : ExtendedPauli k) :
    ((bellRepresentation k A) g)ᴴ = (bellRepresentation k A) g⁻¹ :=
  minusSectorAction_adjoint (n := k) (A := A) g

private theorem bellRepresentedCentral (k : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :
    (bellRepresentation k A) (central k 2) = -1 :=
  minusSectorAction_centralTwo (n := k) (A := A)

/-- Paired signs in the same signed regular space as the measured
Bell and mixed-basis rigidity estimates. -/
noncomputable def sourceBellEdgeSigns (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) : Matrix (MinusBasis 9 A) (MinusBasis 9 A) ℂ :=
  let p := bellRows 9 shifted i
  representedEqualSigns (bellRepresentation 9 A) (bellRepresentedAdjoint 9 A)
    (bellRepresentedCentral 9 A) p.1 p.2

theorem sourceBellEdgeSigns_complement (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let p := bellRows 9 shifted i
    (2 : ℂ) • (1 - sourceBellEdgeSigns A shifted i) =
      1 - (1 / 2 : ℂ) • ∑ a : Bool, ∑ b : Bool,
        minusSectorAction (A := A) (axisSignChoice p.1 a * axisSignChoice p.2 b) := by
  let p := bellRows 9 shifted i
  let ρ := bellRepresentation 9 A
  let K (j : Fin 9) := (representedCoordinateAxes ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) j).axisSign
  have h : (2 : ℂ) • (1 - sourceBellEdgeSigns A shifted i) = 1 - K p.1 * K p.2 := by
    change (2 : ℂ) • (1 - controlProjection (K p.1 * K p.2) false) = _
    simp only [controlProjection, show answerSign false = 1 from rfl, one_smul]
    module
  rw [h]
  have hCom := representedAxisSign_pair_complement ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) p.1 p.2
  change 1 - K p.1 * K p.2 = 1 - (1 / 2 : ℂ) • ∑ a, ∑ b, ρ (axisSignChoice p.1 a * axisSignChoice p.2 b) at hCom
  simpa only [ρ, bellRepresentation_apply] using hCom

theorem sourceBellEdgeSigns_projector (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) :
    (sourceBellEdgeSigns A shifted i)ᴴ = sourceBellEdgeSigns A shifted i ∧
      sourceBellEdgeSigns A shifted i * sourceBellEdgeSigns A shifted i = sourceBellEdgeSigns A shifted i := by
  let p := bellRows 9 shifted i
  let ρ := bellRepresentation 9 A
  let K (j : Fin 9) := (representedCoordinateAxes ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) j).axisSign
  have hComm : Commute (K p.1) (K p.2) :=
    representedAxisSigns_commute ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) p.1 p.2
  have hAdj (j : Fin 9) : (K j)ᴴ = K j := ExactCoordinateAxes.axisSign_adjoint _
  have hSq (j : Fin 9) : K j * K j = 1 := ExactCoordinateAxes.axisSign_square _
  have hAdj₂ : (K p.1 * K p.2)ᴴ = K p.1 * K p.2 := by
    rw [Matrix.conjTranspose_mul, hAdj, hAdj, hComm.eq]
  have hSq₂ : (K p.1 * K p.2) * (K p.1 * K p.2) = 1 := by
    calc
      _ = K p.1 * ((K p.2 * K p.1) * K p.2) := by simp only [Matrix.mul_assoc]
      _ = (K p.1 * K p.1) * (K p.2 * K p.2) := by rw [hComm.symm.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSq, hSq, Matrix.mul_one]
  exact controlProjection_projector _ hAdj₂ hSq₂ false

/-- On the complete decoded Bell space, the active verifier choice measures
precisely equality of the edge's two sign coordinates. -/
theorem sourceBellEdgeSigns_exact (A : Type*) [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) (lab : Str) :
    let activeMixed := !(bellRecordedBit shifted true i lab)
    controlProjection (minusSectorAction (A := A) (signBellWord shifted activeMixed i)) (signBellExpected shifted i lab) *
        signedBellProjection shifted lab =
      sourceBellEdgeSigns A shifted i * signedBellProjection shifted lab := by
  let p := bellRows 9 shifted i
  let ρ := bellRepresentation 9 A
  let U (j : Fin 9) := representedCoordinateAxes ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) j
  let P := signedBellProjection (A := A) shifted lab
  let u := bellRecordedBit shifted false i lab
  let v := bellRecordedBit shifted true i lab
  have hX : (U p.1).x * (U p.2).x * P = answerSign u • P := by
    have h := signedBellProjection_eigen (A := A) shifted lab (false, i)
    rw [← bellRepresentation_apply 9 A (bellPairWord shifted (false, i))] at h
    rw [bellPairWord_coordinates, if_neg Bool.false_ne_true, map_mul] at h
    change ρ (xWord (axisMask p.1)) * ρ (xWord (axisMask p.2)) * P = answerSign u • P
    exact h
  have hZ : (U p.1).z * (U p.2).z * P = answerSign v • P := by
    have h := signedBellProjection_eigen (A := A) shifted lab (true, i)
    rw [← bellRepresentation_apply 9 A (bellPairWord shifted (true, i))] at h
    rw [bellPairWord_coordinates, if_pos rfl, map_mul] at h
    change ρ (zWord (axisMask p.1)) * ρ (zWord (axisMask p.2)) * P = answerSign v • P
    exact h
  have hne : p.1 ≠ p.2 := bellRows_ne shifted i
  dsimp only
  rw [← bellRepresentation_apply 9 A (signBellWord shifted (!(bellRecordedBit shifted true i lab)) i)]
  change controlProjection (ρ (signBellWord shifted (!v) i)) (signBellExpected shifted i lab) * P =
    representedEqualSigns ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) p.1 p.2 * P
  cases hV : v
  · have hE : signBellExpected shifted i lab = !u := by simp [signBellExpected, u, v, hV]
    have hZ' : (U p.1).z * (U p.2).z * P = P := by simpa only [hV, show answerSign false = 1 from rfl, one_smul] using hZ
    rw [Bool.not_false, hE, signBellWord_coordinates]
    cases shifted
    · change controlProjection (ρ (gWord (axisMask p.1) * bellLocalFWord p.2)) (!u) * P = _
      rw [map_mul]
      exact representedGF_bell_sign_identity ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) p.1 p.2 hne false u P hX hZ'
    · change controlProjection (ρ (bellLocalFWord p.1 * gWord (axisMask p.2))) (!u) * P = _
      rw [map_mul]
      exact representedGF_bell_sign_identity ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) p.1 p.2 hne true u P hX hZ'
  · have hE : signBellExpected shifted i lab = u := by simp [signBellExpected, u, v, hV]
    have hZ' : (U p.1).z * (U p.2).z * P = -P := by
      simpa only [hV, show answerSign true = -1 from rfl, neg_one_smul] using hZ
    rw [Bool.not_true, hE, signBellWord_coordinates, if_neg Bool.false_ne_true, map_mul]
    exact representedGG_bell_sign_identity ρ (bellRepresentedAdjoint 9 A) (bellRepresentedCentral 9 A) p.1 p.2 hne u P hX hZ'

private theorem sourceActiveBellSign_projector {A : Type*} [Fintype A] [DecidableEq A] (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) (lab : Str) :
    let g := signBellWord shifted (!(bellRecordedBit shifted true i lab)) i
    let T := controlProjection (minusSectorAction (A := A) g) (signBellExpected shifted i lab)
    Tᴴ = T ∧ T * T = T := by
  let g := signBellWord shifted (!(bellRecordedBit shifted true i lab)) i
  have hG : g * g = 1 := signBellWord_square _ _ _
  have hT : (minusSectorAction (A := A) g)ᴴ = minusSectorAction g := by
    rw [minusSectorAction_adjoint, inv_eq_of_mul_eq_one_right hG]
  have hSq : minusSectorAction (A := A) g * minusSectorAction g = 1 := by
    calc
      _ = minusSectorAction (A := A) (g * g) := (minusSectorAction_mul _ _).symm
      _ = _ := by rw [hG, minusSectorAction_one]
  exact controlProjection_projector _ hT hSq _

private theorem complement_projector_contraction {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hAdj : Pᴴ = P) (hSq : P * P = P) (ψ : I → ℂ) :
    bornWeight ((1 - P) *ᵥ ψ) ≤ bornWeight ψ := by
  apply bornWeight_projection_le
  · simp [hAdj]
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hSq, sub_self, sub_zero]

private theorem sign_missing_from_bell_support {I : Type*} [Fintype I] [DecidableEq I]
    (P Q R : Matrix I I ℂ) (hQ : Qᴴ = Q) (hQ₂ : Q * Q = Q) (hR : Rᴴ = R) (hR₂ : R * R = R)
    (h : Q * P = R * P) (ψ : I → ℂ) :
    bornWeight ((1 - R) *ᵥ ψ) ≤ 6 * bornWeight ((1 - P) *ᵥ ψ) + 4 * bornWeight ((1 - Q) *ᵥ ψ) := by
  let d := (1 - P) *ᵥ ψ
  have hOne : (1 - R) * P = (1 - Q) * P := by
    simp only [Matrix.sub_mul, Matrix.one_mul, h]
  have hMatrix : (1 - R : Matrix I I ℂ) = (1 - R) * (1 - P) + (1 - Q) * P := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← hOne, sub_add_cancel]
  have hAux : (1 - Q) * P = (1 - Q) - (1 - Q) * (1 - P) := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have h1 := bornWeight_add_le ((1 - R) *ᵥ d) ((1 - Q) *ᵥ (P *ᵥ ψ))
  have h2 := bornWeight_add_le ((1 - Q) *ᵥ ψ) (-((1 - Q) *ᵥ d))
  have hNeg : bornWeight (-((1 - Q) *ᵥ d)) = bornWeight ((1 - Q) *ᵥ d) := by
    simp [bornWeight, Pi.neg_apply, norm_neg]
  have hcR := complement_projector_contraction R hR hR₂ d
  have hcQ := complement_projector_contraction Q hQ hQ₂ d
  have hEq1 : (1 - R) *ᵥ ψ = (1 - R) *ᵥ d + (1 - Q) *ᵥ (P *ᵥ ψ) := by
    conv_lhs => rw [hMatrix]
    rw [Matrix.add_mulVec]
    simp only [Matrix.mulVec_mulVec, d]
  have hEq2 : (1 - Q) *ᵥ (P *ᵥ ψ) = (1 - Q) *ᵥ ψ + -((1 - Q) *ᵥ d) := by
    rw [Matrix.mulVec_mulVec, hAux, Matrix.sub_mulVec, sub_eq_add_neg]
    simp only [Matrix.mulVec_mulVec, d]
  rw [← hEq1] at h1
  rw [← hEq2, hNeg] at h2
  change bornWeight ((1 - R) *ᵥ ψ) ≤ 6 * bornWeight d + 4 * bornWeight ((1 - Q) *ᵥ ψ)
  linarith only [h1, h2, hcR, hcQ]

set_option maxHeartbeats 1000000 in
/-- Evidence for both literal sign subtests, on the same Bell first
question, bounds the original edge's sign mismatch. The decoded ZZ bit
selects which sign subtest contributes for each individual first report. -/
theorem sourceBellEdgeSigns_missing_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ)
    (first B : RoundStep n) (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (j : Fin 9) (shifted : Bool)
    (i : Fin (bellCount 9 shifted)) :
    let ℓ := Question.frameWidth 9
    let q := (Question.bell shifted : Question 9).fixedCode ℓ
    let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
    let V := sourceSignedDilation B j
    let δ := sourceLocalLoss bits ε η
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight (((1 - sourceBellEdgeSigns (Qubits n) shifted i) *ₘ V) *ᵥ φ r)) ≤
      6 * (24040000000016 * δ + 6008800000000 * η) +
        2 * pureRigidityLoss bits ε η + 2 * mixedRigidityLoss bits ε η + 16 * δ := by
  let ℓ := Question.frameWidth 9
  let q := (Question.bell shifted : Question 9).fixedCode ℓ
  let φ := compiledCHSHFirstState S κ L ℓ first q (runLayered prep (zeroState n))
  let V := sourceSignedDilation B j
  let Z := CompiledCHSHRecord S κ L ℓ first.outW.length
  let ψ (r : Z) := V *ᵥ φ r
  let lab (r : Z) := decodedLabel S κ L ℓ r q decode
  let P (r : Z) := signedBellProjection (A := Qubits n) shifted (lab r)
  let R := sourceBellEdgeSigns (Qubits n) shifted i
  let δ := sourceLocalLoss bits ε η
  let v (r : Z) := bellRecordedBit shifted true i (lab r)
  let T (mixed : Bool) (r : Z) :=
    controlProjection (minusSectorAction (A := Qubits n) (signBellWord shifted mixed i)) (signBellExpected shifted i (lab r))
  let Q (r : Z) := T (!(v r)) r
  let g (mixed : Bool) (r : Z) :=
    if signBellChecked shifted mixed i (lab r) then bornWeight ((1 - T mixed r) *ᵥ ψ r) else 0
  have hSumP : (∑ r, bornWeight ((1 - P r) *ᵥ ψ r)) ≤ 24040000000016 * δ + 6008800000000 * η := by
    have h := signedBellProjection_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      (hHide.mono (by unfold mixedRigidityGateBudget; omega)) hComb wire hOut j shifted
    simpa only [P, lab, ψ, φ, ℓ, q, V, δ, Matrix.mulVec_mulVec] using h
  have hSumG (mixed : Bool) : (∑ r, g mixed r) ≤
      (if mixed then mixedRigidityLoss bits ε η else pureRigidityLoss bits ε η) / 2 + 2 * δ := by
    have h := signBellCoordinate_missing_of_score S κ L bits first B prep decode ε η hε hη hChsh hScore
      hHide hComb wire hOut j shifted mixed i
    simpa only [g, T, ψ, V, φ, lab, q, ℓ, δ, Matrix.mulVec_mulVec] using h
  have hChoose (r : Z) : bornWeight ((1 - Q r) *ᵥ ψ r) = g false r + g true r := by
    cases hv : v r
    · simp [Q, g, signBellChecked, v, hv]
    · simp [Q, g, signBellChecked, v, hv]
  have hSumQ : (∑ r, bornWeight ((1 - Q r) *ᵥ ψ r)) ≤
      pureRigidityLoss bits ε η / 2 + mixedRigidityLoss bits ε η / 2 + 4 * δ := by
    simp only [hChoose, Finset.sum_add_distrib]
    have h₀ := hSumG false
    have h₁ := hSumG true
    simp only [Bool.false_eq_true, if_false, if_true] at h₀ h₁
    linarith
  have hProjR : Rᴴ = R ∧ R * R = R := sourceBellEdgeSigns_projector (Qubits n) shifted i
  have hLocal (r : Z) : bornWeight ((1 - R) *ᵥ ψ r) ≤
      6 * bornWeight ((1 - P r) *ᵥ ψ r) + 4 * bornWeight ((1 - Q r) *ᵥ ψ r) := by
    have hProjQ : (Q r)ᴴ = Q r ∧ Q r * Q r = Q r := sourceActiveBellSign_projector shifted i (lab r)
    have hEq : Q r * P r = R * P r := sourceBellEdgeSigns_exact (Qubits n) shifted i (lab r)
    exact sign_missing_from_bell_support (P r) (Q r) R hProjQ.1 hProjQ.2 hProjR.1 hProjR.2 hEq (ψ r)
  have hSum := Finset.sum_le_sum (s := Finset.univ (α := Z)) fun r _ => hLocal r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSum
  simp only [← Matrix.mulVec_mulVec]
  change (∑ r, bornWeight ((1 - R) *ᵥ ψ r)) ≤ _
  linarith only [hSum, hSumP, hSumQ]

end QSampVerif.HNTest
