import Theorems.Lem_QSampVerif_HNSmallLargeSoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Express the native conditioned switching estimate as a right
multiplication of the matrix defect evaluated on the literal source state. -/
theorem sourceQuestionError_native_switching {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep u v : Layered n) (D : Matrix (Qubits n) (Qubits n) ℂ)
    (hD : ∀ z, runLayered u z - runLayered v z = D *ᵥ z)
    (q qMatch : Question 9) (hFit : q.jointSize ≤ 3) (hMatchFit : qMatch.jointSize ≤ 3)
    (msg : Str) (mask : List (Fin B.outW.length)) (budget : ℕ) (ε η : ℝ)
    (expected : CompiledCHSHRecord S κ L (Question.frameWidth 9) first.outW.length → Bool)
    (hDefect :
      let ℓ := Question.frameWidth 9
      let read := parityReport (mask.map Fin.val)
      (∑ r, bornWeight ((1 - B.responseEffect msg (fun z => decide (read z = expected r))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first (qMatch.fixedCode ℓ) (runLayered prep (zeroState n)) r)) ≤ ε)
    (hSize : numInstr u + numInstr v + 2 * numInstr (B.nativeParityReflection msg mask) ≤ budget)
    (hHide : SourceDifferenceHiding S κ L first prep budget η) :
    sourceQuestionError S κ L first prep q (D * B.responseSign msg (parityReport (mask.map Fin.val))) ≤
      2 * sourceQuestionError S κ L first prep q D + 32 * ε + 12 * η := by
  let ℓ := Question.frameWidth 9
  let U := B.responseSign msg (parityReport (mask.map Fin.val))
  let w := B.nativeParityReflection msg mask
  let pair : Bool → Question 9 := fun b => if b then qMatch else q
  have hPairs (b : Bool) : (pair b).jointSize ≤ 3 := by cases b <;> assumption
  have hBare : numInstr u + numInstr v ≤ budget := by omega
  have hApp (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hFull : numInstr (w ++ u) + numInstr (w ++ v) ≤ budget := by
    rw [hApp, hApp]
    change numInstr u + numInstr v + 2 * numInstr w ≤ budget at hSize
    omega
  have h := encryptedDifferenceMass_switching_of_hiding S κ L ℓ first B prep u v
    (q.fixedCode ℓ) (qMatch.fixedCode ℓ) msg mask expected ε η hDefect
    (hHide pair hPairs u v hBare) (hHide pair hPairs (w ++ u) (w ++ v) hFull)
  change encryptedDifferenceMass S κ L ℓ first prep (w ++ u) (w ++ v) (q.fixedCode ℓ) ≤
    2 * encryptedDifferenceMass S κ L ℓ first prep u v (q.fixedCode ℓ) + 32 * ε + 12 * η at h
  have hr (a b : Layered n) (ψ : QState n) : runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) :=
    List.foldl_append
  have hw (ψ : QState n) : runLayered w ψ = U *ᵥ ψ := B.nativeParityReflection_run _ _ _
  simp only [framedDifferenceMass_eq, hr, hw, hD, Matrix.mulVec_mulVec] at h
  exact h

/-- The large-output marginal of Protocol 6 supplies the matching bound for
right insertion of any indicated parity of the actual nine-bit report. -/
theorem pureParity_marginal_loss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (W : Axis) (a : Qubits 9) (hOut : 9 ≤ B.outW.length) :
    let ℓ := Question.frameWidth 9
    let C := wrapConsistency (smallLarge (.pure W) a) true true
    let q := C.first.fixedCode ℓ
    let ψ := runLayered prep (zeroState n)
    let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
    let expected (r : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
      dotBits (fun i => (decodedLabel S κ L ℓ r q decode).getD i.val false) a
    (∑ r, bornWeight ((1 - B.responseEffect C.second.code (fun z => decide (read z = expected r))) *ᵥ
      compiledCHSHFirstState S κ L ℓ first q ψ r)) ≤
      bornWeight ψ - (C.questionSet ℓ decode).testScore S κ L first B ψ := by
  let ℓ := Question.frameWidth 9
  let C := wrapConsistency (smallLarge (.pure W) a) true true
  let q := C.first.fixedCode ℓ
  let read := parityReport ((reportMask (w := B.outW.length) a).map Fin.val)
  let labelParity (lab : Str) := dotBits (fun i => lab.getD i.val false) a
  let ψ := runLayered prep (zeroState n)
  have hAccept (lab raw : Str) (h : C.acceptsReport lab raw = true) : read raw = labelParity lab := by
    unfold Trial.acceptsReport at h
    rw [show C = wrapConsistency (smallLarge (.pure W) a) true true from rfl,
      wrapConsistency_check, Bool.and_eq_true] at h
    have he : raw.take 9 = lab.take 9 := (beq_iff_eq.mp h.2).symm
    have hc (i : Fin 9) : raw.getD i.val false = lab.getD i.val false :=
      (reportPrefix_getD raw i.val 9 i.isLt).symm.trans
        ((congrArg (fun r : Str => r.getD i.val false) he).trans (reportPrefix_getD lab i.val 9 i.isLt))
    change parityReport ((reportMask (w := B.outW.length) a).map Fin.val) raw = _
    rw [reportMask_parity_eq_dot a raw hOut, show (fun i : Fin 9 => raw.getD i.val false) =
      fun i => lab.getD i.val false from funext hc]
  have h := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode (fun lab raw => decide (read raw = labelParity lab))
    (fun lab raw ha => decide_eq_true (hAccept lab raw ha))
  have hLen : q.length = ℓ := sourceQuestion_frame_length C.first (by change 0 ≤ 3; decide)
  dsimp only [fixedFirstState] at h
  rw [hLen] at h
  exact h

end QSampVerif.HNTest
