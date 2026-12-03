import Theorems.Lem_QSampVerif_HNSourceCrossConsistency
import Theorems.Lem_QSampVerif_HNLargeParitySoundness

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem firstMarginal_reportBit_check {n : ℕ} (T : Trial n) (hBits : T.first.answerBits = 1)
    (a b : Str) (h : (wrapConsistency T true false).acceptsReport a b = true) :
    reportBit b = reportBit a := by
  unfold Trial.acceptsReport at h
  rw [wrapConsistency_check, Bool.and_eq_true] at h
  have he : b.take T.first.answerBits = a.take T.first.answerBits := (beq_iff_eq.mp h.2).symm
  have hf := congrArg reportBit he
  unfold reportBit at hf ⊢
  rwa [hBits, reportPrefix_getD a 0 1 (by decide), reportPrefix_getD b 0 1 (by decide)] at hf

theorem firstMarginal_reportBit_loss {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (T : Trial 9)
    (hBits : T.first.answerBits = 1) (hFit : T.first.jointSize ≤ 3) :
    let ℓ := Question.frameWidth 9
    let q := T.first.fixedCode ℓ
    let ψ := runLayered prep (zeroState n)
    (∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
      bornWeight ((1 - B.responseEffect T.first.code
        (fun z => decide (reportBit z = reportBit (decodedLabel S κ L ℓ r q decode)))) *ᵥ
        compiledCHSHFirstState S κ L ℓ first q ψ r)) ≤
      bornWeight ψ - ((wrapConsistency T true false).questionSet ℓ decode).testScore S κ L first B ψ := by
  let ℓ := Question.frameWidth 9
  let C := wrapConsistency T true false
  let ψ := runLayered prep (zeroState n)
  have h := fixedTrial_mismatch_defect_le C S κ L ℓ first B ψ decode
    (fun a b => decide (reportBit b = reportBit a))
    (fun a b h => decide_eq_true (firstMarginal_reportBit_check T hBits a b h))
  dsimp only [fixedFirstState] at h
  rw [sourceQuestion_frame_length C.first hFit] at h
  exact h

private def jointParityMask {w : ℕ} (h : 1 < w) (j : Fin 3) : List (Fin w) :=
  let i₀ : Fin w := ⟨0, by omega⟩
  let i₁ : Fin w := ⟨1, h⟩
  if j = 0 then [i₀] else if j = 1 then [i₁] else [i₀, i₁]

private theorem jointParityMask_length {w : ℕ} (h : 1 < w) (j : Fin 3) :
    (jointParityMask h j).length ≤ 2 := by
  unfold jointParityMask
  split
  · simp
  · split <;> simp

private theorem jointParityMask_read {w : ℕ} (h : 1 < w) (j : Fin 3) (s : Str) :
    parityReport ((jointParityMask h j).map Fin.val) s =
      if j = 0 then s.getD 0 false else if j = 1 then s.getD 1 false else
        xor (s.getD 0 false) (s.getD 1 false) := by
  fin_cases j <;> simp [jointParityMask, parityReport]

private theorem productX_report_check {w : ℕ} (h : 1 < w) (r : ParityLabel 9) (j : Fin 3) (a b : Str)
    (hAccept : (productXCharacterization r j).acceptsReport a b = true) :
    parityReport ((jointParityMask h j).map Fin.val) b = reportBit a := by
  unfold Trial.acceptsReport at hAccept
  rw [Trial.accepts, Bool.and_eq_true] at hAccept
  have he : (a.take 1).getD 0 false =
      if j = 0 then (b.take 2).getD 0 false else if j = 1 then (b.take 2).getD 1 false else
        xor ((b.take 2).getD 0 false) ((b.take 2).getD 1 false) := beq_iff_eq.mp hAccept.2
  rw [reportPrefix_getD a 0 1 (by decide), reportPrefix_getD b 0 2 (by decide),
    reportPrefix_getD b 1 2 (by decide)] at he
  rw [jointParityMask_read]
  exact he.symm

/-- The three literal X-control comparisons certify the product of the
prover's R and control-X observables on every framed first question. -/
theorem productX_error_of_hiding {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ) (r : ParityLabel 9)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (hLoss : ∀ (j : Fin 3) (c : Bool), let T := wrapConsistency (productXCharacterization r j) c false
      let ψ := runLayered prep (zeroState n)
      bornWeight ψ - (T.questionSet (Question.frameWidth 9) decode).testScore S κ L first B ψ ≤ ε)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η) :
    let A := smallAnswerMatrix B (.small (.small (.parity r)))
    let Xc := smallAnswerMatrix B (.small (.small .auxiliaryX))
    let AX := smallAnswerMatrix B (.small (.small (.productX r)))
    sourceQuestionError S κ L first prep q (AX - A * Xc) ≤ 384 * ε + 112 * η := by
  let T := productXCharacterization r
  let E := sourceQuestionError S κ L first prep q
  let ℓ := Question.frameWidth 9
  have hPos : 0 < B.outW.length := by omega
  have hTwo : 1 < B.outW.length := by omega
  let mask₁ : List (Fin B.outW.length) := [⟨0, hPos⟩]
  let mask₂ := jointParityMask hTwo
  let U (j : Fin 3) := smallAnswerMatrix B (T j).first
  let V (j : Fin 3) := B.responseSign (T j).second.code (parityReport ((mask₂ j).map Fin.val))
  have hUsize (j : Fin 3) : numInstr (B.nativeParityReflection (T j).first.code mask₁) ≤
      8 * (n + numInstr B.circ) + 2 := smallAnswerWord_numInstr_le _ _ _
  have hVsize (j : Fin 3) : numInstr (B.nativeParityReflection (T j).second.code (mask₂ j)) ≤
      8 * (n + numInstr B.circ) + 4 := by
    have hLen := jointParityMask_length hTwo j
    have h := B.nativeParityReflection_numInstr_le (T j).second.code (mask₂ j)
    change (mask₂ j).length ≤ 2 at hLen
    omega
  have hCross (j : Fin 3) : E (U j - V j) ≤ 16 * ε + 4 * η := by
    have hBudget : numInstr (B.nativeParityReflection (T j).first.code mask₁) +
        numInstr (B.nativeParityReflection (T j).second.code (mask₂ j)) ≤ largeParityGateBudget B := by
      have h₁ := hUsize j
      have h₂ := hVsize j
      unfold largeParityGateBudget magicSquareGateBudget
      omega
    have h := sourceCrossConsistency_of_hiding S κ L first B prep decode (T j) ε η (largeParityGateBudget B)
      q hFit (by change 0 ≤ 3; decide) mask₁ (mask₂ j)
      (by rw [parityReport_head]; exact firstMarginal_reportBit_check (T j) rfl)
      (by rw [parityReport_head]; exact productX_report_check hTwo r j)
      (hLoss j true) (hLoss j false) hBudget hHide
    rw [parityReport_head] at h
    exact h
  have hPair : V 0 * V 1 = V 2 := by
    change B.responseSign (T 0).second.code (parityReport ((jointParityMask hTwo 0).map Fin.val)) *
      B.responseSign (T 0).second.code (parityReport ((jointParityMask hTwo 1).map Fin.val)) =
      B.responseSign (T 0).second.code (parityReport ((jointParityMask hTwo 2).map Fin.val))
    rw [B.responseSign_mul_xor]
    congr 1
    funext z
    rw [jointParityMask_read, jointParityMask_read, jointParityMask_read]
    rfl
  let d := U 0 - V 0
  let u := B.nativeParityReflection (T 0).first.code mask₁
  let v := B.nativeParityReflection (T 0).second.code (mask₂ 0)
  let w := B.nativeParityReflection (T 1).first.code mask₁
  let read (rec : CompiledCHSHRecord S κ L ℓ first.outW.length) :=
    reportBit (decodedLabel S κ L ℓ rec ((T 1).first.fixedCode ℓ) decode)
  have hd (z : QState n) : runLayered u z - runLayered v z = d *ᵥ z := by
    simp only [u, v, d, B.nativeParityReflection_run, Matrix.sub_mulVec]
    rw [parityReport_head]
    rfl
  have hSize : numInstr u + numInstr v + 2 * numInstr w ≤ largeParityGateBudget B := by
    have h₀ : numInstr u ≤ 8 * (n + numInstr B.circ) + 2 := hUsize 0
    have h₁ : numInstr v ≤ 8 * (n + numInstr B.circ) + 4 := hVsize 0
    have h₂ : numInstr w ≤ 8 * (n + numInstr B.circ) + 2 := hUsize 1
    unfold largeParityGateBudget magicSquareGateBudget
    omega
  have hFirst : (T 1).first.jointSize ≤ 3 := by change 0 ≤ 3; decide
  have hm := (firstMarginal_reportBit_loss S κ L first B prep decode (T 1) rfl hFirst).trans (hLoss 1 true)
  have hs := sourceQuestionError_native_switching S κ L first B prep u v d hd q (T 1).first hFit
    hFirst (T 1).first.code mask₁ (largeParityGateBudget B) ε η read
    (by rw [parityReport_head]; exact hm) hSize hHide
  rw [parityReport_head] at hs
  change E (d * U 1) ≤ 2 * E d + 32 * ε + 12 * η at hs
  have hInsert : E (d * U 1) ≤ 64 * ε + 20 * η := by linarith [hCross 0]
  have hNeg (M : Matrix (Qubits n) (Qubits n) ℂ) : E (-M) = E M := by
    simpa only [answerSign, if_true, neg_one_smul] using sourceQuestionError_sign S κ L first prep q M true
  have hLeft : E (V 0 * (V 1 - U 1)) = E (V 1 - U 1) := by
    apply sourceQuestionError_left_iso
    unfold V
    rw [B.responseSign_hermitian, B.responseSign_square]
  let e₀ := U 2 - V 2
  let e₁ := (V 0 - U 0) * U 1
  let e₂ := V 0 * (V 1 - U 1)
  have he₁ : E e₁ ≤ 64 * ε + 20 * η := by
    change E ((V 0 - U 0) * U 1) ≤ _
    rw [← neg_sub (U 0) (V 0), Matrix.neg_mul, hNeg]
    exact hInsert
  have he₂ : E e₂ ≤ 16 * ε + 4 * η := by
    change E (V 0 * (V 1 - U 1)) ≤ _
    rw [hLeft, ← neg_sub (U 1) (V 1), hNeg]
    exact hCross 1
  have hEq : U 2 - U 0 * U 1 = e₀ + e₁ + e₂ := by
    simp only [e₀, e₁, e₂, Matrix.sub_mul, Matrix.mul_sub, hPair]
    abel
  have h₀ := sourceQuestionError_add_le S κ L first prep q e₀ e₁
  have h₁ := sourceQuestionError_add_le S κ L first prep q (e₀ + e₁) e₂
  change E (e₀ + e₁) ≤ 2 * E e₀ + 2 * E e₁ at h₀
  change E (e₀ + e₁ + e₂) ≤ 2 * E (e₀ + e₁) + 2 * E e₂ at h₁
  have hNonneg : 0 ≤ E e₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he₀ : E e₀ ≤ 16 * ε + 4 * η := hCross 2
  change E (U 2 - U 0 * U 1) ≤ _
  rw [hEq]
  linarith

theorem productX_error_of_score {n : ℕ} (S : QFHEScheme) (κ L bits : ℕ) (first B : RoundStep n)
    (prep : Layered n) (decode : RSPFirstDecoder) (ε η : ℝ)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (largeParityGateBudget B) η)
    (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (relation : Fin 3) (a b : Qubits 9) :
    let r := (sourceConjugationLabels relation a b).2.2
    let A := smallAnswerMatrix B (.small (.small (.parity r)))
    let Xc := smallAnswerMatrix B (.small (.small .auxiliaryX))
    let AX := smallAnswerMatrix B (.small (.small (.productX r)))
    sourceQuestionError S κ L first prep q (AX - A * Xc) ≤ 384 * sourceLocalLoss bits ε η + 112 * η := by
  let p := sourceConjugationLabels relation a b
  apply productX_error_of_hiding S κ L first B prep decode (sourceLocalLoss bits ε η) η p.2.2 hOut q hFit _ hHide
  intro j mode
  apply supportedSourceTrial_loss_le S κ L bits first B prep decode ε η hChsh hScore
  let cs : CommutationCoins := ⟨false, 0, 0, false, false, false⟩
  let coin : ConjugationCoins := ⟨2, 0, cs, 0, false, j, mode, false⟩
  obtain ⟨c, hc, he⟩ := sourceTrial_conjugationLeaf (sampleSourceCoins 0 (fun i => i.elim0)) relation a b coin
  exact ⟨c, by rw [hc]; decide, by simpa [conjugation, coin, p] using he⟩

end QSampVerif.HNTest
