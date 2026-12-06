import Theorems.Lem_QSampVerif_ProtocolNativePristineSourceReadout
import Theorems.Lem_QSampVerif_ProtocolPreparationCoinLaw

set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 3700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- The post-source tape contains the independent graph pad and sweep
mask words, followed by the actual permutation and private run tapes. -/
def protocolNativePreparationTailSections (vertices width : ℕ) :
    Qubits (4*vertices+vertices+width) ≃ Qubits (4*vertices) × Qubits vertices × Qubits width :=
  (qubitsAppendEquiv (4*vertices+vertices) width).trans
    (((qubitsAppendEquiv (4*vertices) vertices).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem protocolNativePreparationTailSections_word (vertices width : ℕ)
    (key : Qubits (4*vertices)) (mask : Qubits vertices) (rest : Qubits width) :
    List.ofFn ((protocolNativePreparationTailSections vertices width).symm (key,mask,rest)) =
      List.ofFn key++List.ofFn mask++List.ofFn rest := by
  change List.ofFn (Fin.append (Fin.append key mask) rest) = _
  rw [List.ofFn_fin_append,List.ofFn_fin_append]

/-- The uniform original tail average is the product average over
those same three literal intervals. -/
theorem protocolNativePreparationTailSections_average (vertices width : ℕ) (pay : Str → ℝ) :
    ((2 : ℝ)^(4*vertices+vertices+width))⁻¹ *
      (∑ tape : Qubits (4*vertices+vertices+width), pay (List.ofFn tape)) =
    ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ * ((2 : ℝ)^width)⁻¹ *
      ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ prep : Qubits width,
        pay (List.ofFn key++List.ofFn mask++List.ofFn prep) := by
  let e := protocolNativePreparationTailSections vertices width
  let F (p : Qubits (4*vertices) × Qubits vertices × Qubits width) := pay (List.ofFn (e.symm p))
  have hSum : (∑ t : Qubits (4*vertices+vertices+width), pay (List.ofFn t)) =
      ∑ p : Qubits (4*vertices) × Qubits vertices × Qubits width, F p := by
    exact (e.symm.sum_comp (fun t => pay (List.ofFn t))).symm
  rw [hSum,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,F,protocolNativePreparationTailSections_word,e,pow_add,mul_inv_rev]
  ring

/-- Under the typed tail split, these are the very same pad and mask
bits recovered by the literal original verifier. -/
theorem protocolNativePreparationTailSections_fields
    (vertices : ℕ) (widths : List ℕ) (earlier : Str)
    (key : Qubits (4*vertices)) (mask : Qubits vertices) (rest : Qubits widths.sum) :
    let tail := List.ofFn ((protocolNativePreparationTailSections vertices widths.sum).symm (key,mask,rest))
    let tape := earlier++tail
    mbqcKeyTape tape earlier.length vertices = List.ofFn key ∧
      mbqcMaskTape tape earlier.length vertices = List.ofFn mask ∧
      indexedTapeSegments (earlier.length+4*vertices+vertices) widths tape =
        List.ofFn (fun i => List.ofFn (indexedTapeSeeds widths rest i)) := by
  intro tail tape
  let q := List.ofFn key
  let m := List.ofFn mask
  let r := List.ofFn rest
  have hTape : tape = ((earlier++q)++m)++r := by
    unfold tape tail q m r
    rw [protocolNativePreparationTailSections_word,← List.append_assoc,← List.append_assoc]
  have hField (past : Str) {n : ℕ} (word : Qubits n) (future : Str) (i : Fin n) :
      (past++List.ofFn word++future).getD (past.length+i.val) false = word i := by
    have hi : past.length+i.val < (past++List.ofFn word).length := by
      rw [List.length_append,List.length_ofFn]
      omega
    have ht : past.length+i.val < (past++List.ofFn word++future).length :=
      hi.trans_le (by simp only [List.length_append]; exact Nat.le_add_right ..)
    have hj : past.length+i.val-past.length < (List.ofFn word).length := by
      rw [Nat.add_sub_cancel_left,List.length_ofFn]
      exact i.isLt
    rw [List.getD_eq_getElem _ _ ht,List.getElem_append_left hi,List.getElem_append_right (by omega),List.getElem_ofFn]
    exact congrArg word (Fin.ext (Nat.add_sub_cancel_left _ _))
  refine ⟨?_,?_,?_⟩
  · unfold mbqcKeyTape
    apply congrArg List.ofFn
    funext i
    rw [hTape,List.append_assoc (earlier++q) m r]
    exact hField earlier key (m++r) i
  · unfold mbqcMaskTape
    apply congrArg List.ofFn
    funext i
    have hLen : (earlier++q).length = earlier.length+4*vertices := by simp [q]
    rw [hTape,← hLen]
    exact hField (earlier++q) mask r i
  · have hLen : ((earlier++q)++m).length = earlier.length+4*vertices+vertices := by
      simp only [q,m,List.length_append,List.length_ofFn]
    rw [hTape,← hLen]
    exact indexedTapeSegments_eq_seedWords widths rest ((earlier++q)++m)

/-- The actual verifier coin width is the sum of the original source
interval, the two graph intervals, and the roster's independent
private preparation intervals. -/
theorem protocolNativePreparationTailWidth_eq {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) :
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    V.coinLen (commonInput lam C) - protocolNativeSourceCoinWidth S b lam C =
      4*vertices+vertices+(protocolPreparationCoinWidths lam C).sum := by
  intro vertices
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hCount := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
  have hSource : protocolNativeSourceCoinWidth S b lam C =
      rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits := by
    unfold protocolNativeSourceCoinWidth
    rw [hCount]
    rfl
  have hVertices : mbqcPlanVertices plans = vertices :=
    congrArg (fun ds => (ds.map MBQCDimensions.vertices).sum) hGeo
  have hLen : V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum := by
    rw [hCoin]
    exact (hFront lam C []).2.2.2.2.2.2.2.1
  change V.coinLen x - protocolNativeSourceCoinWidth S b lam C = _
  rw [hLen,rspFrontPreparationOffset,← hSource,hVertices]
  omega

/-- The actual common signed output averages over separate graph pad,
sweep mask, and private roster intervals. -/
theorem protocolNativePristineSourceReadout_tailSections {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9)
    (width : ℕ) (o : Qubits width) :
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let rest := (protocolPreparationCoinWidths lam C).sum
    let value (tape : Str) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference
      width tape (fun i => if i = o then 1 else 0)
    protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width o =
      (((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ * ((2 : ℝ)^rest)⁻¹ *
        ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ prep : Qubits rest,
          value (List.ofFn key++List.ofFn mask++List.ofFn prep) : ℝ) := by
  intro vertices rest value
  let ave (n : ℕ) := ((2 : ℝ)^n)⁻¹ * ∑ tape : Qubits n, value (List.ofFn tape)
  have hWidth : V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C = 4*vertices+vertices+rest :=
    protocolNativePreparationTailWidth_eq hFront hCoin lam C
  change (ave (V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C) : ℂ) = _
  exact congrArg Complex.ofReal ((congrArg ave hWidth).trans
    (protocolNativePreparationTailSections_average vertices rest value))

end QSampVerif.HNTest.NativeMeasurement
