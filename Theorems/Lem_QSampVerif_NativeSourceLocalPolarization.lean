import Theorems.Lem_QSampVerif_NativeSourceDefectPolarized
import Theorems.Lem_QSampVerif_NativeSourceFilteredDefect

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

/-- One phase-polarized physical source branch accepts the same raw
ciphertext reply and reconstructed label on both defect arms. -/
noncomputable def nativeFilteredPolarizedPair {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (label : Qubits 9) : Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
  ∑ r ∈ records, if label = preparationBits (oldSourceLabel S κ L first axes decode r) then
    let K := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r
    let J := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r
    let A := sourcePolarizedBranch K J z
    A * ρ * Aᴴ
  else 0

/-- Local polarization of a selected history gives its signed linear
source operation exactly, preserving the original packet filter. -/
theorem nativeSourceFilteredPair_localPolarization {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (pair : Fin 3) (label : Qubits 9) :
    nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair label =
      ∑ z : Fin 4, zPhase z • nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ label := by
  simp only [nativeSourceFilteredPair,nativeFilteredPolarizedPair,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hv : label = preparationBits (oldSourceLabel S κ L first axes decode r)
  · simp only [if_pos hv]
    exact operator_polarization _ _ ρ
  · simp only [if_neg hv,smul_zero,Finset.sum_const_zero]

/-- The selected phase term is positive on any positive incoming
operator, even in the presence of arbitrary spectator entanglement. -/
theorem nativeFilteredPolarizedPair_pos {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (hρ : ρ.PosSemidef) (label : Qubits 9) :
    (nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ label).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro r _
  split
  · exact hρ.mul_mul_conjTranspose_same _
  · exact Matrix.PosSemidef.zero

/-- On each physical record the phase-polarized matrix is the exact
native accepted ket, retaining the common normalized-marker slot. -/
theorem nativeDefectSide_physical_polarized_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) (pair : Fin 3) (z : Fin 4) :
    let lab := oldSourceLabel S κ L first axes decode r
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ
      compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let marker := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
    let left := (sourceDefectPair pair).1
    let right := (sourceDefectPair pair).2
    let flag : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩
    let circ := nativeSourcePolarizationCircuit (marker++sourceAlignAcceptedFlags flag (fun _ => left))
      (marker++sourceAlignAcceptedFlags flag (fun _ => right)) z
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode left r)
      (nativeDefectSideOperator S κ L first next anchor axes decode right r) z
    ∃ φ : QState (regularTagWidth n+1),
      runLayered circ (choiceFresh (zeroControlInput ψ)) = choiceFresh φ ∧
      ∀ v : RetainedBasis n,
        let x := (retainedLayoutBasis n).symm v
        x (retainedDefectWire n) = false →
        φ (controlCons false (Function.update x (retainedDefectWire n) true)) = (H *ᵥ input) v := by
  intro lab q ψ marker left right flag circ H
  obtain ⟨_,φ,hRun,hAct⟩ := nativeDefectSide_physical_polarized S κ L first next anchor axes decode r input pair z
  refine ⟨φ,hRun,?_⟩
  intro v x hx
  rw [hAct v hx]
  simp only [H,sourcePolarizedBranch,Matrix.smul_mulVec,Matrix.add_mulVec,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rfl

private theorem nativeWordChannel_complex_smul {n : ℕ} (g : Layered n) (z : ℂ)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) : nativeWordChannel g (z • ρ) = z • nativeWordChannel g ρ := by
  simp only [nativeWordChannel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.smul_mul,Matrix.mul_smul]

private theorem forgetRetainedLabel_complex_smul (n : ℕ) (z : ℂ) (ρ : RetainedLabelBlocks n) :
    forgetRetainedLabel n (z • ρ) = z • forgetRetainedLabel n ρ := by
  ext x y
  simp only [forgetRetainedLabel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.submatrix_apply,Pi.smul_apply,
    ← Finset.smul_sum,Matrix.smul_apply]

private theorem classicalReconstruction_complex_smul {n : ℕ} (axes : SourceAxisRequest)
    (z : ℂ) (ρ : RetainedDensity n) : classicalReconstruction axes (z • ρ) = z • classicalReconstruction axes ρ := by
  ext x y
  simp only [classicalReconstruction_apply,Matrix.smul_apply,nativeWordChannel_complex_smul]
  split <;> simp only [smul_zero]

private theorem measureRetainedLabel_complex_smul (n : ℕ) (axes : SourceAxisRequest) (z : ℂ) (ρ : RetainedDensity n) :
    measureRetainedLabel n axes (z • ρ) = z • measureRetainedLabel n axes ρ := by
  funext v
  change retainedAnswerBlock v (classicalReconstruction axes (z • ρ)) = z • retainedAnswerBlock v (classicalReconstruction axes ρ)
  rw [classicalReconstruction_complex_smul]
  unfold retainedAnswerBlock
  rw [show retainedReportDensity v (z • classicalReconstruction axes ρ) = z • retainedReportDensity v (classicalReconstruction axes ρ) from rfl,
    Matrix.mul_smul,Matrix.smul_mul]

private theorem defectOuterMap_complex_smul (n : ℕ) (axes : SourceAxisRequest) (i : Fin 19) (b : Bool) (z : ℂ)
    (ρ : RetainedDensity n) : defectOuterMap n axes i b (z • ρ) = z • defectOuterMap n axes i b ρ := by
  simp only [defectOuterMap,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,
    nativeWordChannel_complex_smul,← Finset.smul_sum,smul_comm ((1 / 2 : ℝ)^i.val) z _,measureRetainedLabel_complex_smul]

/-- The full local family may use old labels, reconstructed labels, or
forced-axis mixing and native twirl. Every such circuit uses the same
measured record on its two phase-polarized arms. -/
noncomputable def nativeSourceFilteredPolarizedFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (z : Fin 4) : RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let D := nativeFilteredPolarizedPair S κ L first next anchor axes decode (select (preparationQuestion 9 axes)) f.2 z ρ
    if f.1.2 then measureRetainedLabel n axes (forgetRetainedLabel n D) else D
  | some i =>
    let D := sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeFilteredPolarizedPair S κ L first next anchor (forcedSourceAxes i W)
        decode (select (forcedSourceQuestion i W)) f.2 z ρ))
    defectOuterMap n axes i f.1.2 D

private theorem nativeSourceFilteredPair_localPolarization_blocks {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (pair : Fin 3) :
    nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair =
      ∑ z : Fin 4, zPhase z • nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z ρ := by
  funext label
  simp only [Finset.sum_apply,Pi.smul_apply]
  exact nativeSourceFilteredPair_localPolarization S κ L first next anchor axes decode records ρ pair label

/-- Each of the 120 signed families expands into four positive native
phase terms before the next prover round, with unchanged public support. -/
theorem nativeSourceFilteredFamily_localPolarization {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) :
    nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ f =
      ∑ z : Fin 4, zPhase z • nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z := by
  have pairAct := fun a records pair => nativeSourceFilteredPair_localPolarization_blocks S κ L first next anchor a decode records ρ pair
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredFamily,nativeSourceFilteredPolarizedFamily,Bool.false_eq_true,if_false,if_true,
      pairAct,map_sum,forgetRetainedLabel_complex_smul,measureRetainedLabel_complex_smul]
  | some i =>
    let D (W : SourceAxisRequest) (z : Fin 4) := forgetRetainedLabel n
      (nativeFilteredPolarizedPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) pair z ρ)
    let E := defectOuterMap n axes i b
    have hAct : (sourceAxisMean (fun W => forgetRetainedLabel n
        (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) ρ pair))) =
          ∑ z : Fin 4, zPhase z • sourceAxisMean (fun W => D W z) := by
      simp only [sourceAxisMean,pairAct,map_sum,forgetRetainedLabel_complex_smul,D,Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp only [smul_comm ((Fintype.card SourceAxisRequest : ℝ)⁻¹) (zPhase z) _]
    change E (sourceAxisMean _) = ∑ z : Fin 4, zPhase z • E (sourceAxisMean (fun W => D W z))
    rw [hAct,map_sum]
    simp only [E,defectOuterMap_complex_smul]

/-- Physical local phase maps preserve complex linearity on the operator
input so successive phases can be expanded before taking a real trace. -/
theorem nativeSourceFilteredPolarizedFamily_complex_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (z : Fin 4) (c : ℂ) :
    nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select (c • ρ) f z =
      c • nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z := by
  have pairAct (a : SourceAxisRequest) (r : Finset (SourceRecord S κ L first)) (j : Fin 3) :
      nativeFilteredPolarizedPair S κ L first next anchor a decode r j z (c • ρ) =
        c • nativeFilteredPolarizedPair S κ L first next anchor a decode r j z ρ := by
    funext label
    simp only [nativeFilteredPolarizedPair,Pi.smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp only [Matrix.mul_smul,Matrix.smul_mul,smul_zero]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredPolarizedFamily,Bool.false_eq_true,if_false,if_true,pairAct,
      forgetRetainedLabel_complex_smul,measureRetainedLabel_complex_smul]
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily,pairAct,forgetRetainedLabel_complex_smul,sourceAxisMean,
      ← Finset.smul_sum,smul_comm ((Fintype.card SourceAxisRequest : ℝ)⁻¹) c _,defectOuterMap_complex_smul]

theorem nativeSourceFilteredFamilyMap_complex_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (c : ℂ) :
    nativeSourceFilteredFamilyMap S κ L first next anchor axes decode select f (c • ρ) =
      c • nativeSourceFilteredFamilyMap S κ L first next anchor axes decode select f ρ := by
  simp only [nativeSourceFilteredFamilyMap_apply,nativeSourceFilteredFamily_localPolarization,
    nativeSourceFilteredPolarizedFamily_complex_smul,Finset.smul_sum,smul_comm (zPhase _) c _]

/-- The outcome-forgotten residual is complex-linear before applying the
final real part, so it can act between locally polarized physical calls. -/
theorem nativeSourceFilteredResidualMap_complex_smul {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (c : ℂ) :
    nativeSourceFilteredResidualMap S κ L first next anchor axes reference select (c • ρ) =
      c • nativeSourceFilteredResidualMap S κ L first next anchor axes reference select ρ := by
  have hState (q : Question 9) : nativeSourceFilteredQuestion S κ L first next anchor q (select q) (c • ρ) =
      c • nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ := by
    simp only [nativeSourceFilteredQuestion,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  have hTwirl (i : Fin 19) (X : RetainedDensity n) : sourceTwirlTerm (nativeTwirlGenerator n) i.val (c • X) =
    c • sourceTwirlTerm (nativeTwirlGenerator n) i.val X := by
    simp only [nativeSourceTwirlTerm_eq,nativeWordChannel_complex_smul,← Finset.smul_sum,
      smul_comm ((1 / 2 : ℝ)^i.val) c _,smul_comm (1 / 2 : ℝ) c _,← smul_sub]
  simp only [nativeSourceFilteredResidualMap_apply,hState,sourceAxisMean,← Finset.smul_sum,
    smul_comm ((Fintype.card SourceAxisRequest : ℝ)⁻¹) c _,← smul_sub,hTwirl,← smul_add,
    measureRetainedLabel_complex_smul]

theorem nativeSourceFilteredPolarizedFamily_add {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ σ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) (z : Fin 4) :
    nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select (ρ+σ) f z =
      nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z +
        nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select σ f z := by
  have pairAct (a : SourceAxisRequest) (r : Finset (SourceRecord S κ L first)) (j : Fin 3) :
      nativeFilteredPolarizedPair S κ L first next anchor a decode r j z (ρ+σ) =
        nativeFilteredPolarizedPair S κ L first next anchor a decode r j z ρ +
          nativeFilteredPolarizedPair S κ L first next anchor a decode r j z σ := by
    funext label
    simp only [nativeFilteredPolarizedPair,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp only [Matrix.mul_add,Matrix.add_mul,zero_add]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b <;> simp only [nativeSourceFilteredPolarizedFamily,Bool.false_eq_true,if_false,if_true,pairAct,map_add]
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily,pairAct,map_add,sourceAxisMean,Finset.sum_add_distrib,smul_add]

end QSampVerif.HNTest.NativeLabel
