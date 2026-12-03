import Theorems.Lem_QSampVerif_NativeMarkedFamilyReadout
import Theorems.Lem_QSampVerif_NativeMarkedOperatorReplay
import Theorems.Lem_QSampVerif_RSPIndependentForcedAxes

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix Classical

/-- One physical common-record G/B cross term in the native quantum
coordinates before the selected reconstruction and second reply. -/
noncomputable def nativeMarkedRawCross {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) : RetainedDensity n :=
  let e := retainedLayoutBasis n
  let sides := sourceDefectPair pair
  let M := (nativeDefectSideOperator S κ L first next anchor axes decode sides.1 r).submatrix e id
  let N := (nativeDefectSideOperator S κ L first next anchor axes decode sides.2 r).submatrix e id
  M*ρ*Nᴴ

private theorem retained_cross_coordinates {A B C : Type*} [Fintype A] (e : C ≃ B)
    (M N : Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    (M*ρ*Nᴴ).submatrix e e = M.submatrix e id * ρ * (N.submatrix e id)ᴴ := by
  rw [Matrix.submatrix_mul _ _ e id e Function.bijective_id,
    Matrix.submatrix_mul M ρ e id id Function.bijective_id,Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]

/-- Both sides are the physical marker branch at the same original raw
encrypted response, even when their good/bad selections differ. -/
theorem nativeMarkedRawCross_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (ψ φ : QState n) :
    let lab := preparationBits (oldSourceLabel S κ L first axes decode r)
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let branch (good : Bool) (v : QState n) := MarkedKeepLayout.signedBranch next anchor (axes,lab) true good
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first q v r)
    nativeMarkedRawCross S κ L first next anchor axes decode r pair (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec (branch (sourceDefectPair pair).1 ψ) (star (branch (sourceDefectPair pair).2 φ)) := by
  intro lab q branch
  let e := retainedLayoutBasis n
  let leftOp := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r
  let rightOp := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r
  let X := Matrix.vecMulVec ψ (star φ)
  have h := signedBranch_crossTerm S κ L first next anchor axes decode
    (sourceDefectPair pair).1 (sourceDefectPair pair).2 r ψ φ
  have h' := congrArg (fun M : Matrix (RetainedBasis n) (RetainedBasis n) ℂ => M.submatrix e e) h
  change (Matrix.vecMulVec (branch (sourceDefectPair pair).1 ψ ∘ e.symm)
    (star (branch (sourceDefectPair pair).2 φ ∘ e.symm))).submatrix e e = (leftOp*X*rightOpᴴ).submatrix e e at h'
  rw [retained_cross_coordinates] at h'
  refine h'.symm.trans ?_
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,Function.comp_apply,Equiv.symm_apply_apply]

private theorem rawSide_zero_row {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (side : Bool)
    (r : SourceRecord S κ L first) (x : Qubits (regularTagWidth n)) (y : Qubits n)
    (j : Fin regularTagCount) (hx : x (cleanWire (n+1) regularTagCount j) = true) :
    nativeDefectSideOperator S κ L first next anchor axes decode side r (retainedLayoutBasis n x) y = 0 := by
  let K := nativeDefectSideOperator S κ L first next anchor axes decode side r
  let e := retainedLayoutBasis n
  let cad := canonicalPreparationProjector (Qubits n) axes (oldSourceLabel S κ L first axes decode r)
  let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9)
    first ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) (Pi.single y 1) r
  have hK : K *ᵥ Pi.single y 1 =
      if side then retainedLayoutState n (cad *ᵥ u) else retainedLayoutState n u - retainedLayoutState n (cad *ᵥ u) := by
    unfold K
    rw [nativeDefectSideOperator,← Matrix.mulVec_mulVec,retainedRecordOperator_mulVec]
    cases side <;>
      simp only [Bool.false_eq_true,if_false,if_true,Matrix.sub_mulVec,Matrix.one_mulVec,
        cad,u,retainedLayoutState_projector]
  rw [Matrix.mulVec_single_one] at hK
  have hG : retainedLayoutState n (cad *ᵥ u) (e x) = 0 := by
    change retainedSignedDataChart n (cad *ᵥ u) (e.symm (e x)) = 0
    rw [Equiv.symm_apply_apply]
    exact retainedSignedDataChart_clean _ x j hx
  have hR : retainedLayoutState n u (e x) = 0 := by
    change retainedSignedDataChart n u (e.symm (e x)) = 0
    rw [Equiv.symm_apply_apply]
    exact retainedSignedDataChart_clean _ x j hx
  change K.col y (e x) = 0
  rw [hK]
  cases side <;> simp only [Bool.false_eq_true,if_false,if_true,Pi.sub_apply,hG,hR,sub_self]

theorem nativeMarkedRawCross_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    RetainedCleanDensity (nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ) := by
  intro x y j h
  unfold nativeMarkedRawCross
  rcases h with hx | hy
  · have h0 (a : Qubits n) := rawSide_zero_row S κ L first next anchor axes decode (sourceDefectPair pair).1 r x a j hx
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,h0,zero_mul,Finset.sum_const_zero]
  · have h0 (a : Qubits n) := rawSide_zero_row S κ L first next anchor axes decode (sourceDefectPair pair).2 r y a j hy
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,h0,star_zero,mul_zero,
      Finset.sum_const_zero]

theorem nativeSourceFilteredPair_eq_markedRawCross {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair v =
      ∑ r ∈ records, if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        retainedLayoutMatrix (nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ) else 0 := by
  unfold nativeSourceFilteredPair
  apply Finset.sum_congr rfl
  intro r _
  split
  · rw [nativeMarkedRawCross,← retained_cross_coordinates]
    simp only [retainedLayoutMatrix,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  · rfl

theorem nativeSourceFilteredPair_forget_markedRawCross {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    forgetRetainedLabel n (nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair) =
      ∑ r ∈ records, nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ := by
  let X (r : SourceRecord S κ L first) := nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ
  let e := retainedLayoutBasis n
  change (∑ v : Qubits 9, nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair v).submatrix e e =
    ∑ r ∈ records, X r
  simp_rw [nativeSourceFilteredPair_eq_markedRawCross]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ext a b
  simp only [X,e,Matrix.sum_apply,Matrix.submatrix_apply,retainedLayoutMatrix,Equiv.symm_apply_apply]

/-- The exact marked-family readout on a selected original public
record. A forced family has its own independent eight-axis draw and
twirl tape. Its outer answer still uses the requested axes. -/
noncomputable def nativeMarkedFamilyRecordValue {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (f : SourceDefectFamily)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) : Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
  let read (U : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) :=
    let X := nativeMarkedRawCross S κ L first next anchor U decode r f.2 ρ
    let C := nativeMarkedContinuationWord n (.paired f) axes w false
    if markedReconstructsLabel (.paired f) then markedAnswerRead v (nativeWordChannel C X)
    else if v = preparationBits (oldSourceLabel S κ L first U decode r) then
      markedAnswerRead (fun _ => false) (nativeWordChannel C X) else 0
  match f.1.1 with
  | none => ∑ r ∈ select (preparationQuestion 9 axes), read axes r (fun _ => false)
  | some i => ((5 : ℝ)^8)⁻¹ • ∑ tags : Fin 8 → Axis,
      let U := independentForcedAxes i tags
      ∑ r ∈ select (preparationQuestion 9 U), (1 / 2 : ℝ)^19 • ∑ w : Qubits 19, read U r w

/-- Every coefficient-weighted algebraic family in the original
selected-record expansion is the exact readout of the native marked
experiment's two common-record sides. The auxiliary axes here have the
paper's exact law before dyadic implementation. -/
theorem nativeSourceFilteredFamily_eq_markedRecords {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (f : SourceDefectFamily)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ f v =
      nativeMarkedFamilyRecordValue S κ L first next anchor axes decode select f ρ v := by
  rcases f with ⟨⟨j,b⟩,p⟩
  cases j with
  | none =>
    let f : SourceDefectFamily := ((none,b),p)
    let records := select (preparationQuestion 9 axes)
    let X (r : SourceRecord S κ L first) := nativeMarkedRawCross S κ L first next anchor axes decode r p ρ
    have h (r : SourceRecord S κ L first) := nativeMarkedUnforced_read axes f rfl (fun _ => false) false
      (preparationBits (oldSourceLabel S κ L first axes decode r)) v (X r)
      (nativeMarkedRawCross_clean S κ L first next anchor axes decode r p ρ)
    cases b
    · change nativeSourceFilteredPair S κ L first next anchor axes decode records ρ p v = _
      rw [nativeSourceFilteredPair_eq_markedRawCross]
      apply Finset.sum_congr rfl
      intro r _
      exact (h r).symm
    · change measureRetainedLabel n axes
        (forgetRetainedLabel n (nativeSourceFilteredPair S κ L first next anchor axes decode records ρ p)) v = _
      rw [nativeSourceFilteredPair_forget_markedRawCross,map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro r _
      exact (h r).symm
  | some i =>
    let f : SourceDefectFamily := ((some i,b),p)
    let D (U : SourceAxisRequest) (r : SourceRecord S κ L first) :=
      nativeMarkedRawCross S κ L first next anchor U decode r p ρ
    let C := defectOuterMap n axes i b
    let Y (U : SourceAxisRequest) := ∑ r ∈ select (preparationQuestion 9 U), C (D U r) v
    have hInside (W : SourceAxisRequest) : forgetRetainedLabel n
        (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) ρ p) =
        ∑ r ∈ select (forcedSourceQuestion i W), D (forcedSourceAxes i W) r :=
      nativeSourceFilteredPair_forget_markedRawCross S κ L first next anchor (forcedSourceAxes i W) decode _ p ρ
    have hOuter :
        C (sourceAxisMean (fun W => ∑ r ∈ select (forcedSourceQuestion i W), D (forcedSourceAxes i W) r)) v =
          sourceAxisMean (fun W => Y (forcedSourceAxes i W)) := by
      simp only [sourceAxisMean,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,Y,forcedSourceQuestion]
    have hMarked (U : SourceAxisRequest) (r : SourceRecord S κ L first) :
        C (D U r) v = (1 / 2 : ℝ)^19 • (∑ w : Qubits 19, markedAnswerRead v
          (nativeWordChannel (nativeMarkedContinuationWord n (.paired f) axes w false) (D U r))) :=
      (nativeMarkedForced_read_average axes f i rfl v (D U r)).symm
    change C (sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) ρ p))) v = _
    simp_rw [hInside]
    rw [hOuter,sourceAxisMean_forced_eq_independent]
    simp only [Y,D,hMarked,nativeMarkedFamilyRecordValue,f,markedReconstructsLabel,Option.isSome_some,Bool.true_or,if_true]

end QSampVerif.HNTest.NativeLabel
