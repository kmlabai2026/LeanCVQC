import Theorems.Lem_QSampVerif_NativeSourceRawGoodOperator
import Theorems.Lem_QSampVerif_HNNativeDefectFamilies

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The retained response to a given question, keeping only a selected
set of its original first-response records. -/
noncomputable def nativeSourceFilteredQuestion {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    RetainedDensity n :=
  ∑ r ∈ records,
    let K := (retainedRecordOperator S κ L first next anchor q r).submatrix (retainedLayoutBasis n) id
    K * ρ * Kᴴ

/-- A selected physical branch assigns each source record its original
label. The good variant applies the exact preparation projector before
carrying the record into the remaining experiment. -/
noncomputable def nativeSourceFilteredLabels {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (records : Finset (SourceRecord S κ L first))
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) : RetainedLabelBlocks n :=
  fun v => ∑ r ∈ records,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let K := if good then nativeDefectSideOperator S κ L first next anchor axes decode true r
        else retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
      K * ρ * Kᴴ
    else 0

private theorem source_submatrix_sum {I A B C D : Type*}
    (records : Finset I) (term : I → Matrix A B ℂ) (f : C → A) (g : D → B) :
    (∑ r ∈ records, term r).submatrix f g = ∑ r ∈ records, (term r).submatrix f g := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.sum_apply]

private theorem submatrix_conjugation {A B C : Type*} [Fintype A] (K : Matrix B A ℂ) (ρ : Matrix A A ℂ)
    (f : C → B) : (K * ρ * Kᴴ).submatrix f f = K.submatrix f id * ρ * (K.submatrix f id)ᴴ := by
  rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
    Matrix.submatrix_mul K ρ f id id Function.bijective_id,Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]

private theorem nativeSourceFilteredLabels_forget {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (decode : RSPFirstDecoder) (good : Bool) (records : Finset (SourceRecord S κ L first))
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let K (r : SourceRecord S κ L first) :=
      if good then nativeDefectSideOperator S κ L first next anchor axes decode true r
      else retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
    forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor axes decode good records ρ) =
      ∑ r ∈ records, let M := (K r).submatrix (retainedLayoutBasis n) id; M*ρ*Mᴴ := by
  intro K
  let label (r : SourceRecord S κ L first) := preparationBits (oldSourceLabel S κ L first axes decode r)
  let e := retainedLayoutBasis n
  change ((∑ v : Qubits 9, ∑ r ∈ records, if v = label r then K r * ρ * (K r)ᴴ else 0)).submatrix e e = _
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,source_submatrix_sum,submatrix_conjugation]
  rfl

theorem nativeSourceFilteredReal_forget {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor axes decode false records ρ) =
      nativeSourceFilteredQuestion S κ L first next anchor (preparationQuestion 9 axes) records ρ :=
  nativeSourceFilteredLabels_forget S κ L first next anchor axes decode false records ρ

theorem nativeSourceFilteredGood_reconstructed {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true records ρ
    measureRetainedLabel n axes (forgetRetainedLabel n G) = G := by
  intro G
  unfold G
  rw [nativeSourceFilteredLabels_forget]
  simp only [if_true,map_sum]
  funext v
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  exact nativeSourceRawGood_reconstructed S κ L first next anchor axes decode r ρ v

theorem nativeSourceFilteredGood_twirlTerm_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (i : Fin 19)
    (hAxis : axes (sourceTwirlCoordinate i).2 = (sourceTwirlCoordinate i).1) :
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true records ρ
    sourceTwirlTerm (nativeTwirlGenerator n) i.val (forgetRetainedLabel n G) = 0 := by
  intro G
  unfold G
  rw [nativeSourceFilteredLabels_forget]
  simp only [if_true,map_sum]
  have h (r : SourceRecord S κ L first) := nativeSourceRawGood_twirlTerm_zero S κ L first next anchor axes decode r i ρ hAxis
  simp only [nativeSourceRawGoodOperator] at h
  simp only [h,Finset.sum_const_zero]

/-- The physical source defect splits before the complete original
public record is discarded. Each counterfactual question uses its own
set of records, so conditioning on a sent packet and raw reply is
allowed without conditioning on private encryption coins. -/
theorem nativeSourceFilteredDefect_decomposition {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let realRequest := preparationQuestion 9 axes
    let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false (select realRequest) ρ
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true (select realRequest) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W => state (forcedSourceQuestion i W))
    let projected (i : Fin 19) := sourceAxisMean (fun W =>
      forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor (forcedSourceAxes i W)
        decode true (select (forcedSourceQuestion i W)) ρ))
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl (state reference)) =
      ((R - G) - J (forgetRetainedLabel n (R - G)) + J (∑ i, T i (alternate i - projected i))) +
      J ((state realRequest - state reference) + ∑ i, T i (state reference - alternate i)) := by
  intro realRequest state R G alternate projected J T
  have hGood : J (forgetRetainedLabel n G) = G :=
    nativeSourceFilteredGood_reconstructed S κ L first next anchor axes decode (select realRequest) ρ
  have hReal : forgetRetainedLabel n R = state realRequest :=
    nativeSourceFilteredReal_forget S κ L first next anchor axes decode (select realRequest) ρ
  have hProjected (i : Fin 19) : T i (projected i) = 0 := by
    unfold T projected sourceAxisMean
    simp only [map_smul,map_sum]
    have h (W : SourceAxisRequest) := nativeSourceFilteredGood_twirlTerm_zero S κ L first next anchor (forcedSourceAxes i W)
      decode (select (forcedSourceQuestion i W)) ρ i (Function.update_self _ _ _)
    dsimp only at h
    simp only [h,Finset.sum_const_zero,smul_zero]
  have h := source_defect_decomposition_at (forgetRetainedLabel n) J T R G (state reference) _
    alternate projected hGood (nativeSourceTwirl_telescopes (state reference)) hProjected
  rw [hReal] at h
  exact h

/-- One signed source contribution, retaining the same original
first-response record and the same decoded answer on both sides. -/
noncomputable def nativeSourceFilteredPair {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (pair : Fin 3) : RetainedLabelBlocks n :=
  fun v => ∑ r ∈ records,
    if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
      let M := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r
      let N := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r
      M * ρ * Nᴴ
    else 0

theorem nativeSourceFilteredPair_sum {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false records ρ
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true records ρ
    R - G = ∑ pair : Fin 3, nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair := by
  intro R G
  funext v
  simp only [R,G,nativeSourceFilteredLabels,nativeSourceFilteredPair,Pi.sub_apply,Finset.sum_apply,
    Fin.sum_univ_three,Bool.false_eq_true,if_false,if_true,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split
  · let K := retainedRecordOperator S κ L first next anchor (preparationQuestion 9 axes) r
    let G := nativeDefectSideOperator S κ L first next anchor axes decode true r
    let D := nativeDefectSideOperator S κ L first next anchor axes decode false r
    have h : K = G + D := by
      simp only [K,G,D,nativeDefectSideOperator,if_true,Bool.false_eq_true,if_false,Matrix.sub_mul,
        Matrix.one_mul,add_sub_cancel]
    change K*ρ*Kᴴ - G*ρ*Gᴴ = G*ρ*Dᴴ + D*ρ*Gᴴ + D*ρ*Dᴴ
    rw [h]
    simp only [Matrix.conjTranspose_add,Matrix.add_mul,Matrix.mul_add]
    abel
  · simp

/-- The paper's family at one exact public-record event, including its
forced-question mixture. Each auxiliary question is filtered using its
own encrypted public transcript and raw response. -/
noncomputable def nativeSourceFilteredFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (f : SourceDefectFamily) : RetainedLabelBlocks n :=
  match f.1.1 with
  | none =>
    let D := nativeSourceFilteredPair S κ L first next anchor axes decode (select (preparationQuestion 9 axes)) ρ f.2
    if f.1.2 then measureRetainedLabel n axes (forgetRetainedLabel n D) else D
  | some i =>
    let D := sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W)
        decode (select (forcedSourceQuestion i W)) ρ f.2))
    defectOuterMap n axes i f.1.2 D

private theorem sum_nativeSourceFilteredFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let request := preparationQuestion 9 axes
    let J := measureRetainedLabel n axes
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false (select request) ρ
    let G := nativeSourceFilteredLabels S κ L first next anchor axes decode true (select request) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W =>
      nativeSourceFilteredQuestion S κ L first next anchor (forcedSourceQuestion i W) (select (forcedSourceQuestion i W)) ρ)
    let projected (i : Fin 19) := sourceAxisMean (fun W =>
      forgetRetainedLabel n (nativeSourceFilteredLabels S κ L first next anchor (forcedSourceAxes i W)
        decode true (select (forcedSourceQuestion i W)) ρ))
    (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFilteredFamily S κ L first next
      anchor axes decode select ρ f) = (R-G)-J (forgetRetainedLabel n (R-G)) +
        J (∑ i, sourceTwirlTerm (nativeTwirlGenerator n) i.val (alternate i - projected i)) := by
  intro request J R G alternate projected
  simp only [Fintype.sum_prod_type,Fintype.sum_option]
  congr 1
  · rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient,Option.isSome_none,Bool.false_eq_true,if_true,if_false,mul_one,
      neg_one_smul,one_smul,nativeSourceFilteredFamily]
    let B (p : Fin 3) := nativeSourceFilteredPair S κ L first next anchor axes decode (select request) ρ p
    have hB : (∑ p, B p) = R-G :=
      (nativeSourceFilteredPair_sum S κ L first next anchor axes decode (select request) ρ).symm
    change (∑ p, -J (forgetRetainedLabel n (B p))) + ∑ p, B p = _
    rw [Finset.sum_neg_distrib,← map_sum,← map_sum,hB]
    abel
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [sourceDefectCoefficient,Option.isSome_some,Bool.false_eq_true,if_true,if_false,neg_one_mul,
      one_mul,nativeSourceFilteredFamily]
    let B (p : Fin 3) := sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W)
        decode (select (forcedSourceQuestion i W)) ρ p))
    let C (b : Bool) := defectOuterMap n axes i b
    let D := alternate i - projected i
    have hB : (∑ p, B p) = D := by
      unfold B D alternate projected sourceAxisMean
      rw [← Finset.smul_sum,Finset.sum_comm,← smul_sub,← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro W _
      rw [← map_sum,← nativeSourceFilteredPair_sum, map_sub,nativeSourceFilteredReal_forget]
      rfl
    let E (b : Bool) := ((1 / 2 : ℝ)^i.val) •
      ∑ coins : Qubits i.val, nativeWordChannel (nativeTwirlOuterWord n i b coins) D
    have hC (b : Bool) : C b D = J (E b) := by
      simp only [C,defectOuterMap,J,E,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply]
    change ((∑ p, (-(1 / 2 : ℝ)) • C true (B p)) + ∑ p, (1 / 2 : ℝ) • C false (B p)) = _
    calc
      _ = (-(1 / 2 : ℝ)) • C true D + (1 / 2 : ℝ) • C false D := by
        simp only [← Finset.smul_sum,← map_sum,hB]
      _ = (1 / 2 : ℝ) • (C false D - C true D) := by module
      _ = J ((1 / 2 : ℝ) • (E false - E true)) := by
        rw [J.map_smul,J.map_sub,← hC false,← hC true]
      _ = _ := (congrArg J (nativeSourceTwirlTerm_eq n i D)).symm

/-- The source instrument on any fixed selection of actual public
records has the exact 120-family expansion and its hiding residual. -/
theorem nativeSourceFilteredDefect_120 {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (reference : Question 9)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let request := preparationQuestion 9 axes
    let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let R := nativeSourceFilteredLabels S κ L first next anchor axes decode false (select request) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W => state (forcedSourceQuestion i W))
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    R - J (nativeDephaseTwirl (state reference)) =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFilteredFamily S κ L first next
        anchor axes decode select ρ f) +
      J ((state request - state reference) + ∑ i, T i (state reference - alternate i)) := by
  intro request state R alternate J T
  have h := nativeSourceFilteredDefect_decomposition S κ L first next anchor axes decode reference select ρ
  have hsum := sum_nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ
  exact h.trans (congrArg (fun D => D + J ((state request - state reference) + ∑ i,
    T i (state reference - alternate i))) hsum.symm)

private theorem nativeSourceRawQuestion_zero_row {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9) (r : SourceRecord S κ L first)
    (x : Qubits (regularTagWidth n)) (y : Qubits n) (j : Fin regularTagCount)
    (hx : x (NativeFiniteChoice.cleanWire (n+1) regularTagCount j) = true) :
    retainedRecordOperator S κ L first next anchor q r (retainedLayoutBasis n x) y = 0 := by
  have h := retainedRecordOperator_mulVec S κ L first next anchor q r (Pi.single y 1)
  rw [Matrix.mulVec_single_one] at h
  change (retainedRecordOperator S κ L first next anchor q r).col y (retainedLayoutBasis n x) = 0
  rw [h]
  let ψ := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9)
    first (q.fixedCode (Question.frameWidth 9)) (Pi.single y 1) r
  change retainedSignedDataChart n ψ ((retainedLayoutBasis n).symm (retainedLayoutBasis n x)) = 0
  rw [Equiv.symm_apply_apply]
  exact retainedSignedDataChart_clean _ x j hx

/-- The record-selected original quantum response starts in the clean
native layout used by the virtual ideal preparation. -/
theorem nativeSourceFilteredQuestion_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (q : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    RetainedCleanDensity (nativeSourceFilteredQuestion S κ L first next anchor q records ρ) := by
  intro x y j h
  unfold nativeSourceFilteredQuestion
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  rcases h with hx | hy
  · have h0 (a : Qubits n) := nativeSourceRawQuestion_zero_row S κ L first next anchor q r x a j hx
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,h0,zero_mul,Finset.sum_const_zero]
  · have h0 (a : Qubits n) := nativeSourceRawQuestion_zero_row S κ L first next anchor q r y a j hy
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,h0,star_zero,mul_zero,
      Finset.sum_const_zero]

/-- The actual ideal-call Kraus operators reproduce the filtered
reference response followed by the twirl and reconstructed answer. The
first record is selected before the independent private twirl. -/
theorem nativeSourceFilteredIdeal_eq {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (records : Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    let state := nativeSourceFilteredQuestion S κ L first next anchor reference records ρ
    let J := measureRetainedLabel n axes
    (∑ c : IdealTwirlCoins, ∑ r ∈ records,
      let K := nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r)
      K*ρ*Kᴴ) = J (nativeDephaseTwirl state) v := by
  intro state J
  let K (r : records) := retainedRecordOperator S κ L first next anchor reference r.val
  let U (c : IdealTwirlCoins) := retainedWordOperator (nativeIdealTwirlWord n c)
  let P (a : Qubits 9) := sourceExtractionProjector axes a (RetainedMemory n)
  let w : ℂ := ↑(Real.sqrt ((1 / 2 : ℝ)^19))
  have hGram : star w * w = ((1 / 2 : ℝ)^19 : ℝ) := by
    unfold w
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  have hL : retainedLayoutMatrix state = krausApply K ρ := by
    unfold state nativeSourceFilteredQuestion retainedLayoutMatrix krausApply
    simp only [source_submatrix_sum]
    let f (r : SourceRecord S κ L first) :=
      retainedRecordOperator S κ L first next anchor reference r * ρ *
        (retainedRecordOperator S κ L first next anchor reference r)ᴴ
    change _ = ∑ r : records, f r.val
    rw [Finset.sum_coe_sort records f]
    apply Finset.sum_congr rfl
    intro r _
    unfold f
    rw [← submatrix_conjugation]
    simp only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  calc
    _ = krausApply (projectedTwirlOperator w P U K v) ρ := by
      unfold krausApply
      rw [Fintype.sum_prod_type (fun z : IdealTwirlCoins × records =>
        projectedTwirlOperator w P U K v z * ρ * (projectedTwirlOperator w P U K v z)ᴴ)]
      apply Finset.sum_congr rfl
      intro c _
      let f (r : SourceRecord S κ L first) :=
        nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r) * ρ *
          (nativeIdealBranchOperator S κ L first next anchor axes reference v (c,r))ᴴ
      change (∑ r ∈ records, f r) = (∑ r : records, f r.val)
      exact (Finset.sum_coe_sort records f).symm
    _ = P v * dephaseDepolarizedSource (retainedLayoutMatrix state) * P v := by
      rw [projectedTwirlOperator_apply w P U K (fun a => sourceExtractionProjector_hermitian axes a _) v ρ,
        hGram, ← hL]
      have hMean := retainedIdealTwirlWord_average state
      exact congrArg (fun X => P v * X * P v) hMean
    _ = _ := (measureRetainedLabel_ideal_branch axes v state
      (nativeSourceFilteredQuestion_clean S κ L first next anchor reference records ρ)).symm

end QSampVerif.HNTest.NativeLabel
