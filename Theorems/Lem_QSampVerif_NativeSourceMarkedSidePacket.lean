import Theorems.Lem_QSampVerif_NativeSourceMarkedPairPaths
import Theorems.Lem_QSampVerif_NativeSourcePolarizedMeasured
import Theorems.Lem_QSampVerif_NativeSourceFixedDensityAdvice

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

theorem nativeSourceKetDensity_single {n k : ℕ} (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    nativeSourceKetDensity n k (Finsupp.single (history,ψ) 1) =
      Finsupp.single history (Matrix.vecMulVec ψ (star ψ)) := by
  simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]

private noncomputable def nativeResetMarkedReportMap {n : ℕ} (label : Qubits 9) :
    QState (regularTagWidth n) →ₗ[ℂ] QState (regularTagWidth n) where
  toFun := resetMarkedReport label
  map_add' x y := by
    funext q
    by_cases h : q ∘ (retainedLabelLayout n).report = (fun _ => false) <;> simp [resetMarkedReport, reportSlice, h]
  map_smul' a x := by
    funext q
    by_cases h : q ∘ (retainedLabelLayout n).report = (fun _ => false) <;> simp [resetMarkedReport, reportSlice, h]

/-- The physical positive side of a selected marked record. It uses
the original G/B projection, continuation, reconstructed label and
exact encrypted first response. -/
noncomputable def nativeSourceMarkedSideRecordOp {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right : Bool) (axes : SourceAxisRequest) (r : SourceRecord S κ L first)
    (twirl : Qubits 19) (label : Qubits 9) : Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ :=
  let s := sourceDefectPair f.2
  let good := if right then s.2 else s.1
  let G := (nativeDefectSideOperator S κ L first next c.anchor axes c.decode good r).submatrix (retainedLayoutBasis n) id
  let C := nativeCircuitLinear (nativeMarkedContinuationWord n (.paired f) c.axes twirl false)
  ((nativeResetMarkedReportMap label).comp (C.comp G.mulVecLin)).toMatrix'

theorem nativeSourceMarkedSideRecordOp_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right : Bool) (axes : SourceAxisRequest) (r : SourceRecord S κ L first)
    (twirl : Qubits 19) (label : Qubits 9) (ψ : QState n) :
    let pair := nativeSourceMarkedPairKet S κ L first next c f axes r ψ ψ
    let C := nativeMarkedContinuationWord n (.paired f) c.axes twirl false
    nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ =
      (if right then retainedRecordedKet label (runLayered C pair.2) ∘ retainedLayoutBasis n
        else retainedRecordedKet label (runLayered C pair.1) ∘ retainedLayoutBasis n) := by
  intro pair C
  let s := sourceDefectPair f.2
  let K (b : Bool) := nativeDefectSideOperator S κ L first next c.anchor axes c.decode b r
  let v (b : Bool) := MarkedKeepLayout.signedBranch next c.anchor
    (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r)) true b
    (compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r)
  have hV (b : Bool) : K b *ᵥ ψ = v b ∘ (retainedLayoutBasis n).symm :=
    (signedBranch_eq_nativeDefectSide S κ L first next c.anchor axes c.decode b r ψ).symm
  have hG (b : Bool) : (K b).submatrix (retainedLayoutBasis n) id *ᵥ ψ = v b := by
    have ha : (K b).submatrix (retainedLayoutBasis n) id *ᵥ ψ = (K b *ᵥ ψ) ∘ retainedLayoutBasis n := by
      funext x
      rfl
    rw [ha,hV]
    funext x
    exact congrArg (v b) ((retainedLayoutBasis n).symm_apply_apply x)
  simp only [nativeSourceMarkedSideRecordOp, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix',
    LinearMap.comp_apply, Matrix.mulVecLin_apply, nativeCircuitLinear_apply]
  change resetMarkedReport label (runLayered C ((K (if right then s.2 else s.1)).submatrix (retainedLayoutBasis n) id *ᵥ ψ)) = _
  rw [hG]
  cases right <;> simp only [Bool.false_eq_true, if_true, if_false, retainedRecordedKet_chart]
  all_goals rfl

attribute [local irreducible] nativeSourceMarkedSideRecordOp nativeSourceMarkedPairKet
  nativeMarkedContinuationWord nativeSourcePublicSelection independentForcedAxes nativeSourceMarkedPairPacketPaths

private noncomputable def markedSideSandwich {A B : Type*} [Fintype A]
    (K : Matrix B A ℂ) : Matrix A A ℂ →ₗ[ℝ] Matrix B B ℂ where
  toFun ρ := K * ρ * Kᴴ
  map_add' x y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' r x := by simp only [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

private noncomputable def markedSideRecordDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (r : NativeSourcePublicRecord) (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :
    Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  if markedReconstructsLabel (.paired f) then
    markedSideSandwich (nativeSourceMarkedSideRecordOp S κ L first next c f right axes s twirl r.2.2)
  else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
    markedSideSandwich (nativeSourceMarkedSideRecordOp S κ L first next c f right axes s twirl (fun _ => false))
  else 0

/-- The positive side on a definite public packet keeps all compatible
original raw refinements. Its exact classical weights describe the
auxiliary native setting and phase sampling. -/
noncomputable def nativeSourceMarkedSidePacketDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (r : NativeSourcePublicRecord) : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ]
      Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  nativeSourceMarkedRecordFold f.1.1 c.axes
    (fun axes => nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 axes))
    (markedSideRecordDensity S κ L first next c f right r)

/-- The positive marked response either uses the inherited settings or
draws its own auxiliary axes and twirl before reading the same report. -/
abbrev NativeSourceMarkedSideKrausIndex {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) :=
  SourceRecord S κ L first ⊕ ((Fin 8 → Axis) × (SourceRecord S κ L first × Qubits 19))

private noncomputable def markedSidePacketOp {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool) (r : NativeSourcePublicRecord)
    (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) :
    Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ :=
  let select := nativeSourcePublicSelection S κ L first (r.1,r.2.1)
  if s ∈ select (preparationQuestion 9 axes) then
    if markedReconstructsLabel (.paired f) then nativeSourceMarkedSideRecordOp S κ L first next c f right axes s twirl r.2.2
    else if r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s) then
      nativeSourceMarkedSideRecordOp S κ L first next c f right axes s twirl (fun _ => false)
    else 0
  else 0

private noncomputable def markedRecordKraus {A B R : Type*} (force : Option (Fin 19)) (axes : SourceAxisRequest)
    (op : SourceAxisRequest → R → Qubits 19 → Matrix B A ℂ) :
    (R ⊕ ((Fin 8 → Axis) × (R × Qubits 19))) → Matrix B A ℂ :=
  match force with
  | none => Sum.elim (fun s => op axes s (fun _ => false)) (fun _ => 0)
  | some i => Sum.elim (fun _ => 0) (fun t =>
      (Real.sqrt (((5 : ℝ)^8)⁻¹ * (1 / 2 : ℝ)^19) : ℂ) • op (independentForcedAxes i t.1) t.2.1 t.2.2)

noncomputable def nativeSourceMarkedSidePacketKraus {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool) (r : NativeSourcePublicRecord) :
    NativeSourceMarkedSideKrausIndex S κ L first → Matrix (Qubits (regularTagWidth n)) (Qubits n) ℂ :=
  markedRecordKraus f.1.1 c.axes (markedSidePacketOp S κ L first next c f right r)

private theorem markedCrossWeight {A B : Type*} [Fintype A] (w : ℝ) (hw : 0 ≤ w)
    (left right : Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    ((Real.sqrt w : ℂ) • left) * ρ * ((Real.sqrt w : ℂ) • right)ᴴ = w • (left * ρ * rightᴴ) := by
  have hc : (Real.sqrt w : ℂ) * star (Real.sqrt w : ℂ) = (w : ℂ) := by
    rw [show star (Real.sqrt w : ℂ) = (Real.sqrt w : ℂ) by simp,
      ← Complex.ofReal_mul,Real.mul_self_sqrt hw]
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hc]
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

private theorem selectedForcedKrausSum {A B X R T : Type*} [Fintype A] [Fintype X] [Fintype R] [DecidableEq R] [Fintype T]
    (select : X → Finset R) (left right : X → R → T → Matrix B A ℂ) (value : X → R → T → Matrix B B ℂ)
    (ρ : Matrix A A ℂ) (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hOp : ∀ x s z, left x s z * ρ * (right x s z)ᴴ = if s ∈ select x then value x s z else 0) :
    a • (∑ x, ∑ s ∈ select x, t • ∑ z, value x s z) = ∑ w : X × (R × T),
      ((Real.sqrt (a*t) : ℂ) • left w.1 w.2.1 w.2.2) * ρ * ((Real.sqrt (a*t) : ℂ) • right w.1 w.2.1 w.2.2)ᴴ := by
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  have hFilter (g : R → Matrix B B ℂ) : (∑ s ∈ select x, g s) =
      ∑ s, if s ∈ select x then g s else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hFilter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ∈ select x
  · simp only [if_pos hs, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [markedCrossWeight _ (mul_nonneg ha ht), hOp, if_pos hs, smul_smul]
  · rw [if_neg hs]
    symm
    apply Finset.sum_eq_zero
    intro z _
    rw [markedCrossWeight _ (mul_nonneg ha ht), hOp, if_neg hs, smul_zero]

private theorem markedRecordFoldKraus {A B R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (force : Option (Fin 19)) (axes : SourceAxisRequest) (select : SourceAxisRequest → Finset R)
    (left right : SourceAxisRequest → R → Qubits 19 → Matrix B A ℂ)
    (value : SourceAxisRequest → R → Qubits 19 → Matrix B B ℂ) (ρ : Matrix A A ℂ)
    (hOp : ∀ u s t, left u s t * ρ * (right u s t)ᴴ = if s ∈ select u then value u s t else 0) :
    nativeSourceMarkedRecordFold force axes select value =
      ∑ i, markedRecordKraus force axes left i * ρ * (markedRecordKraus force axes right i)ᴴ := by
  cases force with
  | none =>
    simp only [nativeSourceMarkedRecordFold,markedRecordKraus,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,Finset.sum_const_zero,add_zero,hOp,← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  | some i =>
    have h := selectedForcedKrausSum (fun tags => select (independentForcedAxes i tags))
      (fun tags => left (independentForcedAxes i tags)) (fun tags => right (independentForcedAxes i tags))
      (fun tags => value (independentForcedAxes i tags))
      ρ ((5:ℝ)^8)⁻¹ ((1/2:ℝ)^19) (by positivity) (by positivity)
      (fun tags => hOp (independentForcedAxes i tags))
    simpa only [nativeSourceMarkedRecordFold,markedRecordKraus,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,Finset.sum_const_zero,zero_add] using h

/-- The exact raw refinements of the positive marked packet give
rectangular physical Kraus matrices on any incoming density. -/
theorem nativeSourceMarkedSidePacketDensity_kraus {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool) (r : NativeSourcePublicRecord)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    nativeSourceMarkedSidePacketDensity S κ L first next c f right r ρ =
      krausApply (nativeSourceMarkedSidePacketKraus S κ L first next c f right r) ρ := by
  let select (u : SourceAxisRequest) := nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 u)
  let op := markedSidePacketOp S κ L first next c f right r
  let branch := markedSideRecordDensity S κ L first next c f right r
  let eval : (Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) →ₗ[ℝ]
      Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ := LinearMap.applyₗ ρ
  change eval (nativeSourceMarkedRecordFold f.1.1 c.axes select branch) = krausApply (markedRecordKraus f.1.1 c.axes op) ρ
  rw [nativeSourceMarkedRecordFold_map]
  unfold krausApply
  apply markedRecordFoldKraus
  intro axes s twirl
  change op axes s twirl * ρ * (op axes s twirl)ᴴ = if s ∈ select axes then branch axes s twirl ρ else 0
  unfold op markedSidePacketOp branch markedSideRecordDensity select
  by_cases hp : s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 axes)
  · simp only [if_pos hp]
    by_cases ht : markedReconstructsLabel (.paired f)
    · simp only [if_pos ht]
      rfl
    · simp only [if_neg ht]
      by_cases hv : r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s)
      · simp only [if_pos hv]
        rfl
      · simp only [if_neg hv, Matrix.zero_mul, LinearMap.zero_apply]
  · simp only [if_neg hp, Matrix.zero_mul]

theorem nativeSourceMarkedSidePacketDensity_eq {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    nativeSourceKetDensity n (k+1) (nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ ψ)) =
      Finsupp.single (h++[r])
        (nativeSourceMarkedSidePacketDensity S κ L first next c f right r (Matrix.vecMulVec ψ (star ψ))) := by
  let read := (nativeSourceKetDensity n (k+1)).comp (nativeSourcePairedSide n (k+1) right)
  let emit := Finsupp.lsingle (R := ℝ) (M := Matrix (Qubits (nativeSourceWidth n (k+1)))
    (Qubits (nativeSourceWidth n (k+1))) ℂ) (h++[r])
  have hRead (axes : SourceAxisRequest) (s : SourceRecord S κ L first) (twirl : Qubits 19) (label : Qubits 9) :
      let pair := nativeSourceMarkedPairKet S κ L first next c f axes s ψ ψ
      let W := nativeMarkedContinuationWord (nativeSourceWidth n k) (.paired f) c.axes twirl false
      read (Finsupp.single (h++[r],(retainedRecordedKet label (runLayered W pair.1) ∘ retainedLayoutBasis _,
        retainedRecordedKet label (runLayered W pair.2) ∘ retainedLayoutBasis _)) 1) =
      emit (markedSideSandwich (nativeSourceMarkedSideRecordOp S κ L first next c f right axes s twirl label)
        (Matrix.vecMulVec ψ (star ψ))) := by
    intro pair W
    rw [show read = _ from rfl, LinearMap.comp_apply, nativeSourcePairedSide_single (n := n) (k := k+1),
      nativeSourceKetDensity_single (n := n) (k := k+1)]
    simp only [emit,Finsupp.lsingle_apply,markedSideSandwich,
      LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
    rw [nativeSourceMarkedSideRecordOp_apply]
  let eval : (Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ →ₗ[ℝ]
      Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ) →ₗ[ℝ]
      NativeSourcePublicState n (k+1) :=
    emit.comp (LinearMap.applyₗ (Matrix.vecMulVec ψ (star ψ)))
  change read _ = eval (nativeSourceMarkedSidePacketDensity S κ L first next c f right r)
  rw [nativeSourceMarkedPairPacketPaths_fold_exact,nativeSourceMarkedSidePacketDensity,nativeSourceMarkedRecordFold_map]
  apply congrArg (nativeSourceMarkedRecordFold f.1.1 c.axes
    (fun axes => nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 axes)))
  funext axes s twirl
  by_cases ht : markedReconstructsLabel (.paired f)
  · simp only [markedSideRecordDensity, if_pos ht]
    exact hRead axes s twirl r.2.2
  · by_cases hv : r.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode s)
    · simp only [markedSideRecordDensity, if_neg ht, if_pos hv]
      exact hRead axes s twirl (fun _ => false)
    · simp only [markedSideRecordDensity, if_neg ht, if_neg hv, map_zero]

/-- At the literal grouped marked packet, the two positive Kraus
families use the same encrypted record, reconstructed label and raw
refinement. Applying them to the two sides gives the original signed
physical packet before its reserved second reply. -/
theorem nativeSourceMarkedPairPacketPaths_cross {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (f : SourceDefectFamily) (h : List NativeSourcePublicRecord) (r : NativeSourcePublicRecord)
    (ψ φ : QState (nativeSourceWidth n k)) :
    let X := Matrix.vecMulVec ψ (star φ)
    let left := nativeSourceMarkedSidePacketKraus S κ L first next c f false r
    let right := nativeSourceMarkedSidePacketKraus S κ L first next c f true r
    nativeSourcePairedDensity n (k+1) (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
      Finsupp.single (h++[r]) (∑ i, left i * X * (right i)ᴴ) := by
  intro X left right
  let read := nativeSourcePairedDensity n (k+1)
  let emit := Finsupp.lsingle (R := ℝ) (M := Matrix (Qubits (nativeSourceWidth n (k+1)))
    (Qubits (nativeSourceWidth n (k+1))) ℂ) (h++[r])
  let op₀ := markedSidePacketOp S κ L first next c f false r
  let op₁ := markedSidePacketOp S κ L first next c f true r
  let select (a : SourceAxisRequest) := nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 a)
  let term (a : SourceAxisRequest) (s : SourceRecord S κ L first) (t : Qubits 19) (v : Qubits 9) :=
    nativeSourceMarkedSideRecordOp S κ L first next c f false a s t v * X *
      (nativeSourceMarkedSideRecordOp S κ L first next c f true a s t v)ᴴ
  let value (a : SourceAxisRequest) (s : SourceRecord S κ L first) (t : Qubits 19) :=
    if markedReconstructsLabel (.paired f) then term a s t r.2.2
    else if r.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode s) then
      term a s t (fun _ => false) else 0
  have hOp (a : SourceAxisRequest) (s : SourceRecord S κ L first) (t : Qubits 19) :
      op₀ a s t * X * (op₁ a s t)ᴴ = if s ∈ select a then value a s t else 0 := by
    by_cases hs : s ∈ select a
    · change s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 a) at hs
      by_cases ht : markedReconstructsLabel (.paired f)
      · simp only [op₀,op₁,markedSidePacketOp,select,value,if_pos hs,if_pos ht,term]
      · by_cases hv : r.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode s)
        · simp only [op₀,op₁,markedSidePacketOp,select,value,if_pos hs,if_neg ht,if_pos hv,term]
        · simp only [op₀,op₁,markedSidePacketOp,select,value,if_pos hs,if_neg ht,if_neg hv,Matrix.zero_mul]
    · change s ∉ nativeSourcePublicSelection S κ L first (r.1,r.2.1) (preparationQuestion 9 a) at hs
      simp only [op₀,op₁,markedSidePacketOp,select,if_neg hs,Matrix.zero_mul]
  have hFold := markedRecordFoldKraus f.1.1 c.axes select op₀ op₁ value X hOp
  change read (nativeSourceMarkedPairPacketPaths k S κ L first next c f h r ψ φ) =
    emit (∑ i, markedRecordKraus f.1.1 c.axes op₀ i * X * (markedRecordKraus f.1.1 c.axes op₁ i)ᴴ)
  rw [← hFold,nativeSourceMarkedPairPacketPaths_fold_exact,nativeSourceMarkedRecordFold_map]
  apply congrArg (nativeSourceMarkedRecordFold f.1.1 c.axes select)
  funext a s t
  have hRead (v : Qubits 9) :
      let pair := nativeSourceMarkedPairKet S κ L first next c f a s ψ φ
      let W := nativeMarkedContinuationWord (nativeSourceWidth n k) (.paired f) c.axes t false
      read (Finsupp.single (h++[r],(retainedRecordedKet v (runLayered W pair.1) ∘ retainedLayoutBasis _,
        retainedRecordedKet v (runLayered W pair.2) ∘ retainedLayoutBasis _)) 1) = emit (term a s t v) := by
    intro pair W
    simp only [read,nativeSourcePairedDensity,Finsupp.linearCombination_single,one_smul,
      emit,Finsupp.lsingle_apply,term,X,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
    rw [nativeSourceMarkedSideRecordOp_apply,nativeSourceMarkedSideRecordOp_apply]
    simp only [Bool.false_eq_true,if_false,if_true,pair,W,nativeSourceMarkedPairKet]
  by_cases ht : markedReconstructsLabel (.paired f)
  · simp only [value,if_pos ht]
    exact hRead r.2.2
  · by_cases hv : r.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode s)
    · simp only [value,if_neg ht,if_pos hv]
      exact hRead (fun _ => false)
    · simp only [value,if_neg ht,if_neg hv,map_zero]


end QSampVerif.HNTest.NativeLabel
