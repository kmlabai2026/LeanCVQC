import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedPolarization

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 13500

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev Copies (p : List MBQCCopyPlan) := Fin p.length
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : Copies p, Fin p[i].shape.rows
private abbrev Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- Each arm has nonzero original terminal clear product on the
admitted decoded row retained for the paired polarization. -/
def pairedClearPass (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Copies p, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (l b : ℕ → Bool) (η : S → ℂ)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) : Prop :=
  r.decodedClear hCols l u η d ≠ 0 ∧ r.decodedClear hCols b v η d ≠ 0

/-- The exact operator on a copy product and a common raw ciphertext
density, including the original accepted observer and the fixed
nonzero-clear predicate of the two source arms. -/
def recordedTensorRead {A J O Q : Type*} [Fintype A]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (copies : J ≃ Copies p) (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) :
    let B := ∀ i : J, r.RecordedCopyBasis (copies i)
    Matrix B B ℂ →ₗ[ℂ] (Matrix (Qubits P.n × Q) (Qubits P.n × Q) ℂ →ₗ[ℂ] (O → ℂ)) :=
  let _ : DecidablePred keep := Classical.decPred _
  graphRecordedGaugedBilinear selected (fun (d : {d // keep d}) x i =>
    (r.decodedCopies d.val (copies i),fun a => x ⟨copies i,a⟩)) cipher observe

/-- The literal paired graph output equals the tensor reader on the
actual bounded local factors. Each secret retains its own private
record types and selected original rows while sharing the ciphertext
index, which is the physical terminal row chart. -/
theorem selectedPairedOutput_tensor {A J O Q : Type*} [Fintype A] [Fintype J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : Copies p, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (l b : ℕ → Bool) (η : S → ℂ)
    (hLeft : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (hRight : v.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (copies : J ≃ Copies p) (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (U V : Matrix (Qubits P.n) Q ℂ) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ)) :
    let s := {r with frame := l}
    let t := {r with frame := b}
    let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
    let G := r.matrix hCols (s.fixed u)
    let H := r.matrix hCols (t.fixed v)
    let f := F (s.fixed u).charge
    let g := F (t.fixed v).charge
    (graphTerminalEffectiveCipher r.correction G f (aux *ᵥ η) = U.submatrix id cipher) →
    (graphTerminalEffectiveCipher r.correction H g (aux *ᵥ η) = V.submatrix id cipher) →
    let keep := r.pairedClearPass hCols u v l b η
    let a (i : J) := r.copyVector hCols l u (copies i)
    let c (i : J) := r.copyVector hCols b v (copies i)
    r.selectedPairedOutput hCols u v s.frames t.frames selected aux observe =
      r.recordedTensorRead copies selected cipher keep observe (copywiseOuterProduct a c)
        (Matrix.vecMulVec (ciphertextCoefficients U) (star (ciphertextCoefficients V))) := by
  intro s t F G H f g hU hV keep a c
  let _ : DecidablePred keep := Classical.decPred _
  let Pad := A → ZMod 2 × ZMod 2
  let D := NativeFramedOutcomes r.width r.accepts 0 r.count
  let W (p : Pad) (d : D) :=
    observe p (mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli p aux)
      (mbqcOriginalTerminalSelectedOperator selected r.correction G f)
      (mbqcOriginalTerminalSelectedOperator selected r.correction H g)
      (r.decodedClear hCols l u η d) (r.decodedClear hCols b v η d))
  have hExact : r.selectedPairedOutput hCols u v s.frames t.frames selected aux observe =
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, ∑ d : D, W pad d := by
    unfold selectedPairedOutput
    simp only [← Finset.smul_sum]
    rw [Finset.sum_comm]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun pad _ => Finset.sum_congr rfl fun d _ => ?_)
    exact congrArg (observe pad) (r.selectedPairAt_copyFactors hCols u v l b η η hLeft hRight selected aux pad d)
  have hKeep (pad : Pad) (d : D) (h : ¬ keep d) : W pad d = 0 := by
    by_cases hl : r.decodedClear hCols l u η d = 0
    · unfold W
      rw [hl,mbqcOriginalTerminalSelectedGauged_zero_left,map_zero]
    · have hr : r.decodedClear hCols b v η d = 0 := Classical.not_not.mp (fun hn => h ⟨hl,hn⟩)
      unfold W
      rw [hr,mbqcOriginalTerminalSelectedGauged_zero_right,map_zero]
  have hSub (pad : Pad) : (∑ d : {d : D // keep d}, W pad d.val) = ∑ d : D, W pad d := by
    calc
      _ = ∑ d : D, if keep d then W pad d else 0 := by
        rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
      _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : keep d
        · exact if_pos hd
        · exact (if_neg hd).trans (hKeep pad d hd).symm
  let clear (d : {d : D // keep d}) (x : Rows p → Bool) (i : J) : r.RecordedCopyBasis (copies i) :=
    (r.decodedCopies d.val (copies i),fun j => x ⟨copies i,j⟩)
  have hRead := graphRecordedGaugedBilinear_cross selected clear cipher r.correction G H f g U V aux η hU hV a c observe
  rw [hExact]
  refine Eq.trans ?_ hRead.symm
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun pad _ => ?_)
  rw [← hSub pad]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hLeftProduct (x : (Rows p → Bool) × S) :
      r.decodedClear hCols l u η d.val x = (∏ i : J, (a i).ofLp (clear d x.1 i)) * η x.2 := by
    apply congrArg (· * η x.2)
    exact (copies.prod_comp (fun i => r.copyFactor hCols l u i (r.decodedCopies d.val i,fun j => x.1 ⟨i,j⟩))).symm
  have hRightProduct (x : (Rows p → Bool) × S) :
      r.decodedClear hCols b v η d.val x = (∏ i : J, (c i).ofLp (clear d x.1 i)) * η x.2 := by
    apply congrArg (· * η x.2)
    exact (copies.prod_comp (fun i => r.copyFactor hCols b v i (r.decodedCopies d.val i,fun j => x.1 ⟨i,j⟩))).symm
  unfold W
  rw [funext hLeftProduct,funext hRightProduct]

/-- Tracing the original admitted private records is a contraction on
any normalized copy factors, even with the same fixed guard used for
the two original coherent arms. -/
theorem recordedTensorClear_mass_le {J Ref : Type*} [Fintype J] [Fintype Ref]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Copies p)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop) [DecidablePred keep]
    (a : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (ha : ∀ i, ‖a i‖ ≤ 1)
    (η : Ref → ℂ) (hη : bornWeight η = 1) :
    let D := {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}
    let ket (d : D) (x : (Rows p → Bool) × Ref) :=
      (∏ i, (a i).ofLp (r.decodedCopies d.val (copies i),fun j => x.1 ⟨copies i,j⟩)) * η x.2
    (∑ d : D, bornWeight (ket d)) ≤ 1 := by
  intro D ket
  let B := ∀ i : J, r.RecordedCopyBasis (copies i)
  let flatten (x : D × (Rows p → Bool)) : B := fun i =>
    (r.decodedCopies x.1.val (copies i),fun j => x.2 ⟨copies i,j⟩)
  have hInject : Function.Injective flatten := by
    rintro ⟨d,x⟩ ⟨e,y⟩ h
    have he (i : Copies p) : (r.decodedCopies d.val i,fun j => x ⟨i,j⟩) =
        (r.decodedCopies e.val i,fun j => y ⟨i,j⟩) := by
      obtain ⟨j,rfl⟩ := copies.surjective i
      exact congrFun h j
    have hD : r.decodedCopies d.val = r.decodedCopies e.val := funext fun i => congrArg Prod.fst (he i)
    refine Prod.ext (Subtype.ext ?_) (funext fun ⟨i,j⟩ => congrFun (congrArg Prod.snd (he i)) j)
    exact (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count).injective (Subtype.ext (r.splitRecord.injective hD))
  let E : D × (Rows p → Bool) ↪ B := ⟨flatten,hInject⟩
  let mass (x : B) : ℝ := ∏ i, ‖(a i).ofLp (x i)‖^2
  have hSub : (∑ x : D × (Rows p → Bool), mass (E x)) ≤ ∑ x : B, mass x := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      Finset.prod_nonneg fun i _ => sq_nonneg _
  have hProduct : (∑ x : B, mass x) = ∏ i, ‖a i‖^2 := by
    calc
      _ = ∏ i : J, ∑ x : r.RecordedCopyBasis (copies i), ‖(a i).ofLp x‖^2 :=
        (Fintype.prod_sum (fun i (x : r.RecordedCopyBasis (copies i)) => ‖(a i).ofLp x‖^2)).symm
      _ = _ := Finset.prod_congr rfl fun i _ => (PiLp.norm_sq_eq_of_L2 _ (a i)).symm
  have hBound : (∏ i, ‖a i‖^2) ≤ 1 := by
    calc
      _ ≤ ∏ _ : J, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => sq_nonneg _)
        (fun i _ => by nlinarith [ha i,norm_nonneg (a i)])
      _ = _ := Finset.prod_const_one
  calc
    _ = ∑ x : D × (Rows p → Bool), mass (E x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold bornWeight
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [ket,norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum]
      change mass (E (d,x)) * bornWeight η = _
      rw [hη,mul_one]
    _ ≤ _ := hSub.trans (hProduct.trans_le hBound)


/-- At one shared physical raw record, polarizing the exact original
low output uses only the two marked-copy sets and the same two common
effective ciphertext matrices. The active ranked roster and each
admitted private decoded record remain in the original observer. -/
theorem rankedSelectedPairedOutput_cross_le {Θ A J O Q : Type*} [Fintype Θ] [Fintype A] [Fintype J]
    [Fintype O] [Fintype Q] [DecidableEq J]
    (plans : Θ → List MBQCCopyPlan) (record : ∀ θ, MBQCOriginalRankedGraphRecord P (plans θ) S cap start)
    (hCols : ∀ θ (i : Copies (plans θ)), 0 < (plans θ)[i].shape.columns)
    (u v : ∀ θ, MBQCOriginalRosterCoherentSide P.n (plans θ) S 0) (l b : ℕ → Bool) (η : S → ℂ)
    (hLeft : ∀ θ, (u θ).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans θ)) η)
    (hRight : ∀ θ, (v θ).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans θ)) η)
    (copies : ∀ θ, J ≃ Copies (plans θ)) (selected : ∀ θ, A ↪ Rows (plans θ)) (cipher : ∀ θ, (Rows (plans θ) → Bool) → Q)
    (U V : Matrix (Qubits P.n) Q ℂ) (aux : Matrix S S ℂ)
    (observe : Θ → (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (marksL marksR : Finset J) (d : ℕ) (hL : marksL.card ≤ d) (hR : marksR.card ≤ d)
    (weight : Θ → ℝ) (target : O → ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    let left (θ) := {record θ with frame := l}
    let right (θ) := {record θ with frame := b}
    let F θ := mbqcOriginalRosterTerminalFlatCharacters (plans θ) (record θ).last_ge (hCols θ)
    let G θ := (record θ).matrix (hCols θ) ((left θ).fixed (u θ))
    let H θ := (record θ).matrix (hCols θ) ((right θ).fixed (v θ))
    let f θ := F θ ((left θ).fixed (u θ)).charge
    let g θ := F θ ((right θ).fixed (v θ)).charge
    (∀ θ, graphTerminalEffectiveCipher (record θ).correction (G θ) (f θ) (aux *ᵥ η) = U.submatrix id (cipher θ)) →
    (∀ θ, graphTerminalEffectiveCipher (record θ).correction (H θ) (g θ) (aux *ᵥ η) = V.submatrix id (cipher θ)) →
    let a (θ : Θ) (i : J) := (record θ).copyVector (hCols θ) l (u θ) (copies θ i)
    let c (θ : Θ) (i : J) := (record θ).copyVector (hCols θ) b (v θ) (copies θ i)
    (∀ θ i, i ∉ marksL ∪ marksR → a θ i = c θ i) →
    let keep (θ : Θ) := (record θ).pairedClearPass (hCols θ) (u θ) (v θ) l b η
    let read (θ : Θ) := (record θ).recordedTensorRead (copies θ) (selected θ) (cipher θ) (keep θ) (observe θ)
    (∀ (phase : (marksL ∪ marksR : Finset J) → Fin 4) (N : Matrix (Qubits P.n) Q ℂ),
      let z (θ : Θ) := copywisePolarizedVector (marksL ∪ marksR) (a θ) (c θ) phase
      acceptedL1 (centerAccepted target (∑ θ, (weight θ : ℂ) • read θ (copywiseOuterProduct (z θ) (z θ))
        (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤
          2 * ε * graphEffectiveCipherMass N) →
    acceptedL1 (centerAccepted target (∑ θ, (weight θ : ℂ) •
      (record θ).selectedPairedOutput (hCols θ) (u θ) (v θ) (left θ).frames (right θ).frames (selected θ) aux (observe θ))) ≤
      4 * 16 ^ d * ε * Real.sqrt (graphEffectiveCipherMass U * graphEffectiveCipherMass V) := by
  intro left right F G H f g hU hV a c hAgree keep read hPositive
  have hNormL (θ : Θ) (i : J) : ‖a θ i‖ ≤ 1 := (record θ).copyVector_norm_le (hCols θ) l (u θ) (copies θ i)
  have hNormR (θ : Θ) (i : J) : ‖c θ i‖ ≤ 1 := (record θ).copyVector_norm_le (hCols θ) b (v θ) (copies θ i)
  have h := graphRecordedTensorAverage_cross_le weight read marksL marksR d hL hR a c hNormL hNormR hAgree U V target ε hε
    (fun phase N => by simpa only [graphRecordedTensorAverage_apply] using hPositive phase N)
  rw [graphRecordedTensorAverage_apply] at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg (fun output => acceptedL1 (centerAccepted target output))
  refine Finset.sum_congr rfl fun θ _ => congrArg ((weight θ : ℂ) • ·) ?_
  exact (record θ).selectedPairedOutput_tensor (hCols θ) (u θ) (v θ) l b η (hLeft θ) (hRight θ)
    (copies θ) (selected θ) (cipher θ) U V aux (observe θ) (hU θ) (hV θ)


private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- The original selected continuation averaged over the binary pad
and independent discarded ciphertext word, and summed over all kept
private decoded records and discarded clear words. -/
def graphTerminalPositiveRowSum {A I D O Z : Type*} [Fintype A] [Fintype I] [Fintype D]
    (selected : A ↪ I) (observe : (A → ZMod 2 × ZMod 2) → Matrix O O ℂ →ₗ[ℂ] (Z → ℂ))
    (ket : (A → ZMod 2 × ZMod 2) → D → (Drop selected → Bool) → (Drop selected → Bool) → O → ℂ) : Z → ℂ :=
  let _ : Fintype (Drop selected) := Fintype.ofFinite _
  let _ : DecidableEq (Drop selected) := Classical.decEq _
  let Pad := A → ZMod 2 × ZMod 2
  let Discard := Drop selected → Bool
  ((Fintype.card Pad : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) • ∑ p : Pad, ∑ d : D, ∑ z : Discard, ∑ a : Discard,
    observe p (amplitudeDensity (ket p d z a))

/-- The sum of the selected clear weights including all undisclosed
clear terminal coordinates remains bounded by one. -/
theorem recordedTensorSelectedClear_mass_le {A J : Type*} [Fintype A] [Fintype J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Copies p)
    (selected : A ↪ Rows p)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i))) (hu : ∀ i, ‖u i‖ ≤ 1) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Discard := Drop selected → Bool
    let D := {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}
    let ψ (d : D) (a : Discard) (y : A → Bool) :=
      ∏ i : J, (u i).ofLp (r.decodedCopies d.val (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    (∑ d : D, ∑ a : Discard, bornWeight (ψ d a)) ≤ 1 := by
  intro _ _ _ Discard D ψ
  let η : Unit → ℂ := fun _ => 1
  have hη : bornWeight η = 1 := by simp [η,bornWeight]
  let ket (d : D) (x : (Rows p → Bool) × Unit) : ℂ :=
    (∏ i, (u i).ofLp (r.decodedCopies d.val (copies i),fun j => x.1 ⟨copies i,j⟩)) * η x.2
  have hMass : (∑ d : D, bornWeight (ket d)) ≤ 1 := r.recordedTensorClear_mass_le copies keep u hu η hη
  refine le_trans (le_of_eq ?_) hMass
  refine Finset.sum_congr rfl fun d _ => ?_
  let E := mbqcOriginalTerminalSelectionBasis selected Unit
  have he : bornWeight (ket d ∘ E.symm) = bornWeight (ket d) := mbqcBornWeight_reindex E.symm (ket d)
  rw [← he]
  simp only [bornWeight,Fintype.sum_prod_type,Fintype.sum_unique,Function.comp_apply,ket,η,mul_one]
  exact rfl

/-- A positive tensor row applies the actual selected observer to
its literal decoded clear factors. The original discarded ciphertext
word slices the same rectangular operator, independently of the
original discarded clear word. -/
theorem recordedTensorRead_positiveRows {A J O Q : Type*} [Fintype A] [Fintype J]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (copies : J ≃ Copies p)
    (selected : A ↪ Rows p) (cipher : (Rows p → Bool) → Q)
    (keep : NativeFramedOutcomes r.width r.accepts 0 r.count → Prop)
    (observe : (A → ZMod 2 × ZMod 2) → Den P →ₗ[ℂ] (O → ℂ))
    (u : ∀ i : J, EuclideanSpace ℂ (r.RecordedCopyBasis (copies i)))
    (N : Matrix (Qubits P.n) Q ℂ) :
    let _ : Fintype (Drop selected) := Fintype.ofFinite _
    let _ : DecidableEq (Drop selected) := Classical.decEq _
    let _ : DecidablePred keep := Classical.decPred _
    let Pad := A → ZMod 2 × ZMod 2
    let Discard := Drop selected → Bool
    let D := {d : NativeFramedOutcomes r.width r.accepts 0 r.count // keep d}
    let G (z : Discard) := N.submatrix id (cipher ∘ mbqcOriginalTerminalMergedWord selected z)
    let ψ (d : D) (a : Discard) (y : A → Bool) :=
      ∏ i : J, (u i).ofLp (r.decodedCopies d.val (copies i),
        fun j => mbqcOriginalTerminalMergedWord selected a y ⟨copies i,j⟩)
    let ket (p : Pad) (d : D) (z a : Discard) :=
      G z *ᵥ (rowTensor (fun i => pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val) *ᵥ ψ d a)
    r.recordedTensorRead copies selected cipher keep observe (copywiseOuterProduct u u)
      (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))) =
      graphTerminalPositiveRowSum selected observe ket := by
  intro _ _ _ Pad Discard D G ψ ket
  unfold recordedTensorRead graphRecordedGaugedBilinear graphTerminalPositiveRowSum
  simp only [LinearMap.smul_apply,LinearMap.sum_apply]
  apply congrArg (_ • ·)
  refine Finset.sum_congr (s₁ := (Finset.univ : Finset Pad)) rfl fun pad _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset D)) rfl fun d _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset Discard)) rfl fun z _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset Discard)) rfl fun a _ => ?_
  rw [graphRecordedBranchBilinear_cross]
  rfl


end

end QSampVerif.MBQCOriginalRankedGraphRecord
