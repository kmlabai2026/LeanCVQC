import Theorems.Lem_QSampVerif_NativeSourceLocalPolarization
import Theorems.Lem_QSampVerif_NativeSourceResidualHistoryCut

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Lift an existing real-linear native map after proving that it
commutes with complex phase multiplication. -/
def sourceComplexLift {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℝ A] [Module ℂ A] [Module ℝ B] [Module ℂ B]
    (T : A →ₗ[ℝ] B) (h : ∀ c : ℂ, ∀ x : A, T (c • x) = c • T x) : A →ₗ[ℂ] B where
  toFun := T
  map_add' := T.map_add
  map_smul' := h

/-- A finite record operator commutes with complex phases as soon as
each individual classical history does. The result keeps the incoming
operator unnormalized. -/
theorem sourceHistoryMap_complex_smul {M R V : Type*} [AddCommGroup M] [AddCommGroup V]
    [Module ℝ M] [Module ℂ M] [Module ℝ V] [Module ℂ V]
    (T : (R →₀ M) →ₗ[ℝ] V) (c : ℂ)
    (hSingle : ∀ r (x : M), T (Finsupp.single r (c • x)) = c • T (Finsupp.single r x))
    (x : R →₀ M) : T (c • x) = c • T x := by
  have hX : (∑ r ∈ x.support,Finsupp.single r (x r)) = x := by
    ext r : 1
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.sum_ite_eq']
    by_cases h : r ∈ x.support
    · simp only [h,if_true]
    · simp only [h,if_false,Finsupp.notMem_support_iff.mp h]
  rw [← hX,Finset.smul_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finsupp.smul_single,hSingle]

/-- The same chronological real or ideal retained source map is complex
linear, with the actual packet, raw reply, and label still recorded. -/
noncomputable def nativeSourcePublicTransformComplex {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    NativeSourcePublicState n k →ₗ[ℂ] NativeSourcePublicState n (k+1) :=
  sourceComplexLift (nativeSourcePublicTransform S κ L first next choose k) fun c x =>
    sourceHistoryMap_complex_smul _ c (fun h ρ => by
      rw [nativeSourcePublicTransform_single (n := n) S κ L first next choose k h (c • ρ),
        nativeSourcePublicTransform_single (n := n) S κ L first next choose k h ρ]
      simp only [Matrix.mul_smul,Matrix.smul_mul,← Finsupp.smul_single,← Finset.smul_sum]) x

noncomputable def nativeUnretainedPublicTransformComplex {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) :
    NativeSourcePublicState n k →ₗ[ℂ] NativeSourcePublicState n k :=
  sourceComplexLift (nativeUnretainedPublicTransform k S κ L first next decode request) fun c x =>
    sourceHistoryMap_complex_smul _ c (fun h ρ => by
      simp only [nativeUnretainedPublicTransform_single]
      simp only [Matrix.mul_smul,Matrix.smul_mul,← Finsupp.smul_single,← Finset.smul_sum]) x

noncomputable def nativeRetainedSecondTransformComplex {n : ℕ} (k : ℕ)
    (B : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) :
    NativeSourcePublicState n (k+1) →ₗ[ℂ] NativeSourcePublicState n (k+1) :=
  sourceComplexLift (nativeRetainedSecondTransform k B anchor) fun c x =>
    sourceHistoryMap_complex_smul _ c (fun h ρ => by
      simp only [nativeRetainedSecondTransform,Finsupp.lsum_single,nativePublicRecordedChannel,LinearMap.coe_mk,AddHom.coe_mk]
      simp only [Matrix.mul_smul,Matrix.smul_mul,← Finsupp.smul_single,← Finset.smul_sum]) x

private theorem reindex_complex_smul {A B : Type*} (e : A ≃ B) (c : ℂ) (ρ : Matrix A A ℂ) :
    Matrix.reindex e e (c • ρ) = c • Matrix.reindex e e ρ := rfl

noncomputable def nativeSourceResidualTransformComplex {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) :
    NativeSourcePublicState n k →ₗ[ℂ] NativeSourcePublicState n (k+1) :=
  sourceComplexLift (nativeSourceResidualTransform S κ L first next choose k) fun c x =>
    sourceHistoryMap_complex_smul _ c (fun h ρ => by
      rw [nativeSourceResidualTransform_single (n := n) S κ L first next choose k h (c • ρ),
        nativeSourceResidualTransform_single (n := n) S κ L first next choose k h ρ]
      simp only [nativeSourceFilteredResidualMap_complex_smul,Pi.smul_apply,
        reindex_complex_smul,← Finsupp.smul_single,← Finset.smul_sum]) x

noncomputable def nativeSourceFamilyTransformComplex {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily) :
    NativeSourcePublicState n k →ₗ[ℂ] NativeSourcePublicState n (k+1) :=
  sourceComplexLift (nativeSourceFamilyTransform S κ L first next choose k f) fun c x =>
    sourceHistoryMap_complex_smul _ c (fun h ρ => by
      rw [nativeSourceFamilyTransform_single (n := n) S κ L first next choose k f h (c • ρ),
        nativeSourceFamilyTransform_single (n := n) S κ L first next choose k f h ρ]
      simp only [nativeSourceFilteredFamilyMap_complex_smul,Pi.smul_apply,
        reindex_complex_smul,← Finsupp.smul_single,← Finset.smul_sum]) x

/-- Record the same physical source histories for every local phase.
The retained quantum operator uses its original chronological chart. -/
noncomputable def nativeSourcePolarizedTransformComplex {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily) (z : Fin 4) :
    NativeSourcePublicState n k →ₗ[ℂ] NativeSourcePublicState n (k+1) :=
  Finsupp.lsum ℂ fun history =>
    let c := choose k history
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) c.reference,
      let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
      let P ρ := nativeSourceFilteredPolarizedFamily S κ L (first k) (next k) c.anchor c.axes c.decode select ρ f z r.2.2
      { toFun := fun ρ => Finsupp.single (history++[r]) (Matrix.reindex e e (P ρ))
        map_add' := by
          intro ρ σ
          simp only [P,nativeSourceFilteredPolarizedFamily_add,Pi.add_apply,Matrix.reindex_apply,Matrix.submatrix_add,
            Finsupp.single_add]
        map_smul' := by
          intro a ρ
          simp only [P,RingHom.id_apply,nativeSourceFilteredPolarizedFamily_complex_smul,Pi.smul_apply,
            reindex_complex_smul,Finsupp.smul_single] }

private theorem nativeSourcePolarizedTransformComplex_single {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
    nativeSourcePolarizedTransformComplex S κ L first next choose k f z (Finsupp.single history ρ) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L (first k) c.reference,
        let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
        let R := nativeSourceFilteredPolarizedFamily S κ L (first k) (next k) c.anchor c.axes c.decode select ρ f z r.2.2
        Finsupp.single (history++[r]) (Matrix.reindex e e R) := by
  intro c e
  simp only [nativeSourcePolarizedTransformComplex,Finsupp.lsum_single,LinearMap.sum_apply,LinearMap.coe_mk,c,e]
  rfl

/-- Replacing one signed source family by its four native phase terms
preserves the entire recorded history operator. -/
theorem nativeSourceFamilyTransform_localPhases {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : ∀ i, RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (k : ℕ) (f : SourceDefectFamily) :
    nativeSourceFamilyTransformComplex S κ L first next choose k f =
      ∑ z : Fin 4, zPhase z • nativeSourcePolarizedTransformComplex S κ L first next choose k f z := by
  apply Finsupp.lhom_ext
  intro history ρ
  let c := choose k history
  let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
  change nativeSourceFamilyTransform S κ L first next choose k f (Finsupp.single history ρ) = _
  rw [nativeSourceFamilyTransform_single (n := n) S κ L first next choose k f history ρ]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,nativeSourcePolarizedTransformComplex_single (n := n)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  let select := nativeSourcePublicSelection S κ L (first k) (r.1,r.2.1)
  let X z := nativeSourceFilteredPolarizedFamily S κ L (first k) (next k) c.anchor c.axes c.decode select ρ f z r.2.2
  have h := congrFun (nativeSourceFilteredFamily_localPolarization S κ L (first k) (next k) c.anchor c.axes c.decode select ρ f) r.2.2
  simp only [Finset.sum_apply,Pi.smul_apply] at h
  change Finsupp.single (history++[r]) (Matrix.reindex e e (nativeSourceFilteredFamilyMap S κ L (first k) (next k)
    c.anchor c.axes c.decode select f ρ r.2.2)) = ∑ z : Fin 4, zPhase z • Finsupp.single (history++[r]) (Matrix.reindex e e (X z))
  rw [nativeSourceFilteredFamilyMap_apply,h]
  have hM : Matrix.reindex e e (∑ z : Fin 4, zPhase z • X z) = ∑ z : Fin 4, zPhase z • Matrix.reindex e e (X z) := by
    ext i j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]
  rw [hM]
  simp only [Finsupp.single_finsetSum,← Finsupp.smul_single]

end QSampVerif.HNTest.NativeLabel
