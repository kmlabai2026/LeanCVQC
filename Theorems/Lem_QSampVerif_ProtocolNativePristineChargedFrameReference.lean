import Theorems.Lem_QSampVerif_ProtocolNativePristineRawCauchy

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- Accumulate the real reference of an original raw cell with the
same source weights used for the signed graph output. -/
noncomputable def nativeSourcePristineGraphRawReference {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (value : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) : ℝ :=
  (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
    (fun bg full outside raw outTags unchecked tail s tags =>
      (value bg full outside raw outTags unchecked tail s tags : ℂ))).re

/-- A finite family of original source references is summed using the
same raw-cell chart and every one of its original weights. -/
theorem nativeSourcePristineGraphRawReference_sum {S : QFHEScheme} {A : Type*} [Fintype A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (value : A → NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :
    let fold := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    (∑ a : A, fold (value a)) =
      fold (fun bg full outside raw outTags unchecked tail s tags =>
        ∑ a : A, value a bg full outside raw outTags unchecked tail s tags) := by
  intro fold
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := A → ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags a =>
      (value a bg full outside raw outTags unchecked tail s tags : ℂ)
  let all := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f data
  let total : (A → ℂ) →ₗ[ℂ] ℂ := ∑ a : A, LinearMap.proj a
  have hAt (a : A) : (all a).re = fold (value a) :=
    congrArg Complex.re (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data
      (LinearMap.proj a : (A → ℂ) →ₗ[ℂ] ℂ))
  simp only [← hAt,← Complex.re_sum]
  have hTotal : total all = ∑ a : A, all a := by simp only [total,LinearMap.sum_apply,LinearMap.proj_apply]
  rw [← hTotal]
  have hMap := congrArg Complex.re
    (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data total)
  simpa only [fold,nativeSourcePristineGraphRawReference,all,data,total,LinearMap.sum_apply,LinearMap.proj_apply,
    Complex.ofReal_sum] using hMap

theorem nativeSourcePristineGraphRawReference_scale {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (value : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (c : ℝ) :
    let fold := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    fold (fun bg full outside raw outTags unchecked tail s tags => c*value bg full outside raw outTags unchecked tail s tags) =
      c*fold value := by
  intro fold
  let data : NativeSourcePristineGraphRawReader (S := S) (Y := ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      (value bg full outside raw outTags unchecked tail s tags : ℂ)
  let scale : ℂ →ₗ[ℂ] ℂ := (c : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  have hMap := congrArg Complex.re
    (nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f data scale)
  have hRe (z : ℂ) : ((c : ℂ)*z).re = c*z.re := by simp [Complex.mul_re]
  simpa only [fold,nativeSourcePristineGraphRawReference,data,scale,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,
    hRe,Complex.ofReal_mul] using hMap.symm

/-- For a fixed charged graph frame, sum the original Fourier letters
and both disjoint minority signs through the same raw source chart.
The per-cell physical axis reference loses at most one factor of two
for each marked original first reply. -/
theorem nativeSourcePristineGraphReference_chargedFrame_le {S : QFHEScheme} {Letters : Type*} [Fintype Letters]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool)
    (hNormalized : ∀ setup,
      let marked := nativeSourceCastFamily hModes.symm T f
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setup cipher reference anchor marked.1 marked.2 right ≤ 1)
    (mass : Bool → Letters → NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right
    let fold := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    (∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      (∑ nu : Letters, ∑ neg : Bool, mass neg nu bg full outside raw outTags unchecked tail s tags) ≤
        (2 : ℝ)^T.card * ref bg full outside raw outTags unchecked tail s tags) →
    (∑ nu : Letters, ∑ neg : Bool, fold (mass neg nu)) ≤ (2 : ℝ)^T.card := by
  intro ref fold hMass
  let summed : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      ∑ nu : Letters, ∑ neg : Bool, mass neg nu bg full outside raw outTags unchecked tail s tags
  let spectrum (q : Letters × Bool) := mass q.2 q.1
  have hSum := nativeSourcePristineGraphRawReference_sum P p N K m hK hSize cipher reference t T f spectrum
  have hSum' : (∑ nu : Letters, ∑ neg : Bool, fold (mass neg nu)) = fold summed := by
    simpa only [Fintype.sum_prod_type,spectrum,summed,fold] using hSum
  rw [hSum']
  let budget := (2 : ℝ)^T.card
  let scaled : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      budget * ref bg full outside raw outTags unchecked tail s tags
  have hLocal : fold summed ≤ fold scaled :=
    nativeSourcePristineGraphRawFold_referenceMono P p N K m hK hSize cipher reference t T f summed scaled hMass
  have hScale : fold scaled = budget * fold ref :=
    nativeSourcePristineGraphRawReference_scale P p N K m hK hSize cipher reference t T f ref budget
  have hRef : fold ref ≤ 1 :=
    nativeSourcePristineGraphReferenceFold_le_one P p N K m hK hSize hModes cipher reference anchor t T f right hNormalized
  exact hLocal.trans (hScale.le.trans (mul_le_of_le_one_right (by positivity) hRef))

/-- Fold a recorded cross-arm bound into the original raw source
average. Both positive arms retain the exact same source weights. -/
theorem nativeSourcePristineGraphRawFold_centered_cauchy {S : QFHEScheme} {O : Type*} [Fintype O]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (target : O → ℂ) (error : ℝ) (hError : 0 ≤ error)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := O → ℂ) P p N K m hK hSize cipher reference T f)
    (left right : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (hBound : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      let l := left bg full outside raw outTags unchecked tail s tags
      let r := right bg full outside raw outTags unchecked tail s tags
      0 ≤ l ∧ 0 ≤ r ∧
        acceptedL1 (centerAccepted target (read bg full outside raw outTags unchecked tail s tags)) ≤ error*Real.sqrt (l*r)) :
    let ref := nativeSourcePristineGraphRawReference P p N K m hK hSize cipher reference t T f
    0 ≤ ref left ∧ 0 ≤ ref right ∧
      acceptedL1 (centerAccepted target (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read)) ≤
        error*Real.sqrt (ref left*ref right) := by
  intro ref
  let cross : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      Real.sqrt (left bg full outside raw outTags unchecked tail s tags * right bg full outside raw outTags unchecked tail s tags)
  have hCS : 0 ≤ ref left ∧ 0 ≤ ref right ∧ ref cross ≤ Real.sqrt (ref left*ref right) :=
    nativeSourcePristineGraphRawFold_cauchy P p N K m hK hSize cipher reference t T f left right cross fun
      bg full outside raw outTags unchecked tail s tags hs => by
        have h := hBound bg full outside raw outTags unchecked tail s tags hs
        exact ⟨h.1,h.2.1,le_rfl⟩
  let localBound : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags => error*cross bg full outside raw outTags unchecked tail s tags
  have hLocal : acceptedL1 (centerAccepted target (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read)) ≤
      ref localBound :=
    nativeSourcePristineGraphRawFold_centered_le P p N K m hK hSize cipher reference t T f target read localBound
      fun bg full outside raw outTags unchecked tail s tags hs => (hBound bg full outside raw outTags unchecked tail s tags hs).2.2
  have hScale : ref localBound = error*ref cross :=
    nativeSourcePristineGraphRawReference_scale P p N K m hK hSize cipher reference t T f cross error
  refine ⟨hCS.1,hCS.2.1,hLocal.trans (hScale.le.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left hCS.2.2 hError

end QSampVerif.HNTest.NativeMeasurement
