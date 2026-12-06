import Theorems.Lem_QSampVerif_ProtocolNativePristineSharedReferenceBound

set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 15200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativeLabel.MarkedSourcePrepass
open scoped Classical

/-- The same real reference can be accumulated monotonically on
every genuinely admitted original raw source cell. -/
theorem nativeSourcePristineGraphRawFold_referenceMono {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (left right : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f)
    (hLe : ∀ bg full outside raw outTags unchecked tail s tags,
      let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
      (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t →
      left bg full outside raw outTags unchecked tail s tags ≤ right bg full outside raw outTags unchecked tail s tags) :
    let fold (read : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :=
      (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          (read bg full outside raw outTags unchecked tail s tags : ℂ))).re
    fold left ≤ fold right := by
  intro fold
  unfold fold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hComplexRe (c : ℝ) (z : ℂ) : (((c : ℂ) • z).re) = c*z.re := by simp [smul_eq_mul,Complex.mul_re]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,hComplexRe,Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun bg _ => ?_
  by_cases hFull :
      (rspSourceKeepWindows (nativeSourcePristineGraphPick p N K cipher bg) (p.side*p.side) N).before.length = p.side*p.side
  · simp only [dif_pos hFull,Complex.smul_re,Complex.re_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun outside _ => ?_
    unfold nativeSourcePristineRawCellFold
    simp only [Complex.smul_re,Complex.re_sum,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun raw _ => Finset.sum_le_sum fun outTags _ =>
      Finset.sum_le_sum fun unchecked _ => Finset.sum_le_sum fun tail _ => Finset.sum_le_sum fun s hs => ?_
    have hW : 0 ≤ nativeSourceFixedOrientationWeight
        ((T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding).map
          (rspTagVertexOrder p.side).toEmbedding) := by
      unfold nativeSourceFixedOrientationWeight
      positivity
    apply mul_le_mul_of_nonneg_left _ hW
    exact Finset.sum_le_sum fun tags _ => hLe bg hFull outside raw outTags unchecked tail s tags (Finset.mem_filter.mp hs).2
  · simp only [dif_neg hFull,Complex.zero_re,le_refl]

/-- Split one original source reference by any recorded sector. Each
raw cell contributes exactly once if its record is admitted. -/
theorem nativeSourcePristineGraphRawFold_referencePartition {S : QFHEScheme} {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (sector : NativeSourcePristineGraphRawReader (S := S) (Y := Option A) P p N K m hK hSize cipher reference T f)
    (ref : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f) :
    let fold (read : NativeSourcePristineGraphRawReader (S := S) (Y := ℂ) P p N K m hK hSize cipher reference T f) :=
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f read
    let w (a : A) : NativeSourcePristineGraphRawReader (S := S) (Y := ℂ) P p N K m hK hSize cipher reference T f :=
      fun bg full outside raw outTags unchecked tail s tags =>
        if sector bg full outside raw outTags unchecked tail s tags = some a then
          (ref bg full outside raw outTags unchecked tail s tags : ℂ) else 0
    (∑ a : A, (fold (w a)).re) =
      (fold (fun bg full outside raw outTags unchecked tail s tags =>
        if (sector bg full outside raw outTags unchecked tail s tags).isSome then
          (ref bg full outside raw outTags unchecked tail s tags : ℂ) else 0)).re := by
  intro fold w
  let packed : NativeSourcePristineGraphRawReader (S := S) (Y := A → ℂ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags a => w a bg full outside raw outTags unchecked tail s tags
  let data := nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f packed
  let proj (a : A) : (A → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj a
  let total : (A → ℂ) →ₗ[ℂ] ℂ := ∑ a : A, proj a
  have hProj (a : A) : data a = fold (w a) :=
    nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f packed (proj a)
  rw [← Complex.re_sum]
  simp only [← hProj]
  have hTotal : total data = ∑ a : A, data a := by
    simp only [total,proj,LinearMap.sum_apply,LinearMap.proj_apply]
  rw [← hTotal]
  rw [show total data = _ from nativeSourcePristineGraphRawFold_map P p N K m hK hSize cipher reference t T f packed total]
  apply congrArg Complex.re
  apply nativeSourcePristineGraphRawFold_congr P p N K m hK hSize cipher reference t T f
  intro bg full outside raw outTags unchecked tail s tags marks hSmall
  simp only [total,LinearMap.sum_apply,proj,LinearMap.proj_apply,packed,w]
  cases h : sector bg full outside raw outTags unchecked tail s tags
  · simp only [Option.isSome_none,Bool.false_eq_true,if_false,reduceCtorEq,Finset.sum_const_zero]
  · rename_i a
    simp only [Option.isSome_some,if_true,Option.some.injEq]
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl]
    · intro j _ hne
      exact if_neg (Ne.symm hne)
    · exact fun hNot => (hNot (Finset.mem_univ a)).elim

/-- The source reference is positive at each genuine raw cell before
recording any of its disjoint marked-sector classifications. -/
theorem nativeSourcePristineGraphReferenceReader_nonneg {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool) :
    let ref := nativeSourcePristineGraphReferenceReader (S := S) P p N K m hK hSize hModes cipher reference anchor T f right
    ∀ bg full outside raw outTags unchecked tail s tags, 0 ≤ ref bg full outside raw outTags unchecked tail s tags := by
  intro ref bg full outside raw outTags unchecked tail s tags
  unfold ref nativeSourcePristineGraphReferenceReader nativeSourcePristineRawReferenceCell
  dsimp only
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun a _ => nativeSourceOriginalGraphAxisReference_nonneg _ _ _ _ _ _ _ _ _

/-- The actual marked-sector guards share the original unit reference
budget. A cell that fails a fixed majority or marked reply condition can
return no sector, and the two sign branches never duplicate its mass. -/
theorem nativeSourcePristineGraphReferenceFold_partition_le_one {S : QFHEScheme} {A : Type*} [Fintype A] [DecidableEq A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool)
    (hNormalized : ∀ setup,
      let marked := nativeSourceCastFamily hModes.symm T f
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setup cipher reference anchor marked.1 marked.2 right ≤ 1)
    (sector : NativeSourcePristineGraphRawReader (S := S) (Y := Option A) P p N K m hK hSize cipher reference T f) :
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right
    let out (a : A) :=
      nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
        (fun bg full outside raw outTags unchecked tail s tags =>
          if sector bg full outside raw outTags unchecked tail s tags = some a then
            (ref bg full outside raw outTags unchecked tail s tags : ℂ) else 0)
    (∑ a : A, (out a).re) ≤ 1 := by
  intro ref out
  have hPartition := nativeSourcePristineGraphRawFold_referencePartition P p N K m hK hSize cipher reference t T f sector ref
  refine hPartition.le.trans ?_
  let kept : NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
    fun bg full outside raw outTags unchecked tail s tags =>
      if (sector bg full outside raw outTags unchecked tail s tags).isSome then
        ref bg full outside raw outTags unchecked tail s tags else 0
  have hCompare (bg) (full) (outside) (raw) (outTags) (unchecked) (tail) (s) (tags) :
      kept bg full outside raw outTags unchecked tail s tags ≤ ref bg full outside raw outTags unchecked tail s tags := by
    unfold kept
    split
    · exact le_rfl
    · exact nativeSourcePristineGraphReferenceReader_nonneg P p N K m hK hSize hModes cipher reference anchor T f right
        bg full outside raw outTags unchecked tail s tags
  have hControl := nativeSourcePristineGraphRawFold_referenceMono P p N K m hK hSize cipher reference t T f kept ref
    (fun bg full outside raw outTags unchecked tail s tags _ => hCompare bg full outside raw outTags unchecked tail s tags)
  have hTaken := hControl.trans (nativeSourcePristineGraphReferenceFold_le_one P p N K m hK hSize hModes cipher
    reference anchor t T f right hNormalized)
  simpa only [kept,apply_ite Complex.ofReal,Complex.ofReal_zero] using hTaken

end QSampVerif.HNTest.NativeMeasurement
