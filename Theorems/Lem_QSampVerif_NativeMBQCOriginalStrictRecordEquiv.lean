import Theorems.Lem_QSampVerif_NativeMBQCOriginalAddressedRecords

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms NativeFixedTranscript CCZInjection Distillation
open scoped Classical

noncomputable section

private abbrev W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- Reindex the original sequence of strict decoded subtypes as
one full native tape satisfying the same exact checks. -/
def mbqcOriginalStrictRecordEquiv (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) :
    (k h : ℕ) → NativeFramedOutcomes m accept k h ≃
      {d : MBQCOriginalDecodedWords m k h // mbqcOriginalDecodedWordsPass m accept k h d}
  | _,0 => {
      toFun := fun u => ⟨u,trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.eta _ _ }
  | k,h+1 => by
    let e := mbqcOriginalStrictRecordEquiv m accept (k+1) h
    change (↥(accept k) × NativeFramedOutcomes m accept (k+1) h) ≃
      {d : W m k × MBQCOriginalDecodedWords m (k+1) h // d.1 ∈ accept k ∧
        mbqcOriginalDecodedWordsPass m accept (k+1) h d.2}
    exact ((Equiv.refl _).prodCongr e).trans Equiv.subtypeProdEquivProd.symm

/-- Forgetting only the strict subtype proofs from a native recorded
row reproduces its exact full chronological original string. -/
theorem mbqcOriginalStrictRecordEquiv_succ {m : ℕ → ℕ} {accept : ∀ j, Finset (W m j)}
    (k h : ℕ) (d : ↥(accept k)) (t : NativeFramedOutcomes m accept (k+1) h) :
    (mbqcOriginalStrictRecordEquiv m accept k (h+1) (d,t)).val =
      (d.val,(mbqcOriginalStrictRecordEquiv m accept (k+1) h t).val) := rfl

/-- The physical strict decoded path equals the full-word evaluator on
the same native private record. The proof parameter does not change
any carried quantum operator. -/
theorem nativeOriginalCoherentSidePath_eq_decodedWordsRun {X : ℕ → Type*} (m : ℕ → ℕ)
    (accept : ∀ j, Finset (W m j)) (next : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1))
    (k h : ℕ) (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k) :
    nativeOriginalCoherentSidePath m accept next k h q d b u =
      mbqcOriginalDecodedWordsRun m next k h q (mbqcOriginalStrictRecordEquiv m accept k h d).val b u := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨b,bs⟩ := b
    exact ih (k+1) qs ds bs (next k u q d.val b)

/-- The accepted physical decoded record average is identical to the
underlying complete record sum with its exact local masking. -/
theorem mbqcOriginalStrictRecord_sum {M : Type*} [AddCommMonoid M]
    (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) (k h : ℕ)
    (weight : MBQCOriginalDecodedWords m k h → M) :
    (∑ d : NativeFramedOutcomes m accept k h, weight (mbqcOriginalStrictRecordEquiv m accept k h d).val) =
      ∑ d : MBQCOriginalDecodedWords m k h, if mbqcOriginalDecodedWordsPass m accept k h d then weight d else 0 := by
  rw [(mbqcOriginalStrictRecordEquiv m accept k h).sum_comp (fun d => weight d.val)]
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

end

end QSampVerif
