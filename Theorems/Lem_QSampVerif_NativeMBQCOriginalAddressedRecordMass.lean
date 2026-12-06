import Theorems.Lem_QSampVerif_NativeMBQCOriginalAddressedRecords

set_option autoImplicit false
set_option maxHeartbeats 7300000
set_option maxRecDepth 11200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- The addressed copy's recorded local vector is subnormalized once
its single-cut clear masses contract. Idle singleton entries introduce
no outcome multiplicity. The private record basis is public. -/
theorem mbqcOriginalAddressedRecord_mass_le {I : Type}
    {X A : ℕ → I → Type*} [∀ j i, Fintype (A j i)]
    (owner : ℕ → Option I) (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j)) (i : I)
    (next : ∀ j v, X j v → MBQCOriginalAddressedWord owner m j v → X (j+1) v)
    (clear : ∀ j v, X j v → A j v → ℂ) (k h : ℕ)
    (hNext : ∀ j, k ≤ j → j < k+h → ∀ u,
      (∑ d : MBQCOriginalAddressedWord owner m j i,
        if mbqcOriginalAddressedWordPass owner m accept j i d then
          bornWeight (clear (j+1) i (next j i u d)) else 0) ≤ bornWeight (clear j i u))
    (u : X k i) :
    let T := MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h
    let branch (d : T) := clear (physicalReadPathEnd k h) i
      (mbqcOriginalAddressedRecordRun owner m next i k h d u)
    bornWeight (decodedCopyVector (fun d => decide (mbqcOriginalAddressedRecordPass owner m accept i k h d)) branch) ≤
      bornWeight (clear k i u) := by
  induction h generalizing k with
  | zero =>
    intro T branch
    have hPass (d : T) : mbqcOriginalAddressedRecordPass owner m accept i k 0 d := trivial
    rw [bornWeight_decodedCopyVector]
    change (∑ d : Unit, if decide (mbqcOriginalAddressedRecordPass owner m accept i k 0 d)
      then bornWeight (clear k i u) else 0) ≤ _
    simp only [decide_eq_true_eq,Fintype.sum_unique]
    rw [if_pos (hPass (default : Unit))]
  | succ h ih =>
    intro T branch
    simp only [bornWeight_decodedCopyVector,decide_eq_true_eq]
    let D := MBQCOriginalAddressedWord owner m k i
    let Tail := MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) (k+1) h
    let eval (d : D) (ds : Tail) := bornWeight (clear (physicalReadPathEnd (k+1) h) i
      (mbqcOriginalAddressedRecordRun owner m next i (k+1) h ds (next k i u d)))
    let good (ds : Tail) := mbqcOriginalAddressedRecordPass owner m accept i (k+1) h ds
    let f (d : D) := ∑ ds : Tail, if good ds then eval d ds else 0
    change (∑ r : D × Tail, if mbqcOriginalAddressedRecordPass owner m accept i k (h+1) r then
      eval r.1 r.2 else 0) ≤ _
    rw [Fintype.sum_prod_type]
    have hGroup (d : D) :
        (∑ ds : Tail, if mbqcOriginalAddressedRecordPass owner m accept i k (h+1) (d,ds) then
          eval d ds else 0) =
          if mbqcOriginalAddressedWordPass owner m accept k i d then f d else 0 := by
      by_cases hd : mbqcOriginalAddressedWordPass owner m accept k i d
      · simp only [mbqcOriginalAddressedRecordPass,hd,true_and,if_true,f,good]
      · simp only [mbqcOriginalAddressedRecordPass,hd,false_and,if_false,Finset.sum_const_zero]
    simp only [hGroup]
    refine (Finset.sum_le_sum (fun d _ => ?_)).trans (hNext k le_rfl (by omega) u)
    by_cases hd : mbqcOriginalAddressedWordPass owner m accept k i d
    · simp only [if_pos hd]
      have ht := ih (k+1) (fun j hj hJ => hNext j (by omega) (by omega)) (next k i u d)
      simp only [bornWeight_decodedCopyVector,decide_eq_true_eq] at ht
      exact ht
    · simp only [if_neg hd,le_refl]

end

end QSampVerif
