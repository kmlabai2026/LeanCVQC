import Theorems.Lem_QSampVerif_NativeMBQCFramedHistories

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open CCZInjection NativeFixedTranscript
open scoped Classical

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Label (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

/-- The given public chronological Pauli array and private decoding
array record the same letters as the complete native framed history. -/
def mbqcFramedTraceAgrees {m : ℕ → ℕ} {accept : ∀ k, Finset (Word m k)}
    (label : ∀ k, Label m k) (decoded : ∀ k, Word m k) :
    (k h : ℕ) → FutureUseMasks m k h → NativeFramedOutcomes m accept k h → Prop
  | _,0,_,_ => True
  | k,h+1,q,d => label k = q.1 ∧ decoded k = d.1.val ∧
      mbqcFramedTraceAgrees label decoded (k+1) h q.2 d.2

theorem mbqcFramedTraceAgrees_congr {m : ℕ → ℕ} {accept : ∀ k, Finset (Word m k)}
    {label other : ∀ k, Label m k} {decoded prior : ∀ k, Word m k}
    (k h : ℕ) (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
    (hLabel : ∀ j, k ≤ j → j < k+h → label j = other j)
    (hDecode : ∀ j, k ≤ j → j < k+h → decoded j = prior j)
    (hAgrees : mbqcFramedTraceAgrees label decoded k h q d) : mbqcFramedTraceAgrees other prior k h q d := by
  induction h generalizing k with
  | zero => exact trivial
  | succ h ih =>
    obtain ⟨p,qs⟩ := q
    obtain ⟨read,ds⟩ := d
    obtain ⟨hp,hRead,hTail⟩ := hAgrees
    exact ⟨(hLabel k le_rfl (by omega)).symm.trans hp,(hDecode k le_rfl (by omega)).symm.trans hRead,
      ih (k+1) qs ds (fun j hj hJ => hLabel j (by omega) (by omega))
        (fun j hj hJ => hDecode j (by omega) (by omega)) hTail⟩

/-- Every complete native framed history has loyal chronological
arrays, without imposing any continuation outside the used interval. -/
theorem mbqcFramedTraceAgrees_exists {m : ℕ → ℕ} {accept : ∀ k, Finset (Word m k)}
    (k h : ℕ) (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h) :
    ∃ (label : ∀ j, Label m j) (decoded : ∀ j, Word m j), mbqcFramedTraceAgrees label decoded k h q d := by
  induction h generalizing k with
  | zero => exact ⟨fun _ => (0,0),fun _ => 0,trivial⟩
  | succ h ih =>
    obtain ⟨p,qs⟩ := q
    obtain ⟨read,ds⟩ := d
    obtain ⟨label,decoded,hTail⟩ := ih (k+1) qs ds
    let L (j : ℕ) : Label m j := if he : k = j then he ▸ p else label j
    let D (j : ℕ) : Word m j := if he : k = j then he ▸ read.val else decoded j
    have hAgain := mbqcFramedTraceAgrees_congr (other := L) (prior := D) (k+1) h qs ds
      (fun j hj _ => by simp only [L,dif_neg (show k ≠ j by omega)])
      (fun j hj _ => by simp only [D,dif_neg (show k ≠ j by omega)]) hTail
    refine ⟨L,D,?_,?_,hAgain⟩
    · simp only [L,dif_pos rfl]
    · simp only [D,dif_pos rfl]

end QSampVerif.Distillation
