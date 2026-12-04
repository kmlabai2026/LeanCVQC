import Theorems.Lem_QSampVerif_NativePacketCoherentSuffix

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Pad (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k
private abbrev Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- A common exact downstream linear continuation can be applied to
every final coherent branch before or after their native sum. -/
theorem nativeCoherentFramedSuffix_finishMap {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1))
    (finish : ∀ k, L k → R k → Density n) (F : Density n →ₗ[ℂ] Density n)
    (k h : ℕ) (u : L k) (v : R k) :
    F (nativeCoherentFramedSuffix m accept left right finish k h u v) =
      nativeCoherentFramedSuffix m accept left right (fun j l r => F (finish j l r)) k h u v := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih => simp only [nativeCoherentFramedSuffix,map_sum,ih]

/-- The end of the exact native branch sum depends only on the final
clock's continuation. -/
theorem nativeCoherentFramedSuffix_finishCongr {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1))
    (f g : ∀ k, L k → R k → Density n) (k h : ℕ)
    (he : ∀ l r, f (k+h) l r = g (k+h) l r) (u : L k) (v : R k) :
    nativeCoherentFramedSuffix m accept left right f k h u v =
      nativeCoherentFramedSuffix m accept left right g k h u v := by
  induction h generalizing k with
  | zero => exact he u v
  | succ h ih =>
    have hEnd : ∀ a b, f (k+1+h) a b = g (k+1+h) a b := by
      rw [show k+1+h = k+(h+1) by omega]
      exact he
    simp only [nativeCoherentFramedSuffix,ih (k+1) hEnd]

/-- A finite common terminal key or correction average can be moved
through the native coherent branch sum. The chronological advances on
both sides stay fixed while this independent terminal average is taken. -/
theorem nativeCoherentFramedSuffix_finishAverage {n : ℕ} {L R : ℕ → Type*}
    {B C E : Type*} [Fintype B] [Fintype C] [Fintype E]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (Word m k))
    (left : ∀ k, L k → Pad m k → Word m k → B → L (k+1))
    (right : ∀ k, R k → Pad m k → Word m k → C → R (k+1))
    (finish : E → ∀ k, L k → R k → Density n) (k h : ℕ) (u : L k) (v : R k) :
    (Fintype.card E : ℂ)⁻¹ • (∑ e : E, nativeCoherentFramedSuffix m accept left right (finish e) k h u v) =
      nativeCoherentFramedSuffix m accept left right
        (fun j l r => (Fintype.card E : ℂ)⁻¹ • ∑ e : E, finish e j l r) k h u v := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let T (e : E) (q : Pad m k) (d : Word m k) (b : B) (c : C) :=
      nativeCoherentFramedSuffix m accept left right (finish e) (k+1) h (left k u q d b) (right k v q d c)
    change (Fintype.card E : ℂ)⁻¹ • (∑ e : E, ∑ q : Pad m k, ∑ d ∈ accept k, ∑ b : B, ∑ c : C, T e q d b c) = _
    have hSum : (∑ e : E, ∑ q : Pad m k, ∑ d ∈ accept k, ∑ b : B, ∑ c : C, T e q d b c) =
        ∑ q : Pad m k, ∑ d ∈ accept k, ∑ b : B, ∑ c : C, ∑ e : E, T e q d b c := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    rw [hSum]
    simp only [nativeCoherentFramedSuffix,Finset.smul_sum (s := (Finset.univ : Finset (Pad m k))),
      Finset.smul_sum (s := accept k),Finset.smul_sum (s := (Finset.univ : Finset B)),
      Finset.smul_sum (s := (Finset.univ : Finset C))]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl (fun c _ => ih (k+1) (left k u q d b) (right k v q d c))

end

end QSampVerif.NativeFixedTranscript
