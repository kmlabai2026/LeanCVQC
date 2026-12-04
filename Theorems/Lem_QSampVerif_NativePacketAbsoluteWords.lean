import Theorems.Lem_QSampVerif_NativePacketPlainTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open CCZInjection Distillation
open scoped Classical Matrix

private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Label (m : ℕ → ℕ) (j : ℕ) := Word m j × Word m j

/-- Enumerate the original finite native word table at its absolute
zero-based clock. Outside its allocated window the value is unused. -/
noncomputable def nativePacketAbsoluteWords {D : ℕ → Type*} [∀ j, Zero (D j)] {n : ℕ}
    (words : ∀ i : Fin n, D (0+i.val)) (j : ℕ) : D j :=
  if hj : j < n then (Equiv.cast (congrArg D (Nat.zero_add j))) (words ⟨j,hj⟩) else 0

theorem nativePacketAbsoluteWords_fin {D : ℕ → Type*} [∀ j, Zero (D j)] {n : ℕ}
    (words : ∀ i : Fin n, D (0+i.val)) (i : Fin n) :
    nativePacketAbsoluteWords words (0+i.val) = words i := by
  let e := Nat.zero_add i.val
  have hCast {a b : ℕ} (h : a = b) : Equiv.cast (congrArg D h) (nativePacketAbsoluteWords words a) =
      nativePacketAbsoluteWords words b := by
    cases h
    rfl
  apply (Equiv.cast (congrArg D e)).injective
  rw [hCast e]
  exact dif_pos i.isLt

/-- The absolute table of a native Pauli tape uses its exact variable
packet widths and puts its labels back into the same finite tape. -/
theorem nativePacketAbsoluteLabels_roundtrip (m : ℕ → ℕ) (n : ℕ)
    (q : FutureUseMasks m 0 n) :
    futureUseMasksEquiv m 0 n
      (fun i => nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 n).symm q) (0+i.val)) = q := by
  have h : (fun i : Fin n => nativePacketAbsoluteWords (D := Label m) ((futureUseMasksEquiv m 0 n).symm q) (0+i.val)) =
      (futureUseMasksEquiv m 0 n).symm q := funext (nativePacketAbsoluteWords_fin _)
  rw [h,Equiv.apply_symm_apply]

private theorem absoluteWord_mem_cast {m : ℕ → ℕ} (accept : ∀ j, Finset (Word m j))
    {i j : ℕ} (e : i = j) (x : Word m i) (hx : x ∈ accept i) :
    Equiv.cast (congrArg (Word m) e) x ∈ accept j := by
  cases e
  exact hx

/-- Read the original unshifted strict outcomes at the absolute
native clock. Values beyond the allocated tape are unused. -/
noncomputable def nativePacketAbsoluteOutcomes {m : ℕ → ℕ}
    (raw : ∀ j, Word m j) (accept : ∀ j, Word m j → Finset (Word m j))
    (h : ℕ) (y : FutureUseOutcomes m raw accept 0 h) (j : ℕ) : Word m j :=
  nativePacketAbsoluteWords (fun i : Fin h => ((terminalReadOutcomesEquiv raw accept 0 h).symm y i).val) j

theorem nativePacketAbsoluteOutcomes_fin {m : ℕ → ℕ}
    (raw : ∀ j, Word m j) (accept : ∀ j, Word m j → Finset (Word m j))
    (h : ℕ) (y : FutureUseOutcomes m raw accept 0 h) (i : Fin h) :
    nativePacketAbsoluteOutcomes raw accept h y (0+i.val) = ((terminalReadOutcomesEquiv raw accept 0 h).symm y i).val :=
  nativePacketAbsoluteWords_fin _ i

theorem nativePacketAbsoluteOutcomes_mem {m : ℕ → ℕ}
    (raw : ∀ j, Word m j) (accept : ∀ j, Word m j → Finset (Word m j))
    (h : ℕ) (y : FutureUseOutcomes m raw accept 0 h) (j : ℕ) (hj : j < h) :
    nativePacketAbsoluteOutcomes raw accept h y j ∈ accept j (raw j) := by
  unfold nativePacketAbsoluteOutcomes nativePacketAbsoluteWords
  rw [dif_pos hj]
  exact absoluteWord_mem_cast (fun t => accept t (raw t)) (Nat.zero_add j) _
    ((terminalReadOutcomesEquiv raw accept 0 h).symm y ⟨j,hj⟩).property

/-- The deterministic recovered strict word table follows the same
original absolute clear trajectory. -/
theorem loadedSuffixPlain_absoluteOutcomes {V : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (Word m j × V (j+1)) (V j) ℂ)
    (raw : ∀ j, Word m j) (accept : ∀ j, Word m j → Finset (Word m j))
    (n : ℕ) (q : ∀ j, Label m j) (y : FutureUseOutcomes m raw accept 0 n) (ψ : V 0 → ℂ) :
    loadedSuffixPlain m V U raw accept 0 n (futureUseMasksEquiv m 0 n (fun i => q (0+i.val))) y ψ =
      loadedClearTimeline U (fun j => nativePacketAbsoluteOutcomes raw accept n y j+(q j).1) ψ
        (physicalReadPathEnd 0 n) := by
  let table := (terminalReadOutcomesEquiv raw accept 0 n).symm y
  apply loadedClearTimeline_suffix
  have h := terminalReadShifted_table raw accept 0 n (fun i => q (0+i.val)) table
  change terminalReadShifted raw accept 0 n (futureUseMasksEquiv m 0 n (fun i => q (0+i.val)))
    (terminalReadOutcomesEquiv raw accept 0 n table) = _ at h
  rw [(terminalReadOutcomesEquiv raw accept 0 n).apply_symm_apply y] at h
  have hy : (fun i : Fin n => (table i).val+(q (0+i.val)).1) =
      fun i : Fin n => nativePacketAbsoluteOutcomes raw accept n y (0+i.val)+(q (0+i.val)).1 := by
    funext i
    rw [nativePacketAbsoluteOutcomes_fin]
  rwa [hy] at h

/-- Any strict outcome tape recovers its same compatible absolute
outcomes and evaluates along the original clear trajectory. -/
theorem loadedSuffixPlain_absoluteWords {V : ℕ → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (Word m j × V (j+1)) (V j) ℂ)
    (raw : ∀ j, Word m j) (accept : ∀ j, Word m j → Finset (Word m j))
    (n : ℕ) (q : ∀ j, Label m j) (y : FutureUseOutcomes m raw accept 0 n) (ψ : V 0 → ℂ) :
    ∃ Y : ∀ j, Word m j, (∀ j, j < n → Y j ∈ accept j (raw j)) ∧
      loadedSuffixPlain m V U raw accept 0 n (futureUseMasksEquiv m 0 n (fun i => q (0+i.val))) y ψ =
        loadedClearTimeline U (fun j => Y j+(q j).1) ψ (physicalReadPathEnd 0 n) :=
  ⟨nativePacketAbsoluteOutcomes raw accept n y,nativePacketAbsoluteOutcomes_mem raw accept n y,
    loadedSuffixPlain_absoluteOutcomes m U raw accept n q y ψ⟩

end QSampVerif.NativeFixedTranscript
