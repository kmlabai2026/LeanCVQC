import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedRecords
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedLeafDensity

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev Row {I : Type*} (W : I → Type*) := Σ i : I, W i
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- In the exact selected-record sum, each private record gives its
selected padded leaf products and the same carried discarded words.
The formula is stable under the original linear continuation. -/
theorem mbqcOriginalRosterSelectedRecord_leafProduct
    {J I S O R Y : Type*} [Fintype J] [Fintype I] [Fintype S] [DecidableEq S]
    [Fintype R] [AddCommMonoid Y] [Module ℂ Y]
    (U : J → Type*) (W : I → Type*) [Fintype (Row U)] [Fintype (Row W)] [DecidableEq (Row W)]
    (copy : J ↪ I) (rows : Row U ↪ Row W) (hCopy : ∀ a, (rows a).1 = copy a.1)
    (P : Matrix ((Row U → Bool) × S) ((Row U → Bool) × S) ℂ)
    (G H : (Drop rows → Bool) → Matrix O ((Row U → Bool) × S) ℂ)
    (left right : R → ∀ i, (W i → Bool) → ℂ) (η ξ : S → ℂ)
    (read : Matrix O O ℂ →ₗ[ℂ] Y) :
    let ψ (r : R) (z : (Row W → Bool) × S) := (∏ i, left r i (fun j => z.1 ⟨i,j⟩)) * η z.2
    let φ (r : R) (z : (Row W → Bool) × S) := (∏ i, right r i (fun j => z.1 ⟨i,j⟩)) * ξ z.2
    let F := mbqcOriginalTerminalSelectionBasis rows Unit
    let kept (a : Drop rows → Bool) (x : (Row U → Bool) × S) (factor : ∀ i, (W i → Bool) → ℂ) (s : S → ℂ) :=
      (∏ j, mbqcOriginalSelectedLeafColumn U W copy rows factor a j (fun r => x.1 ⟨j,r⟩)) *
        ((∏ i : Drop copy, factor i.val (fun r => (F.symm (a,(fun _ => false),())).1 ⟨i.val,r⟩)) * s x.2)
    (∑ r : R, read (mbqcOriginalTerminalSelectedGauged rows P G H (ψ r) (φ r))) =
      ∑ r : R, read (mbqcOriginalTerminalSelectedDyads rows P G H
        (fun a x => kept a x (left r) η) (fun a x => kept a x (right r) ξ)) := by
  intro ψ φ F kept
  refine Finset.sum_congr rfl (fun r _ => congrArg read ?_)
  exact mbqcOriginalTerminalSelectedGauged_leafProduct U W copy rows hCopy P G H (left r) (right r) η ξ

end

end QSampVerif
