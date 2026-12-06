import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedLeafDensity

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

namespace QSampVerif

open NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Row {I : Type*} (W : I → Type*) := Σ i : I, W i
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- The exact vector for a selected original clear branch after fixing
the discarded terminal word, before applying its selected pads. -/
def mbqcOriginalTerminalSelectedLeafVector {J I S : Type*}
    [Fintype J] [Fintype I]
    (U : J → Type*) (W : I → Type*) (copy : J ↪ I) (rows : Row U ↪ Row W)
    (factor : ∀ i, (W i → Bool) → ℂ) (ref : S → ℂ)
    (a : Drop rows → Bool) (x : (Row U → Bool) × S) : ℂ :=
  let E := mbqcOriginalTerminalSelectionBasis rows Unit
  (∏ j, mbqcOriginalSelectedLeafColumn U W copy rows factor a j (fun r => x.1 ⟨j,r⟩)) *
    ((∏ i : Drop copy, factor i.val (fun r => (E.symm (a,(fun _ => false),())).1 ⟨i.val,r⟩)) * ref x.2)

/-- The same original selected terminal density acts on the exact
discarded-word selected clear vectors in the two arms. -/
theorem mbqcOriginalTerminalSelectedGauged_leafVectors
    {J I S O : Type*} [Fintype J] [Fintype I] [Fintype S] [DecidableEq S]
    (U : J → Type*) (W : I → Type*) [Fintype (Row U)] [Fintype (Row W)] [DecidableEq (Row W)]
    (copy : J ↪ I) (rows : Row U ↪ Row W) (hCopy : ∀ a, (rows a).1 = copy a.1)
    (P : Matrix ((Row U → Bool) × S) ((Row U → Bool) × S) ℂ)
    (G H : (Drop rows → Bool) → Matrix O ((Row U → Bool) × S) ℂ)
    (left right : ∀ i, (W i → Bool) → ℂ) (η ξ : S → ℂ) :
    let ψ (z : (Row W → Bool) × S) := (∏ i, left i (fun r => z.1 ⟨i,r⟩)) * η z.2
    let φ (z : (Row W → Bool) × S) := (∏ i, right i (fun r => z.1 ⟨i,r⟩)) * ξ z.2
    mbqcOriginalTerminalSelectedGauged rows P G H ψ φ =
      mbqcOriginalTerminalSelectedDyads rows P G H
        (mbqcOriginalTerminalSelectedLeafVector U W copy rows left η)
        (mbqcOriginalTerminalSelectedLeafVector U W copy rows right ξ) := by
  exact mbqcOriginalTerminalSelectedGauged_leafProduct U W copy rows hCopy P G H left right η ξ

end

end QSampVerif
