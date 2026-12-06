import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedLeafProduct

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Row {I : Type*} (W : I → Type*) := Σ i : I, W i
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

/-- Sum the selected density over the separately carried discarded
ciphertext and clear words. -/
def mbqcOriginalTerminalSelectedDyads {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix ((A → Bool) × S) ((A → Bool) × S) ℂ)
    (G H : (Drop e → Bool) → Matrix O ((A → Bool) × S) ℂ)
    (l r : (Drop e → Bool) → (A → Bool) × S → ℂ) : Matrix O O ℂ :=
  let _ : Fintype (Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (Drop e) := Classical.decEq _
  ∑ z : Drop e → Bool, ∑ a : Drop e → Bool,
    Matrix.vecMulVec (G z *ᵥ (P *ᵥ l a)) (star (H z *ᵥ (P *ᵥ r a)))

private theorem selectedGauged_of_kets {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix ((A → Bool) × S) ((A → Bool) × S) ℂ)
    (G H : (Drop e → Bool) → Matrix O ((A → Bool) × S) ℂ)
    (ψ φ : (I → Bool) × S → ℂ) (l r : (Drop e → Bool) → (A → Bool) × S → ℂ)
    (hl : ∀ a x, ψ ((mbqcOriginalTerminalSelectionBasis e S).symm (a,x)) = l a x)
    (hr : ∀ a x, φ ((mbqcOriginalTerminalSelectionBasis e S).symm (a,x)) = r a x) :
    mbqcOriginalTerminalSelectedGauged e P G H ψ φ =
      mbqcOriginalTerminalSelectedDyads e P G H l r := by
  simp only [mbqcOriginalTerminalSelectedGauged,mbqcOriginalTerminalSelectedDyads,hl,hr]

/-- The actual selected graph branches are padded leaf products under the
original rectangular ciphertext operator, with both discarded words
carried exactly. This identity applies to either a positive arm or one
coherent cross term. -/
theorem mbqcOriginalTerminalSelectedGauged_leafProduct
    {J I S O : Type*} [Fintype J] [Fintype I] [Fintype S] [DecidableEq S]
    (U : J → Type*) (W : I → Type*) [Fintype (Row U)] [Fintype (Row W)] [DecidableEq (Row W)]
    (copy : J ↪ I) (rows : Row U ↪ Row W)
    (hCopy : ∀ a, (rows a).1 = copy a.1)
    (P : Matrix ((Row U → Bool) × S) ((Row U → Bool) × S) ℂ)
    (G H : (Drop rows → Bool) → Matrix O ((Row U → Bool) × S) ℂ)
    (left right : ∀ i, (W i → Bool) → ℂ) (η ξ : S → ℂ) :
    let ψ (z : (Row W → Bool) × S) := (∏ i, left i (fun r => z.1 ⟨i,r⟩)) * η z.2
    let φ (z : (Row W → Bool) × S) := (∏ i, right i (fun r => z.1 ⟨i,r⟩)) * ξ z.2
    let F := mbqcOriginalTerminalSelectionBasis rows Unit
    let kept (a : Drop rows → Bool) (x : (Row U → Bool) × S) (factor : ∀ i, (W i → Bool) → ℂ) (s : S → ℂ) :=
      (∏ j, mbqcOriginalSelectedLeafColumn U W copy rows factor a j (fun r => x.1 ⟨j,r⟩)) *
        ((∏ i : Drop copy, factor i.val (fun r => (F.symm (a,(fun _ => false),())).1 ⟨i.val,r⟩)) * s x.2)
    mbqcOriginalTerminalSelectedGauged rows P G H ψ φ =
      mbqcOriginalTerminalSelectedDyads rows P G H (fun a x => kept a x left η) (fun a x => kept a x right ξ) := by
  intro ψ φ F kept
  exact selectedGauged_of_kets rows P G H ψ φ
    (fun a x => kept a x left η) (fun a x => kept a x right ξ)
    (mbqcOriginalSelectedLeafProduct U W copy rows hCopy left η)
    (mbqcOriginalSelectedLeafProduct U W copy rows hCopy right ξ)

end

end QSampVerif
