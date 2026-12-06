import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalSelected

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev RowPads (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Correction (I : Type*) := I → ZMod 4

/-- The original terminal selected-pad average commutes with any
linear continuation determined by the published correction and the
original selected binary pads. Retired rows retain their full reference. -/
theorem mbqcOriginalTerminalRead_coherentAverage_selected_read {L A I S O A₀ Y : Type*}
    [Fintype A₀] [AddCommMonoid Y] [Module ℂ Y]
    [Fintype L] [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (E : A ≃ (I → Bool) × S) (q : L ≃ (I → Key)) (response : Correction I → Matrix O O ℂ)
    (aux : Matrix S S ℂ) (pad : L → Matrix A A ℂ) (hPad : ∀ k, pad k = (mbqcOriginalPadBank (q k) aux).submatrix E E)
    (G H : Matrix O A ℂ) (ψ φ : A → ℂ) (f g : I → MBQCOriginalKeyCharacter) (selected : A₀ ↪ I)
    (read : Correction I → RowPads A₀ → Matrix O O ℂ →ₗ[ℂ] Y) :
    let key := q.trans (mbqcOriginalTerminalKeyCut I)
    let K (τ : Correction I) (M : Matrix O A ℂ) := (response τ * M.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let side (c : I → MBQCOriginalKeyCharacter) (M : Matrix O A ℂ) (u : A → ℂ) (k : L) :=
      mbqcOriginalLiveCharacters c (q k) • (M *ᵥ (pad k *ᵥ u))
    let _framed (c : I → MBQCOriginalKeyCharacter) (τ : Correction I) (p : RowPads I) (M : Matrix O A ℂ) (u : A → ℂ) :=
      mbqcOriginalTerminalCoherentFrame c τ p aux (K τ M) (u ∘ E.symm)
    (Fintype.card L : ℂ)⁻¹ • (∑ k : L, read (key k).2 ((key k).1 ∘ selected)
      (physicalConjugation (response (key k).2) (Matrix.vecMulVec (side f G ψ k) (star (side g H φ k))))) =
      (Fintype.card (Correction I) : ℂ)⁻¹ • (∑ τ : Correction I,
        (Fintype.card (RowPads A₀) : ℂ)⁻¹ • (∑ p : RowPads A₀,
          read τ p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (K τ G) (K τ H)
            (ψ ∘ E.symm) (φ ∘ E.symm) f g))) := by
  intro key K side framed
  let T := key.trans (Equiv.prodComm _ _)
  let left (k : L) := physicalConjugation (response (key k).2)
    (Matrix.vecMulVec (side f G ψ k) (star (side g H φ k)))
  let right (τ : Correction I) (p : RowPads I) :=
    Matrix.vecMulVec (framed f τ p G ψ) (star (framed g τ p H φ))
  have hTerm (k : L) : left k = right (T k).1 (T k).2 := by
    let B := response (key k).2
    change B * Matrix.vecMulVec (side f G ψ k) (star (side g H φ k)) * Bᴴ = _
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
    simp only [side,Matrix.mulVec_smul]
    exact mbqcOriginalTerminalCipher_characterCross E (q k) aux (pad k) (hPad k) B G H ψ φ f g
  let observe (k : L) := read (key k).2 ((key k).1 ∘ selected) (left k)
  let finish (τ : Correction I) (p : RowPads I) := read τ (p ∘ selected) (right τ p)
  have hReindex : (Fintype.card L : ℂ)⁻¹ • (∑ k, observe k) =
      (Fintype.card (Correction I) : ℂ)⁻¹ • (∑ τ : Correction I,
        (Fintype.card (RowPads I) : ℂ)⁻¹ • ∑ p : RowPads I, finish τ p) := by
    apply nativeMBQCUniform_reindex_split T observe finish
    intro τ p
    have h (k : L) : observe k = finish (T k).1 (T k).2 := congrArg (read (key k).2 ((key k).1 ∘ selected)) (hTerm k)
    simpa only [Equiv.apply_symm_apply] using h (T.symm (τ,p))
  rw [show (Fintype.card L : ℂ)⁻¹ • (∑ k : L, read (key k).2 ((key k).1 ∘ selected)
      (physicalConjugation (response (key k).2) (Matrix.vecMulVec (side f G ψ k) (star (side g H φ k))))) =
       (Fintype.card L : ℂ)⁻¹ • (∑ k, observe k) from rfl, hReindex]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  let Drop := {i : I // i ∉ Set.range selected}
  let _ : Fintype Drop := Fintype.ofFinite _
  let _ : DecidableEq Drop := Classical.decEq _
  let _ : DecidableEq (Drop → Bool) := Classical.decEq _
  let cut := mbqcOriginalTerminalSelectionKeys selected
  let split := cut.trans (Equiv.prodComm (RowPads Drop) (RowPads A₀))
  have hSelect (p : RowPads A₀) (d : RowPads Drop) : cut.symm (d,p) ∘ selected = p := by
    have he := congrArg Prod.snd (cut.apply_symm_apply (d,p))
    rw [mbqcOriginalTerminalSelectionKeys_apply] at he
    exact he
  have hOuter : (Fintype.card (RowPads I) : ℂ)⁻¹ • (∑ p : RowPads I, finish τ p) =
      (Fintype.card (RowPads A₀) : ℂ)⁻¹ • ∑ p : RowPads A₀,
        (Fintype.card (RowPads Drop) : ℂ)⁻¹ • ∑ d : RowPads Drop, read τ p (right τ (cut.symm (d,p))) := by
    apply nativeMBQCUniform_reindex_split split (finish τ)
    intro p d
    change read τ (cut.symm (d,p) ∘ selected) (right τ (cut.symm (d,p))) = _
    rw [hSelect]
  rw [hOuter]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← map_sum,← map_smul]
  apply congrArg (read τ p)
  exact mbqcOriginalTerminalCoherentFrame_selected selected τ p aux (K τ G) (K τ H) (ψ ∘ E.symm) (φ ∘ E.symm) f g

end

end QSampVerif
