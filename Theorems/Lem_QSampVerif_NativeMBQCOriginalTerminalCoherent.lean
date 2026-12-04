import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCoherentFrame
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalAverage

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev RowPads (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Correction (I : Type*) := I → ZMod 4

/-- With the original terminal long-key book sampled uniformly, the
complete public correction and original retained binary pad are uniform
and independent. Charged coherent sides become the ordinary padded
clear vectors with fixed binary command matrices and remain joint. -/
theorem mbqcOriginalTerminalRead_coherentAverage {L A I S O : Type*}
    [Fintype L] [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (E : A ≃ (I → Bool) × S) (q : L ≃ (I → Key)) (response : Correction I → Matrix O O ℂ)
    (aux : Matrix S S ℂ) (pad : L → Matrix A A ℂ) (hPad : ∀ k, pad k = (mbqcOriginalPadBank (q k) aux).submatrix E E)
    (G H : Matrix O A ℂ) (ψ φ : A → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    let key := q.trans (mbqcOriginalTerminalKeyCut I)
    let K (τ : Correction I) (M : Matrix O A ℂ) := (response τ * M.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let side (c : I → MBQCOriginalKeyCharacter) (M : Matrix O A ℂ) (u : A → ℂ) (k : L) :=
      mbqcOriginalLiveCharacters c (q k) • (M *ᵥ (pad k *ᵥ u))
    let framed (c : I → MBQCOriginalKeyCharacter) (τ : Correction I) (p : RowPads I) (M : Matrix O A ℂ) (u : A → ℂ) :=
      mbqcOriginalTerminalCoherentFrame c τ p aux (K τ M) (u ∘ E.symm)
    (Fintype.card L : ℂ)⁻¹ • (∑ k : L, physicalConjugation (response (key k).2)
      (Matrix.vecMulVec (side f G ψ k) (star (side g H φ k)))) =
      (Fintype.card (Correction I) : ℂ)⁻¹ • (∑ τ : Correction I,
        (Fintype.card (RowPads I) : ℂ)⁻¹ • (∑ p : RowPads I,
          Matrix.vecMulVec (framed f τ p G ψ) (star (framed g τ p H φ)))) := by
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
  change (Fintype.card L : ℂ)⁻¹ • (∑ k, left k) =
    (Fintype.card (Correction I) : ℂ)⁻¹ • (∑ τ : Correction I,
      (Fintype.card (RowPads I) : ℂ)⁻¹ • ∑ p : RowPads I, right τ p)
  apply nativeMBQCUniform_reindex_split T left right
  intro τ p
  have h := hTerm (T.symm (τ,p))
  rw [Equiv.apply_symm_apply] at h
  exact h

end

end QSampVerif
