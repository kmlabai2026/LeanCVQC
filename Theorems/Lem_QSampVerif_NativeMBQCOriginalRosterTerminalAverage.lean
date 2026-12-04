import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCipher
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterAverage

set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev RowPads (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Correction (I : Type*) := I → ZMod 4

/-- The uniformly sampled completed original long keys expose uniformly
independent binary pads and published corrections. The response can be
the complete original native terminal operator for each correction. -/
theorem mbqcOriginalTerminalRead_binaryAverage {L A I S O : Type*}
    [Fintype L] [Fintype A] [Fintype I] [Fintype S] [DecidableEq S] [Fintype O]
    (E : A ≃ (I → Bool) × S) (q : L ≃ (I → Key)) (response : Correction I → Matrix O O ℂ)
    (aux : Matrix S S ℂ) (pad : L → Matrix A A ℂ) (hPad : ∀ k, pad k = (mbqcOriginalPadBank (q k) aux).submatrix E E)
    (G : Matrix O A ℂ) (ψ : A → ℂ) :
    let key := q.trans (mbqcOriginalTerminalKeyCut I)
    let C (τ : Correction I) := (response τ * G.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    (Fintype.card L : ℂ)⁻¹ • (∑ k : L, physicalConjugation (response (key k).2)
      (amplitudeDensity (G *ᵥ (pad k *ᵥ ψ)))) =
      (Fintype.card (Correction I) : ℂ)⁻¹ • (∑ τ : Correction I,
        (Fintype.card (RowPads I) : ℂ)⁻¹ • (∑ p : RowPads I,
          amplitudeDensity (C τ *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ (ψ ∘ E.symm))))) := by
  intro key C
  let T := key.trans (Equiv.prodComm _ _)
  let f (k : L) := physicalConjugation (response (key k).2) (amplitudeDensity (G *ᵥ (pad k *ᵥ ψ)))
  let g (τ : Correction I) (p : RowPads I) :=
    amplitudeDensity (C τ *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ (ψ ∘ E.symm)))
  have hTerm (k : L) : f k = g (T k).1 (T k).2 := by
    let B := response (key k).2
    change physicalConjugation B (Matrix.vecMulVec (G *ᵥ (pad k *ᵥ ψ)) (star (G *ᵥ (pad k *ᵥ ψ)))) = _
    rw [physicalConjugation_dyad]
    exact mbqcOriginalTerminalCipher_dyad E (q k) aux (pad k) (hPad k) B G ψ
  change (Fintype.card L : ℂ)⁻¹ • (∑ k, f k) =
    (Fintype.card (Correction I) : ℂ)⁻¹ • (∑ τ : Correction I,
      (Fintype.card (RowPads I) : ℂ)⁻¹ • ∑ p : RowPads I, g τ p)
  apply nativeMBQCUniform_reindex_split T f g
  intro τ p
  have h := hTerm (T.symm (τ,p))
  rw [Equiv.apply_symm_apply] at h
  exact h

end

end QSampVerif
