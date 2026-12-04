import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCross

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Matrix Classical

private theorem dyad_submatrix {A B : Type*} (f : B → A) (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).submatrix f f = Matrix.vecMulVec (ψ ∘ f) (star (ψ ∘ f)) := by
  ext i j
  rfl

private theorem rawDyad {A B : Type*} [Fintype A] (G : Matrix B A ℂ) (ψ : A → ℂ) :
    G * Matrix.vecMulVec ψ (star ψ) * Gᴴ = Matrix.vecMulVec (G *ᵥ ψ) (star (G *ᵥ ψ)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- Any fixed original terminal ciphertext operator carries the exact
public inverse into the common outer matrix and leaves the binary pad
on the same original clear roster. -/
theorem mbqcOriginalTerminalCipher_dyad {O A I S : Type*} [Fintype O] [Fintype A] [Fintype I]
    [Fintype S] [DecidableEq S] (E : A ≃ (I → Bool) × S) (q : I → MBQCPadWord.Key) (aux : Matrix S S ℂ)
    (old : Matrix A A ℂ) (hPad : old = (mbqcOriginalPadBank q aux).submatrix E E)
    (B : Matrix O O ℂ) (G : Matrix O A ℂ) (ψ : A → ℂ) :
    let p := fun row => ((q row).1,downgradePhase (q row).1 (q row).2)
    let τ := fun row => downgradeCommand (q row).1 (q row).2
    let K := (B * G.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let new := mbqcOriginalTerminalBankPauli p aux
    let v := B *ᵥ (G *ᵥ (old *ᵥ ψ))
    let w := K *ᵥ (new *ᵥ (ψ ∘ E.symm))
    Matrix.vecMulVec v (star v) = Matrix.vecMulVec w (star w) := by
  intro p τ K new v w
  have hCross := mbqcOriginalTerminalCross_of_pad E q aux old hPad (B * G) (B * G)
    (Matrix.vecMulVec ψ (star ψ))
  change (B * G * old) * Matrix.vecMulVec ψ (star ψ) * (B * G * old)ᴴ =
    ((B * G).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new)) *
      (Matrix.vecMulVec ψ (star ψ)).submatrix E.symm E.symm *
      ((B * G).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new))ᴴ at hCross
  rw [dyad_submatrix,rawDyad,rawDyad] at hCross
  have hOuter : (B * G).submatrix id E.symm = B * G.submatrix id E.symm := by
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
  have hK : (B * G.submatrix id E.symm) * (mbqcOriginalTerminalBankUndo τ * new) = K * new :=
    (Matrix.mul_assoc (B * G.submatrix id E.symm) (mbqcOriginalTerminalBankUndo τ) new).symm
  rw [hOuter,hK,Matrix.mul_assoc B G old] at hCross
  simpa only [v,w,Matrix.mulVec_mulVec,Matrix.mul_assoc] using hCross

end QSampVerif
