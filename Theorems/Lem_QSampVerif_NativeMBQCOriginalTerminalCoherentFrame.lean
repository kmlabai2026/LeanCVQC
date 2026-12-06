import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalCross

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 9900

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord Distillation
open scoped Matrix Classical

noncomputable section

private abbrev RowPads (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Correction (I : Type*) := I → ZMod 4

/-- A single surviving source character vector enters the original
terminal reference cofactor as one public phase and its joint gauge. -/
def mbqcOriginalTerminalCoherentFrame {I S O : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (f : I → MBQCOriginalKeyCharacter) (τ : Correction I) (p : RowPads I) (aux : Matrix S S ℂ)
    (G : Matrix O ((I → Bool) × S) ℂ) (ψ : ((I → Bool) × S) → ℂ) : O → ℂ :=
  let phase := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  (phase • (G*U)) *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ (U *ᵥ ψ))

private theorem terminalGauge_mulVec {A O : Type*} [Fintype A]
    (c : ℂ) (G K : Matrix O A ℂ) (P Q J : Matrix A A ℂ) (ψ : A → ℂ)
    (hLeft : (G*P)*J = G*P) (hRight : Q*J = Q)
    (h : c • ((G*P)*J) = K*P*(Q*J)) :
    c • (G *ᵥ (P *ᵥ ψ)) = K *ᵥ (P *ᵥ (Q *ᵥ ψ)) := by
  rw [hLeft,hRight] at h
  rw [Matrix.mulVec_mulVec,← Matrix.smul_mulVec,h]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]

private theorem terminal_coherentFrame {I S O : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (f : I → MBQCOriginalKeyCharacter) (key : I → Key) (aux : Matrix S S ℂ)
    (G : Matrix O ((I → Bool) × S) ℂ) (ψ : ((I → Bool) × S) → ℂ) :
    let τ := fun i => downgradeCommand (key i).1 (key i).2
    let p := fun i => ((key i).1,downgradePhase (key i).1 (key i).2)
    mbqcOriginalLiveCharacters f key • (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ ψ)) =
      mbqcOriginalTerminalCoherentFrame f τ p aux G ψ := by
  intro τ p
  let P := mbqcOriginalTerminalBankPauli p aux
  let Q := mbqcOriginalTerminalCharacterGauge (S := S) f
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  let K := c • (G*Q)
  let J : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ := 1
  have h := mbqcOriginalTerminalBank_absorbCharacters f key aux G J
  change mbqcOriginalLiveCharacters f key • (G *ᵥ (P *ᵥ ψ)) = K *ᵥ (P *ᵥ (Q *ᵥ ψ))
  exact terminalGauge_mulVec (mbqcOriginalLiveCharacters f key) G K P Q J ψ
    (Matrix.mul_one (G*P)) (Matrix.mul_one Q) h

/-- Removing the terminal Fourier character from the original private
pad is a unit-norm phase, so it preserves the physical Born weight at
every fixed public correction and surviving pad. -/
theorem mbqcOriginalTerminalCoherentFrame_bornWeight {I S O : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] [Fintype O]
    (f : I → MBQCOriginalKeyCharacter) (τ : Correction I) (p : RowPads I) (aux : Matrix S S ℂ)
    (G : Matrix O ((I → Bool) × S) ℂ) (ψ : ((I → Bool) × S) → ℂ) :
    bornWeight (mbqcOriginalTerminalCoherentFrame f τ p aux G ψ) =
      bornWeight (G *ᵥ (mbqcOriginalTerminalBankPauli p aux *ᵥ ψ)) := by
  let E := mbqcOriginalTerminalKeyCut I
  let q := E.symm (p,τ)
  have hp : (fun i => ((q i).1,downgradePhase (q i).1 (q i).2)) = p :=
    congrArg Prod.fst (E.apply_symm_apply (p,τ))
  have hτ : (fun i => downgradeCommand (q i).1 (q i).2) = τ :=
    congrArg Prod.snd (E.apply_symm_apply (p,τ))
  have h := terminal_coherentFrame f q aux G ψ
  dsimp only at h
  rw [hp,hτ] at h
  rw [← h]
  have hSign (a : ZMod 2) : ‖PauliBinary.sign a‖ = 1 := by
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with rfl | rfl <;> norm_num [PauliBinary.sign]
  have hPhase : ‖mbqcOriginalLiveCharacters f q‖ = 1 := by
    simp only [mbqcOriginalLiveCharacters,norm_prod,mbqcOriginalKeyCharacter,norm_mul,norm_equatorCharacter,hSign,
      mul_one,Finset.prod_const_one]
  simp only [bornWeight,Pi.smul_apply,norm_smul,hPhase,one_mul]

private theorem terminalDyad_scalar {A : Type*} (c d : ℂ) (u v : A → ℂ) :
    Matrix.vecMulVec (c • u) (star (d • v)) = (c * star d) • Matrix.vecMulVec u (star v) := by
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  ring

/-- The exact original terminal response converts charged long keys
into their binary pad and public correction, preserving independent
coherent sides and the same complete terminal response. -/
theorem mbqcOriginalTerminalCipher_characterCross {O A I S : Type*} [Fintype O] [Fintype A] [Fintype I]
    [DecidableEq I] [Fintype S] [DecidableEq S]
    (E : A ≃ (I → Bool) × S) (q : I → Key) (aux : Matrix S S ℂ)
    (old : Matrix A A ℂ) (hPad : old = (mbqcOriginalPadBank q aux).submatrix E E)
    (B : Matrix O O ℂ) (G H : Matrix O A ℂ) (ψ φ : A → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    let p := fun row => ((q row).1,downgradePhase (q row).1 (q row).2)
    let τ := fun row => downgradeCommand (q row).1 (q row).2
    let K (M : Matrix O A ℂ) := (B * M.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
    let before (c : I → MBQCOriginalKeyCharacter) (M : Matrix O A ℂ) (u : A → ℂ) :=
      mbqcOriginalLiveCharacters c q • (B *ᵥ (M *ᵥ (old *ᵥ u)))
    let after (c : I → MBQCOriginalKeyCharacter) (M : Matrix O A ℂ) (u : A → ℂ) :=
      mbqcOriginalTerminalCoherentFrame c τ p aux (K M) (u ∘ E.symm)
    Matrix.vecMulVec (before f G ψ) (star (before g H φ)) =
      Matrix.vecMulVec (after f G ψ) (star (after g H φ)) := by
  intro p τ K before after
  let new := mbqcOriginalTerminalBankPauli p aux
  have hCross := mbqcOriginalTerminalCross_of_pad E q aux old hPad (B * G) (B * H)
    (Matrix.vecMulVec ψ (star φ))
  change (B * G * old) * Matrix.vecMulVec ψ (star φ) * (B * H * old)ᴴ =
    ((B * G).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new)) *
      (Matrix.vecMulVec ψ (star φ)).submatrix E.symm E.symm *
      ((B * H).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new))ᴴ at hCross
  have hReindex : (Matrix.vecMulVec ψ (star φ)).submatrix E.symm E.symm =
      Matrix.vecMulVec (ψ ∘ E.symm) (star (φ ∘ E.symm)) := by ext i j; rfl
  have hOuter (M : Matrix O A ℂ) : (B * M).submatrix id E.symm * (mbqcOriginalTerminalBankUndo τ * new) = K M * new := by
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id,Matrix.submatrix_id_id]
    exact (Matrix.mul_assoc (B * M.submatrix id E.symm) (mbqcOriginalTerminalBankUndo τ) new).symm
  rw [hReindex,hOuter,hOuter] at hCross
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,← Matrix.mulVec_mulVec] at hCross
  have hFrame (c : I → MBQCOriginalKeyCharacter) (M : Matrix O A ℂ) (u : A → ℂ) :
      after c M u = mbqcOriginalLiveCharacters c q • (K M *ᵥ (new *ᵥ (u ∘ E.symm))) :=
    (terminal_coherentFrame c q aux (K M) (u ∘ E.symm)).symm
  simp only [before,hFrame,terminalDyad_scalar]
  exact congrArg ((mbqcOriginalLiveCharacters f q * star (mbqcOriginalLiveCharacters g q)) • ·) hCross

end

end QSampVerif
