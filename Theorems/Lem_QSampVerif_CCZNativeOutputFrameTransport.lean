import Theorems.Lem_QSampVerif_CCZNativeBoundaryKeys

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode
open scoped Matrix Kronecker Classical

private theorem local_tensor_frame {A B : Type*} [Fintype A] [Fintype B]
    (P Q F : Matrix A A ℂ) (R S G : Matrix B B ℂ) (s t : ZMod 2)
    (hP : P = PauliBinary.sign s • (Q * Fᴴ)) (hR : R = PauliBinary.sign t • (S * Gᴴ)) :
    P ⊗ₖ R = PauliBinary.sign (s+t) • ((Q ⊗ₖ S) * (F ⊗ₖ G)ᴴ) := by
  rw [hP, hR, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    PauliBinary.sign_add, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

private theorem local_identity_frame {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℂ) :
    M = PauliBinary.sign 0 • (M * (1 : Matrix A A ℂ)ᴴ) := by
  simp only [PauliBinary.sign_zero, one_smul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Apply decoded frames to the working and retired packet banks and
absorb them into the original physical pads up to one scalar sign.
All unopened resources and arbitrary workspace retain their operators. -/
theorem packetBanks_absorbLogicalFrames {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (q : J → Pad (Positions v))
    (f : I → Bool × Bool) (g : J → Bool × Bool) (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    let P := packetBankPadMatrix π p
    let Q := packetBankPadMatrix π q
    let F := packetBankPadMatrix (v := v) (Equiv.refl _) (fun i => ⟨dataMask (f i).1,dataMask (f i).2⟩)
    let G := packetBankPadMatrix (v := v) (Equiv.refl _) (fun j => ⟨dataMask (g j).1,dataMask (g j).2⟩)
    let P' := packetBankPadMatrix π (fun i => absorbLogicalFrame π (p i) (f i).1 (f i).2)
    let Q' := packetBankPadMatrix π (fun j => absorbLogicalFrame π (q j) (g j).1 (g j).2)
    let sp := ∑ i, (p i).z ⬝ᵥ logicalPhysicalMask π (f i).1
    let sq := ∑ j, (q j).z ⬝ᵥ logicalPhysicalMask π (g j).1
    P ⊗ₖ (X ⊗ₖ (Q ⊗ₖ Y)) =
      PauliBinary.sign (sp+sq) •
        ((P' ⊗ₖ (X ⊗ₖ (Q' ⊗ₖ Y))) * (F ⊗ₖ ((1 : Matrix A A ℂ) ⊗ₖ (G ⊗ₖ (1 : Matrix B B ℂ))))ᴴ) := by
  dsimp only
  have hp := packetBankPadMatrix_absorbLogicalFrame π p f
  have hq := packetBankPadMatrix_absorbLogicalFrame π q g
  have hY := local_identity_frame Y
  have hX := local_identity_frame X
  have H₁ := local_tensor_frame _ _ _ _ _ _ _ _ hq hY
  have H₂ := local_tensor_frame _ _ _ _ _ _ _ _ hX H₁
  have H₃ := local_tensor_frame _ _ _ _ _ _ _ _ hp H₂
  simpa only [zero_add, add_zero] using H₃

end QSampVerif.CCZInjection
