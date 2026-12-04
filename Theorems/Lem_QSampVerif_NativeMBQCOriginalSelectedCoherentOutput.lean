import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedCross
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCoherentFrame

set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev RowKey (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- The fixed clear state on the original selected rows and spectator,
with only the discarded native row basis traced out. -/
def mbqcOriginalSelectedTrace {D R : Type*} [Fintype D]
    (ρ : Matrix (D × R) (D × R) ℂ) : Matrix R R ℂ :=
  Matrix.of fun x y => ∑ z : D, ρ (z,x) (z,y)

private theorem terminalBlock_left {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R]
    (P : Matrix R R ℂ) (ρ : Matrix (D × R) (D × R) ℂ) (a b : D) :
    (((1 : Matrix D D ℂ) ⊗ₖ P) * ρ).submatrix (fun x => (a,x)) (fun y => (b,y)) =
      P * ρ.submatrix (fun x => (a,x)) (fun y => (b,y)) := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem terminalBlock_adjoint {D R : Type*} (ρ : Matrix (D × R) (D × R) ℂ) (a b : D) :
    (ρᴴ).submatrix (fun x => (a,x)) (fun y => (b,y)) =
      (ρ.submatrix (fun x => (b,x)) (fun y => (a,y)))ᴴ := rfl

private theorem terminalBlock_action {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R]
    (P : Matrix R R ℂ) (ρ : Matrix (D × R) (D × R) ℂ) (z : D) :
    let U := (1 : Matrix D D ℂ) ⊗ₖ P
    (U * ρ * Uᴴ).submatrix (fun x => (z,x)) (fun y => (z,y)) =
      P * ρ.submatrix (fun x => (z,x)) (fun y => (z,y)) * Pᴴ := by
  intro U
  have h := terminalBlock_left P (U*ρ)ᴴ z z
  change (U * (U*ρ)ᴴ).submatrix (fun x => (z,x)) (fun y => (z,y)) = _ at h
  have hAdj := congrArg Matrix.conjTranspose h
  simp only [← terminalBlock_adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hAdj
  rw [hAdj,terminalBlock_left]

/-- Padding the original selected register commutes with tracing the
other physical terminal rows. The matrix may retain signed coherence. -/
theorem mbqcOriginalSelectedTrace_pad {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R]
    (P : Matrix R R ℂ) (ρ : Matrix (D × R) (D × R) ℂ) :
    let U := (1 : Matrix D D ℂ) ⊗ₖ P
    mbqcOriginalSelectedTrace (U*ρ*Uᴴ) = P * mbqcOriginalSelectedTrace ρ * Pᴴ := by
  intro U
  have hBlocks (M : Matrix (D × R) (D × R) ℂ) : mbqcOriginalSelectedTrace M =
      ∑ z : D, M.submatrix (fun x => (z,x)) (fun y => (z,y)) := by
    ext i j
    simp only [mbqcOriginalSelectedTrace,Matrix.of_apply,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [hBlocks,hBlocks,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  exact terminalBlock_action P ρ z

/-- After the original terminal binary pads are split on any original
selected leaf embedding, the selected ciphertext is padded by its
fresh independent key. The whole unpadded reduced coherent clear
matrix is independent of that key, and all discarded ciphertext rows
have a common outer basis label. -/
theorem mbqcOriginalTerminalCoherentFrame_selected {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (p : RowKey A) (aux : Matrix S S ℂ)
    (G H : Matrix O (Basis I S) ℂ) (ψ φ : Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    let F := mbqcOriginalTerminalSelectionBasis e S
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
    let Ref := Basis A S
    let _ : DecidableEq Ref := Classical.decEq _
    let Q := mbqcOriginalTerminalSelectionKeys e
    let U := mbqcOriginalTerminalCharacterGauge (S := S) f
    let V := mbqcOriginalTerminalCharacterGauge (S := S) g
    let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
    let b := ∏ i, equatorCharacter (g i).1 (-(τ i).val)
    let K := (c • (G*U)).submatrix id F.symm
    let L := (b • (H*V)).submatrix id F.symm
    let full := Matrix.vecMulVec ((U *ᵥ ψ) ∘ F.symm) (star ((V *ᵥ φ) ∘ F.symm))
    let reduced := mbqcOriginalSelectedTrace full
    let pad := mbqcOriginalTerminalBankPauli p aux
    (Fintype.card (RowKey (Drop e)) : ℂ)⁻¹ • (∑ d : RowKey (Drop e),
      let all := Q.symm (d,p)
      Matrix.vecMulVec (mbqcOriginalTerminalCoherentFrame f τ all aux G ψ)
        (star (mbqcOriginalTerminalCoherentFrame g τ all aux H φ))) =
      ∑ z : Drop e → Bool, discardedResourceResidual K z * (pad * reduced * padᴴ) * (discardedResourceResidual L z)ᴴ := by
  intro F _ _ _ Ref _ Q U V c b K L full reduced pad
  let ρ := Matrix.vecMulVec (U *ᵥ ψ) (star (V *ᵥ φ))
  let before := c • (G*U)
  let after := b • (H*V)
  have hEach (d : RowKey (Drop e)) :
      let all := Q.symm (d,p)
      Matrix.vecMulVec (mbqcOriginalTerminalCoherentFrame f τ all aux G ψ)
        (star (mbqcOriginalTerminalCoherentFrame g τ all aux H φ)) =
        let P := mbqcOriginalTerminalBankPauli all aux
        (before * P) * ρ * (after * P)ᴴ := by
    intro all
    simp only [ρ,before,after,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,← Matrix.mulVec_mulVec]
    rfl
  simp only [hEach]
  have h := mbqcOriginalTerminalSelectedPad_crossAverage e p aux before after ρ
  have hFull : ρ.submatrix F.symm F.symm = full := by ext i j; rfl
  let C := (1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ) ⊗ₖ pad
  change _ = ∑ z : Drop e → Bool, discardedResourceResidual K z *
    mbqcOriginalSelectedTrace (C * (ρ.submatrix F.symm F.symm) * Cᴴ) * (discardedResourceResidual L z)ᴴ at h
  rw [hFull] at h
  have hTrace := mbqcOriginalSelectedTrace_pad pad full
  change mbqcOriginalSelectedTrace (C * full * Cᴴ) = pad * reduced * padᴴ at hTrace
  rw [hTrace] at h
  exact h

end

end QSampVerif
