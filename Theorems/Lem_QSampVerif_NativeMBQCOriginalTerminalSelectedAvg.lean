import Theorems.Lem_QSampVerif_NativeMBQCOriginalDiscardedPad

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 9700

namespace QSampVerif

open NativeFixedTranscript
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev RowKey (I : Type*) := I → ZMod 2 × ZMod 2
private abbrev Basis (I S : Type*) := (I → Bool) × S

/-- The original selected leaf key is held fixed while the verifier's
unused terminal binary keys are averaged. The original physical
ciphertext operator keeps every discarded row as a basis label. -/
theorem mbqcOriginalTerminalSelectedPad_average {A I S O : Type*}
    [Fintype A] [Fintype I] [Fintype S] [DecidableEq S] (e : A ↪ I)
    (p : RowKey A) (aux : Matrix S S ℂ) (G : Matrix O (Basis I S) ℂ)
    (ρ : Matrix (Basis I S) (Basis I S) ℂ) :
    let F := mbqcOriginalTerminalSelectionBasis e S
    let _ : Fintype (Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (Drop e) := Classical.decEq _
    let _ : DecidableEq (Drop e → Bool) := Classical.decEq _
    let Q := mbqcOriginalTerminalSelectionKeys e
    let K := G.submatrix id F.symm
    let ρ' := ρ.submatrix F.symm F.symm
    let Ref := Basis A S
    let _ : DecidableEq Ref := Classical.decEq _
    let pad := mbqcOriginalTerminalBankPauli p aux
    let C := (1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ) ⊗ₖ pad
    let σ := Matrix.of fun a b : Ref => ∑ z : Drop e → Bool, (C * ρ' * Cᴴ) (z,a) (z,b)
    (Fintype.card (RowKey (Drop e)) : ℂ)⁻¹ •
      (∑ d : RowKey (Drop e), let P := mbqcOriginalTerminalBankPauli (Q.symm (d,p)) aux
        (G * P) * ρ * (G * P)ᴴ) =
      ∑ z : Drop e → Bool, let R := discardedResourceResidual K z
        R * σ * Rᴴ := by
  intro F _ _ _ Q K ρ' Ref _ pad C σ
  let H (d : RowKey (Drop e)) := mbqcTerminalRowPad d ⊗ₖ (1 : Matrix Ref Ref ℂ)
  have hEach (d : RowKey (Drop e)) :
      let P := mbqcOriginalTerminalBankPauli (Q.symm (d,p)) aux
      (G * P) * ρ * (G * P)ᴴ = K * (H d * (C * ρ' * Cᴴ) * (H d)ᴴ) * Kᴴ := by
    intro P
    let L := mbqcTerminalRowPad d ⊗ₖ pad
    have hKey := Q.apply_symm_apply (d,p)
    have hSplit := mbqcOriginalTerminalBankPauli_selection e (Q.symm (d,p)) aux
    have hd : (fun i : Drop e => Q.symm (d,p) i.val) = d := congrArg Prod.fst hKey
    have hp : (fun i : A => Q.symm (d,p) (e i)) = p := congrArg Prod.snd hKey
    change P = (mbqcTerminalRowPad (fun i : Drop e => Q.symm (d,p) i.val) ⊗ₖ
      mbqcOriginalTerminalBankPauli (fun i : A => Q.symm (d,p) (e i)) aux).submatrix F F at hSplit
    rw [hd,hp] at hSplit
    have hC : H d * C = L := by
      change (mbqcTerminalRowPad d ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((1 : Matrix (Drop e → Bool) (Drop e → Bool) ℂ) ⊗ₖ pad) = _
      rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [show P = L.submatrix F F from hSplit]
    have hG : G * L.submatrix F F = (K * L).submatrix id F := by
      have hChart : K.submatrix id F = G := by
        simp [K,Matrix.submatrix_submatrix]
      rw [← Matrix.submatrix_mul_equiv K L id F F,hChart]
    have hρ : ρ = ρ'.submatrix F F := by simp [ρ',Matrix.submatrix_submatrix]
    rw [hG,hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id,← hC]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [hEach]
  exact mbqcTerminalRowPad_discardedResidual (I := Drop e) (R := Ref) (C * ρ' * Cᴴ) K

end

end QSampVerif
