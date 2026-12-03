import Theorems.Lem_QSampVerif_CCZDiscardedPadAverage
import Theorems.Lem_QSampVerif_CCZNativeClearFrames
import Theorems.Lem_QSampVerif_DistillationLiveReference
import Theorems.Lem_QSampVerif_IdealSource

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev Bank (v n : ℕ) := Fin n → Report v
private abbrev Keys (v n : ℕ) := Fin n → Report v × Report v

/-- Undo the common physical permutation on each terminal packet. -/
def terminalUnpermute (v n : ℕ) (π : Equiv.Perm (Positions v)) : Equiv.Perm (Bank v n) :=
  Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr π (Equiv.refl _))

private theorem packetBankPadMatrix_clear (v n : ℕ) (k : Keys v n) :
    packetBankPadMatrix (Equiv.refl _) (fun i => padComponents (Positions v) (k i)) =
      discardedPacketPadMatrix v n k := by
  ext a b
  let δ (x : Bank v n) : ℂ := if x = b then 1 else 0
  have h := discardedPacketPadMatrix_apply v n k δ a
  rw [← packetBankPadMatrix_mulVec] at h
  simpa only [Matrix.mulVec,dotProduct,δ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] using h.symm

private theorem packetBankPadMatrix_permutation (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Keys v n) :
    packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) =
      (discardedPacketPadMatrix v n k).submatrix (Equiv.refl _) (terminalUnpermute v n π) := by
  rw [← packetBankPadMatrix_clear]
  ext a b
  simp only [packetBankPadMatrix, Matrix.of_apply, Matrix.submatrix_apply, Equiv.refl_apply]
  have h : b = (fun i => rawZIndex π (padComponents (Positions v) (k i)) (a i)) ↔
      terminalUnpermute v n π b =
        (fun i => rawZIndex (Equiv.refl _) (padComponents (Positions v) (k i)) (a i)) := by
    constructor
    · intro h
      funext i j
      have hEntry := congrFun (congrFun h i) (π.symm j)
      change b i (π.symm j) = (a i + (k i).1) (π (π.symm j)) at hEntry
      change b i (π.symm j) = (a i + (k i).1) j
      exact hEntry.trans (congrArg _ (π.apply_symm_apply j))
    · intro h
      funext i j
      have hEntry := congrFun (congrFun h i) (π j)
      change b i (π.symm (π j)) = (a i + (k i).1) (π j) at hEntry
      change b i j = (a i + (k i).1) (π j)
      exact (congrArg (b i) (π.symm_apply_apply j)).symm.trans hEntry
  exact if_congr h rfl rfl

/-- Averaging independent original X/Z packet pads erases the whole bank
even after the same hidden permutation acts on every packet. The private
reference marginal is preserved exactly for every input matrix. -/
theorem packetBankPadMatrix_permuted_average {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (ρ : Matrix (Bank v n × Ref) (Bank v n × Ref) ℂ) :
    (Fintype.card (Keys v n) : ℂ)⁻¹ •
      (∑ k : Keys v n, let P := packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) ⊗ₖ
          (1 : Matrix Ref Ref ℂ)
        P * ρ * Pᴴ) = liveReference (Bank v n) (traceExtracted ρ) := by
  let C := terminalUnpermute v n π
  let E := C.prodCongr (Equiv.refl Ref)
  let X := ρ.submatrix E.symm E.symm
  let A (k : Keys v n) := packetBankPadMatrix π (fun i => padComponents (Positions v) (k i)) ⊗ₖ
    (1 : Matrix Ref Ref ℂ)
  let P (k : Keys v n) := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
  have hρ : ρ = X.submatrix E E := by
    ext x y
    change ρ x y = ρ (E.symm (E x)) (E.symm (E y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hTerm (k : Keys v n) : A k * ρ * (A k)ᴴ = P k * X * (P k)ᴴ := by
    have hA : A k = (P k).submatrix (Equiv.refl _) E := by
      ext x y
      simp only [A,P,packetBankPadMatrix_permutation,Matrix.submatrix_apply,
        Equiv.refl_apply, E,Equiv.prodCongr_apply]
      rfl
    rw [hA,hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    rfl
  change (Fintype.card (Keys v n) : ℂ)⁻¹ • (∑ k, A k * ρ * (A k)ᴴ) = _
  simp only [hTerm]
  rw [discardedPacketPadMatrix_average]
  have hTrace : traceExtracted X = traceExtracted ρ := by
    ext r s
    change (∑ a : Bank v n, ρ (C.symm a,r) (C.symm a,s)) = ∑ a : Bank v n, ρ (a,r) (a,s)
    exact C.symm.sum_comp (fun a => ρ (a,r) (a,s))
  ext x y
  change (if x.1 = y.1 then (Fintype.card (Bank v n) : ℂ)⁻¹ * traceExtracted X x.2 y.2 else 0) =
    liveReference (Bank v n) (traceExtracted ρ) x y
  rw [hTrace]
  change (if x.1 = y.1 then (Fintype.card (Bank v n) : ℂ)⁻¹ * traceExtracted ρ x.2 y.2 else 0) =
    ((Fintype.card (Bank v n) : ℂ)⁻¹ * (1 : Matrix (Bank v n) (Bank v n) ℂ) x.1 y.1) * traceExtracted ρ x.2 y.2
  rw [Matrix.one_apply]
  split <;> simp

end QSampVerif.CCZInjection
