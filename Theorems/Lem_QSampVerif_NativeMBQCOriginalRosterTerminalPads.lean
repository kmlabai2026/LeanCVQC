import Theorems.Lem_QSampVerif_NativeMBQCOriginalDowngradeTransport
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalOrder

set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

/-- Both the published correction and its inverse are indexed by the
same original retained terminal rows, with arbitrary carried reference. -/
noncomputable def mbqcOriginalTerminalBankUndo {I S : Type*} [Fintype I] [DecidableEq S] (τ : I → ZMod 4) :
    Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ :=
  rowTensor (fun i => gateT ^ (-((τ i).val : ZMod 8)).val) ⊗ₖ (1 : Matrix S S ℂ)

/-- The joint native binary pad matrix on the original retained rows. -/
noncomputable def mbqcOriginalTerminalBankPauli {I S : Type*} [Fintype I]
    (key : I → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ) : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ :=
  rowTensor (fun i => pauliX ^ (key i).1.val * pauliZ ^ (key i).2.val) ⊗ₖ aux

/-- The complete published inverse preserves the joint reference
budget of arbitrary native responses on the retained roster. -/
theorem mbqcOriginalTerminalBankUndo_isometry {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (τ : I → ZMod 4) :
    (mbqcOriginalTerminalBankUndo (S := S) τ)ᴴ * mbqcOriginalTerminalBankUndo (S := S) τ = 1 := by
  let T (i : I) := gateT ^ (-((τ i).val : ZMod 8)).val
  have hAdj : (rowTensor T)ᴴ = rowTensor (fun i => (T i)ᴴ) := by
    ext x y
    simp only [rowTensor,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  change (rowTensor T ⊗ₖ (1 : Matrix S S ℂ))ᴴ * (rowTensor T ⊗ₖ (1 : Matrix S S ℂ)) = 1
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hAdj,rowTensor_mul,Matrix.one_mul]
  have hT (i : I) : (T i)ᴴ * T i = 1 := mbqcGateTPower_isometry _
  simp only [hT,rowTensor_one,Matrix.one_kronecker_one]

/-- All original terminal key downgrades leave the original clear
roster unchanged and put their public inverses in the ciphertext
operator, with arbitrary entangled spectators. -/
theorem mbqcOriginalTerminalBank_transport {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (key : I → Key) (aux : Matrix S S ℂ) :
    let τ := fun i => downgradeCommand (key i).1 (key i).2
    let p := fun i => ((key i).1,downgradePhase (key i).1 (key i).2)
    ∃ c : ℂ, ‖c‖ = 1 ∧ mbqcOriginalPadBank key aux =
      c • (mbqcOriginalTerminalBankUndo τ * mbqcOriginalTerminalBankPauli p aux) := by
  intro τ p
  let X (i : I) := gateT ^ (-((τ i).val : ZMod 8)).val
  let Z (i : I) := pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val
  choose a ha hA using fun i => nativeMBQCDowngrade_inverse (key i)
  have hLocal : (fun i => padXT (key i).1 (key i).2) = fun i => a i • (X i * Z i) := funext hA
  refine ⟨∏ i, a i,by simp only [Complex.norm_prod,ha,Finset.prod_const_one],?_⟩
  change rowTensor (fun i => padXT (key i).1 (key i).2) ⊗ₖ aux =
    (∏ i, a i) • ((rowTensor X ⊗ₖ (1 : Matrix S S ℂ)) * (rowTensor Z ⊗ₖ aux))
  rw [hLocal,rowTensor_smul,← Matrix.mul_kronecker_mul,Matrix.one_mul,rowTensor_mul,Matrix.smul_kronecker]

/-- The full joint original terminal downgrade cancels its common
phase even in a signed cross term and retains any original native
raw-response product in the two carried matrices. -/
theorem mbqcOriginalTerminalBank_cross {I S O : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (key : I → Key) (aux : Matrix S S ℂ) (G H : Matrix O ((I → Bool) × S) ℂ)
    (ρ : Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ) :
    let τ := fun i => downgradeCommand (key i).1 (key i).2
    let p := fun i => ((key i).1,downgradePhase (key i).1 (key i).2)
    let old := mbqcOriginalPadBank key aux
    let new := mbqcOriginalTerminalBankUndo τ * mbqcOriginalTerminalBankPauli p aux
    (G * old) * ρ * (H * old)ᴴ = (G * new) * ρ * (H * new)ᴴ := by
  intro τ p old new
  obtain ⟨c,hc,hOld⟩ := mbqcOriginalTerminalBank_transport key aux
  change old = c • new at hOld
  exact nativeMBQCCross_of_common_phase G H ρ old new c hc hOld

end QSampVerif
