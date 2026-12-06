import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalCharacters
import Theorems.Lem_QSampVerif_NativeMBQCOriginalClearMass

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 11400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev B (I : Type*) := I → Bool

/-- The terminal gauge on one original copy. Its only controls are the
source charges on that copy's own original last-column vertices. -/
def mbqcOriginalTerminalCopyGauge {I : Type*} [Fintype I] (f : I → MBQCOriginalKeyCharacter) :
    Matrix (B I) (B I) ℂ :=
  rowTensor (fun i => anglePauli ((f i).2.val : ZMod 8) (decide (equatorParity (f i).1 = 1)))

/-- Whole-copy terminal character gauges leave the exact per-copy norm
unchanged on each original private decoded record. -/
theorem mbqcOriginalTerminalCopyGauge_mass {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → MBQCOriginalKeyCharacter) (u : B I → ℂ) :
    bornWeight (mbqcOriginalTerminalCopyGauge f *ᵥ u) = bornWeight u := by
  let M (i : I) := anglePauli ((f i).2.val : ZMod 8) (decide (equatorParity (f i).1 = 1))
  have hAdj : (rowTensor M)ᴴ = rowTensor (fun i => (M i)ᴴ) := by
    ext x y
    simp only [rowTensor,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  have hM (i : I) : (M i)ᴴ * M i = 1 := anglePauli_unitary _ _
  have hGram : (rowTensor M)ᴴ * rowTensor M = 1 := by
    rw [hAdj,rowTensor_mul]
    simp only [hM,rowTensor_one]
  exact bornWeight_isometry (rowTensor M) hGram u

/-- An original copy with all source charges zero keeps its native
terminal plaintext exactly, also when any other copy is charged. -/
theorem mbqcOriginalTerminalCopyGauge_zero {I : Type*} [Fintype I] [DecidableEq I] :
    mbqcOriginalTerminalCopyGauge (0 : I → MBQCOriginalKeyCharacter) = 1 := by
  have h : anglePauli (0 : ZMod 8) false = 1 := by
    unfold anglePauli
    rw [if_pos (by decide),if_neg (by decide)]
  change rowTensor (fun _ : I => anglePauli (0 : ZMod 8) false) = 1
  simp only [h,rowTensor_one]

private theorem tensorIdentity_mulVec {A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]
    (M : Matrix A A ℂ) (u : A → ℂ) (η : S → ℂ) :
    (M ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun p : A × S => u p.1 * η p.2) =
      fun p => (M *ᵥ u) p.1 * η p.2 := by
  funext ⟨a,s⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun t _ => (mul_assoc (M a t) (u t) (η s)).symm)

private theorem rowTensor_copyProduct {J : Type*} [Fintype J] [DecidableEq J]
    {I : J → Type*} [∀ j, Fintype (I j)] (M : (Σ j, I j) → Matrix Bool Bool ℂ)
    (u : ∀ j, B (I j) → ℂ) (x : B (Σ j, I j)) :
    (rowTensor M *ᵥ (fun y => ∏ j, u j (fun r => y ⟨j,r⟩))) x =
      ∏ j, (rowTensor (fun r => M ⟨j,r⟩) *ᵥ u j) (fun r => x ⟨j,r⟩) := by
  let e : (∀ j, B (I j)) ≃ B (Σ j, I j) := (Equiv.piCurry (fun (j : J) (_ : I j) => Bool)).symm
  let column (y : B (Σ j, I j)) := (∏ a, M a (x a) (y a)) * ∏ j, u j (fun r => y ⟨j,r⟩)
  let f (j : J) (v : B (I j)) := (∏ r, M ⟨j,r⟩ (x ⟨j,r⟩) (v r)) * u j v
  change (∑ y : B (Σ j, I j), column y) = ∏ j, ∑ v : B (I j), f j v
  rw [Fintype.prod_sum,← e.sum_comp column]
  apply Finset.sum_congr rfl
  intro v _
  change ((∏ a : Σ j, I j, M a (x a) (v a.1 a.2)) * ∏ j, u j (v j)) = _
  rw [Fintype.prod_sigma,← Finset.prod_mul_distrib]

/-- The terminal source gauge retains the exact factorization by original
raw copy, including arbitrary charged factors and the whole untouched
external spectator. It never acts across different copies' records. -/
theorem mbqcOriginalTerminalCharacterGauge_copyProduct {J S : Type*}
    [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
    {I : J → Type*} [∀ j, Fintype (I j)]
    (f : (Σ j, I j) → MBQCOriginalKeyCharacter) (u : ∀ j, B (I j) → ℂ) (η : S → ℂ) :
    let ψ (p : B (Σ j, I j) × S) := (∏ j, u j (fun r => p.1 ⟨j,r⟩)) * η p.2
    mbqcOriginalTerminalCharacterGauge f *ᵥ ψ =
      fun p => (∏ j, (mbqcOriginalTerminalCopyGauge (fun r => f ⟨j,r⟩) *ᵥ u j) (fun r => p.1 ⟨j,r⟩)) * η p.2 := by
  intro ψ
  let M (i : Σ j, I j) := anglePauli ((f i).2.val : ZMod 8) (decide (equatorParity (f i).1 = 1))
  let clear (x : B (Σ j, I j)) := ∏ j, u j (fun r => x ⟨j,r⟩)
  change (rowTensor M ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun p => clear p.1 * η p.2) = _
  rw [tensorIdentity_mulVec (rowTensor M) clear η]
  funext p
  exact congrArg (fun z => z * η p.2) (rowTensor_copyProduct M u p.1)

end

end QSampVerif
