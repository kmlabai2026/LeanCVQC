import Theorems.Lem_QSampVerif_ProtocolPreparationCoinLaw
import Theorems.Lem_QSampVerif_CutAndChooseColors

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- The trap positions of one fixed-size original selection, written as
an ordinary subset of the physical copy index. -/
def originalRunSelectionFinset {n k : ℕ} (w : FixedSelection n k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w.val i = true)

private def originalRunSelectionEquiv (n k : ℕ) :
    FixedSelection n k ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) where
  toFun w := ⟨originalRunSelectionFinset w,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    unfold originalRunSelectionFinset
    rw [← selectionCount_eq_card]
    exact w.property⟩⟩
  invFun w := ⟨fun i => decide (i ∈ w.val),by
    rw [selectionCount_eq_card]
    have hSet : Finset.univ.filter (fun i => i ∈ w.val) = w.val := by ext i; simp
    simpa only [decide_eq_true_eq,hSet] using (Finset.mem_powersetCard.mp w.property).2⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    simp only [originalRunSelectionFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    cases w.val i <;> rfl
  right_inv w := by
    apply Subtype.ext
    ext i
    simp only [originalRunSelectionFinset,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]

private def originalRunComplementEquiv (n k : ℕ) (h : n = 2*k) :
    ↥((Finset.univ : Finset (Fin n)).powersetCard k) ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard k) where
  toFun w := ⟨Finset.univ \ w.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have hCount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ w.val)
    rw [(Finset.mem_powersetCard.mp w.property).2,Finset.card_univ,Fintype.card_fin] at hCount
    omega⟩⟩
  invFun w := ⟨Finset.univ \ w.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
    have hCount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ w.val)
    rw [(Finset.mem_powersetCard.mp w.property).2,Finset.card_univ,Fintype.card_fin] at hCount
    omega⟩⟩
  left_inv w := by apply Subtype.ext; ext i; simp
  right_inv w := by apply Subtype.ext; ext i; simp

private theorem originalPermutationSelection_expectation {n k : ℕ} (hk : k ≤ n) (f : FixedSelection n k → ℝ) :
    (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), f (permutationSelection hk π) =
      (n.choose k : ℝ)⁻¹ * ∑ w : FixedSelection n k, f w := by
  have hMeasure (w : FixedSelection n k) :
      (∑ π : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * permutationSelectionKernel hk π w) = (n.choose k : ℝ)⁻¹ := by
    simpa only [applyFiniteKernel,one_div] using congrFun (permutationSelection_uniform hk) w
  have hPoint (π : Equiv.Perm (Fin n)) :
      (n.factorial : ℝ)⁻¹ * f (permutationSelection hk π) =
        ∑ w : FixedSelection n k, ((n.factorial : ℝ)⁻¹ * permutationSelectionKernel hk π w) * f w := by
    simp [permutationSelectionKernel,mul_ite,ite_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  simp only [hPoint]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun w _ => by rw [← Finset.sum_mul,hMeasure])

/-- Holding the original order bit fixed, the exact encoded private job
word samples an independent uniform real subset and trap-color word.
The reader uses the actual decoded order, selection and colors. -/
theorem originalPreparationRun_rankColorAverage (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (read : Bool → Finset (Fin (k.copies ell)) → (Fin (k.copies ell) → Bool) → ℝ) :
    let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    let n := k.copies ell
    let size := k.realCopies ell
    let bank : Finset (Fin n) := Finset.univ
    let run (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :=
      preparationRunTapeFromWord k ell bits (List.ofFn (slot.encode bits ((fun _ => order),color) rank))
    (n.factorial : ℝ)⁻¹ * (∑ rank : Equiv.Perm (Fin n), ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool,
      read (run rank color).order (bank \ originalRunSelectionFinset (run rank color).trapMask) (run rank color).colors) =
    (∑ real ∈ bank.powersetCard size, ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, read order real color) /
      (bank.powersetCard size).card := by
  intro slot n size bank run
  have hSize : size ≤ n := by unfold size n PreparationTreeKind.copies; omega
  have hRun (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :
      read (run rank color).order (bank \ originalRunSelectionFinset (run rank color).trapMask) (run rank color).colors =
        read order (bank \ originalRunSelectionFinset (permutationSelection hSize rank)) color := by
    have hDecode := preparationRunTapeFromWord_decoded k ell bits (slot.encode bits ((fun _ => order),color) rank)
    dsimp only at hDecode
    rw [PreparationCoinSlot.decode_encode] at hDecode
    have hOrder : (run rank color).order = order := hDecode.1
    have hColors : (run rank color).colors = color := hDecode.2.1
    have hSelect : (run rank color).trapMask = permutationSelection hSize rank := hDecode.2.2
    rw [hOrder,hColors,hSelect]
  let payoff (real : Finset (Fin n)) := ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, read order real color
  simp only [hRun]
  change (n.factorial : ℝ)⁻¹ * ∑ rank : Equiv.Perm (Fin n), payoff (bank \ originalRunSelectionFinset (permutationSelection hSize rank)) = _
  have hAverage := originalPermutationSelection_expectation hSize (fun trap => payoff (bank \ originalRunSelectionFinset trap))
  rw [hAverage]
  have hCopies : n = 2*size := rfl
  let E := (originalRunSelectionEquiv n size).trans (originalRunComplementEquiv n size hCopies)
  have hShift := E.sum_comp (fun real => payoff real.val)
  change (∑ trap : FixedSelection n size, payoff (bank \ originalRunSelectionFinset trap)) =
    ∑ real : ↥(bank.powersetCard size), payoff real.val at hShift
  change (n.choose size : ℝ)⁻¹ * (∑ trap : FixedSelection n size, payoff (bank \ originalRunSelectionFinset trap)) =
    (∑ real ∈ bank.powersetCard size, payoff real) / (bank.powersetCard size).card
  rw [hShift,Finset.sum_coe_sort,div_eq_mul_inv,mul_comm]
  simp only [bank,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

/-- Charge the original rank and color average to the detected-copy
support, with a common nonnegative reference across the private choices. -/
theorem originalPreparationRun_rankColorTrapBound (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (support : Finset (Fin (k.copies ell))) (passes : Fin (k.copies ell) → Bool → Bool)
    (hReject : ∀ i ∈ support, ∃ color, passes i color = false) (reference : ℝ) (hRef : 0 ≤ reference)
    (mass : Equiv.Perm (Fin (k.copies ell)) → (Fin (k.copies ell) → Bool) → ℝ) :
    let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    let n := k.copies ell
    let _size := k.realCopies ell
    let _bank : Finset (Fin n) := Finset.univ
    let run (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :=
      preparationRunTapeFromWord k ell bits (List.ofFn (slot.encode bits ((fun _ => order),color) rank))
    (∀ rank color,
      mass rank color ≤ reference * if ∀ i ∈ originalRunSelectionFinset (run rank color).trapMask,
        passes i ((run rank color).colors i) = true then 1 else 0) →
    (n.factorial : ℝ)⁻¹ * (∑ rank : Equiv.Perm (Fin n), ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, mass rank color) ≤
      reference * (3/4 : ℝ)^support.card := by
  intro slot n size bank run hMass
  let reader (_ : Bool) (real : Finset (Fin n)) (color : Fin n → Bool) :=
    reference * if ∀ i ∈ bank \ real, passes i (color i) = true then 1 else 0
  have hRun (rank : Equiv.Perm (Fin n)) (color : Fin n → Bool) :
      mass rank color ≤ reader (run rank color).order (bank \ originalRunSelectionFinset (run rank color).trapMask)
        (run rank color).colors := by
    have hComp (u : Finset (Fin n)) : bank \ (bank \ u) = u := by ext i; simp [bank]
    simpa only [reader,hComp] using hMass rank color
  have hAvg := originalPreparationRun_rankColorAverage k ell bits order reader
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun rank _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun colors _ => hRun rank colors)) (by positivity))) (by positivity)).trans ?_
  rw [hAvg]
  have hColor (real : Finset (Fin n)) :
      ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, reader order real color = reference * trapColorsAllPass (bank \ real) passes := by
    unfold reader trapColorsAllPass
    rw [Fintype.card_fin,← Finset.mul_sum,mul_left_comm]
    apply congrArg (fun total : ℝ => reference * (((2 : ℝ)^n)⁻¹ * total))
    refine Finset.sum_congr rfl (fun color _ => ?_)
    apply congrArg (fun inst : Decidable (∀ i ∈ bank \ real, passes i (color i) = true) => @ite ℝ _ inst 1 0)
    exact Subsingleton.elim _ _
  change (∑ real ∈ bank.powersetCard size, ((2 : ℝ)^n)⁻¹ * ∑ color : Fin n → Bool, reader order real color) /
    (bank.powersetCard size).card ≤ _
  simp only [hColor,← Finset.mul_sum]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (cutAndChoose_trapColors_accept_le bank support size
    (by simp only [bank,Finset.card_univ,Fintype.card_fin]; rfl) (Finset.subset_univ _) passes hReject) hRef

end

end QSampVerif.HNTest.NativeMeasurement
