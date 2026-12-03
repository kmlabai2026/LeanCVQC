import Theorems.Lem_QSampVerif_MBQCPrivateRecordFactors
import Theorems.Lem_QSampVerif_MBQCCopyReplay
import Theorems.Lem_QSampVerif_CutAndChooseColors

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms
open scoped Matrix Kronecker Classical

noncomputable section

/-- The horizontal measured-register Pauli in the binary convention. -/
def measuredTrapPauli (flip sign : Bool) : Matrix Bool Bool ℂ :=
  pauliX ^ flip.toNat * pauliZ ^ sign.toNat

theorem measuredTrapPauli_mulVec {R : Type*} [Fintype R] [DecidableEq R] (flip sign : Bool)
    (ψ : (Bool × R) → ℂ) (b : Bool) (r : R) :
    ((measuredTrapPauli flip sign ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (b,r) =
      (if sign && xor b flip then (-1 : ℂ) else 1) * ψ (xor b flip,r) := by
  cases flip <;> cases sign <;> cases b <;>
    simp [measuredTrapPauli, pauliX, pauliZ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply]

/-- An X component of the isolated measured Pauli flips the honest
checked trap's raw bit, so the original verifier accepts none of this
branch. The reference index and surviving ciphertext are unrestricted. -/
theorem horizontalCiphertext_measuredPauli_trap_zero (left right : MBQCPadWord.Key)
    (mask report sign : Bool) (q : Bool)
    (hAccepted : (mbqcHorizontalResult (.trap true) left right mask report).2 = true) :
    ((measuredTrapPauli true sign ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
      horizontalCiphertext true left.1 right.1 (mask.toNat : ZMod 2) left.2 right.2) (report,q) = 0 := by
  have hReport : report = mask := by simpa [mbqcHorizontalResult] using hAccepted
  subst report
  rw [measuredTrapPauli_mulVec, horizontalCiphertext_trap_wrong_zero, mul_zero]
  cases mask <;> decide

/-- The real verifier's per-copy trap check reads every measured vertex in
its chosen color and tests exactly the corresponding decoded bit. -/
theorem mbqcCopyReplay_accepts_iff_decodedTrapColor (B : MBQCCopyReplay) (cols : ℕ)
    (color : Bool) (hTrap : B.choice = .trap color) :
    B.accepts cols = true ↔ ∀ row < B.rows, ∀ col < cols - 1,
      decide ((row+col)%2 = 1) = color → xor (B.report row col) (B.mask row col) = false := by
  rw [MBQCCopyReplay.accepts, List.all_eq_true]
  constructor
  · intro h row hr col hc hColor
    have hm : (row,col) ∈ (List.range (cols-1)).flatMap
        (fun column => (List.range B.rows).map fun row => (row,column)) :=
      List.mem_flatMap.mpr ⟨col,List.mem_range.mpr hc,List.mem_map.mpr ⟨row,List.mem_range.mpr hr,rfl⟩⟩
    have hRead := h (row,col) hm
    have he : B.report row col = B.mask row col := by
      simpa [hTrap,MBQCCopyChoice.mode,hColor,mbqcHorizontalResult] using hRead
    cases h : B.mask row col <;> simp [he,h]
  · intro h p hp
    obtain ⟨col,hc,hs⟩ := List.mem_flatMap.mp hp
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hs
    by_cases hColor : decide ((row+col)%2 = 1) = color
    · have hDec := h row (List.mem_range.mp hr) col (List.mem_range.mp hc) hColor
      have he : B.report row col = B.mask row col := by
        cases hR : B.report row col <;> cases hM : B.mask row col <;> simp_all
      simp [mbqcHorizontalResult,MBQCCopyChoice.mode,hTrap,hColor,he]
    · simp [mbqcHorizontalResult,MBQCCopyChoice.mode,hTrap,hColor]

/-- A local recorded Pauli branch can pass only when every tested vertex's
fixed binary flip passes its actual trap check. Earlier private outcomes
are carried in the record, with the same support condition on both sides. -/
theorem decodedCopyVector_trapColor_zero {V D A : Type*} [DecidableEq V]
    (measured : Finset V) (color flip : V → Bool) (chosen : Bool)
    (read : D → V → Bool) (branch : D → A → ℂ) (pass : D → Bool)
    (hRead : ∀ d a, branch d a ≠ 0 → ∀ v ∈ measured, color v = chosen → read d v = flip v)
    (hPass : ∀ d, pass d = true → ∀ v ∈ measured, color v = chosen → read d v = false)
    (hRejected : ¬ acceptsTrapColor measured color flip chosen) : decodedCopyVector pass branch = 0 := by
  funext p
  rcases p with ⟨d,a⟩
  by_cases hp : pass d = true
  · simp only [decodedCopyVector,hp,if_true,Pi.zero_apply]
    by_contra hNonzero
    apply hRejected
    intro v hv hc
    exact (hRead d a hNonzero v hv hc).symm.trans (hPass d hp v hv hc)
  · simp [decodedCopyVector,hp]

private abbrev BitWord := Fin 1 → ZMod 2

/-- The trap version has no plaintext X feedback. The decoded record
is the row selected after the isolated Pauli on the measured qubit. -/
def trapDecodedPauliBranch {A : Type*} (q : BitWord × BitWord) (u : BitWord × A → ℂ) (d : BitWord) (a : A) : ℂ :=
  PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) * u (d+q.1,a)

theorem bornWeight_trapDecodedPauliRecord_le {A : Type*} [Fintype A]
    (q : BitWord × BitWord) (u : BitWord × A → ℂ) (pass : BitWord → Bool) :
    bornWeight (decodedCopyVector pass (trapDecodedPauliBranch q u)) ≤ bornWeight u := by
  let shift := (Equiv.addRight q.1).prodCongr (Equiv.refl A)
  have hSign (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
    by_cases hb : b = 0 <;> simp [PauliBinary.sign,hb]
  rw [bornWeight, bornWeight]
  calc
    _ ≤ ∑ p : BitWord × A, ‖u (shift p)‖ ^ 2 := by
      apply Finset.sum_le_sum
      rintro ⟨d,a⟩ _
      cases h : pass d <;> simp [decodedCopyVector,h,trapDecodedPauliBranch,shift,hSign]
    _ = _ := shift.sum_comp (fun p : BitWord × A => ‖u p‖ ^ 2)

/-- If the plaintext tested trap was the zero ket in the measured basis,
its accepted decoded record vanishes for every X-like Pauli. -/
theorem trapDecodedPauliBranch_checked_zero {A : Type*} (q : BitWord × BitWord)
    (u : BitWord × A → ℂ) (hPlain : ∀ d a, d ≠ 0 → u (d,a) = 0) (hFlip : q.1 ≠ 0) :
    decodedCopyVector (fun d : BitWord => decide (d = 0)) (trapDecodedPauliBranch q u) = 0 := by
  funext p
  rcases p with ⟨d,a⟩
  by_cases hd : d = 0
  · subst d
    simp [decodedCopyVector,trapDecodedPauliBranch,hPlain q.1 a hFlip]
  · simp [decodedCopyVector,hd]

private theorem trapBranch_factor {A B : Type*} [Fintype A]
    (C : BitWord × BitWord → Matrix B A ℂ) (P : Matrix A A ℂ) (ψ : BitWord × A → ℂ)
    (d : BitWord) (q : BitWord × BitWord) :
    Distillation.retainedDecodedPauliBranch C d q *ᵥ (((1 : Matrix BitWord BitWord ℂ) ⊗ₖ P) *ᵥ ψ) =
      (C q * P) *ᵥ trapDecodedPauliBranch q ψ d := by
  rw [retainedDecodedPauliBranch_mulVec]
  simp_rw [identity_kronecker_mulVec_fiber]
  change PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) • (C q *ᵥ (P *ᵥ fun x => ψ (d+q.1,x))) =
    (C q * P) *ᵥ (PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) • fun a => ψ (d+q.1,a))
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Exact original-mask average for a horizontal trap after its public
basis change. Both cross sides have the same decoded record, and the
ciphertext factors retain any raw report or residual output registers. -/
theorem trap_retainedReport_copyRecord_cross {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (M N : Matrix (BitWord × B) (BitWord × A) ℂ) (P : Matrix A A ℂ)
    (ψ φ : BitWord × A → ℂ) (pass : BitWord → Bool) :
    let raw D d p := Distillation.retainedPaddedBranch D d p * ((1 : Matrix BitWord BitWord ℂ) ⊗ₖ P)
    let L q := Distillation.measuredPauliCoeff M q * P
    let K q := Distillation.measuredPauliCoeff N q * P
    let u q := decodedCopyVector pass (trapDecodedPauliBranch q ψ)
    let v q := decodedCopyVector pass (trapDecodedPauliBranch q φ)
    (Fintype.card (BitWord × BitWord) : ℂ)⁻¹ • (∑ p : BitWord × BitWord, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : BitWord × BitWord, L q * traceExtracted (Matrix.vecMulVec (u q) (star (v q))) * (K q)ᴴ := by
  have h := Distillation.retainedReport_cross_feedback M N (Matrix.vecMulVec ψ (star φ)) (fun _ => P)
    (fun _ => 1) (fun _ => norm_one) (Finset.univ.filter (fun d => pass d))
  dsimp only at h ⊢
  simp only [one_smul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  rw [← traceExtracted_decodedCopyVector_apply_cross, traceExtracted_decodedCopyVector_cross, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, trapBranch_factor, trapBranch_factor]
  · rfl

end

end QSampVerif.TrapCopy
