import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTerminalPads
import Theorems.Lem_QSampVerif_GadgetPhysicalOneFault
import Theorems.Lem_QSampVerif_MBQCMeasuredKeyReindex

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation PauliBinary
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private theorem selectedRowPad_entry (x z : ZMod 2) (a b : Bool) :
    (pauliX ^ x.val * pauliZ ^ z.val) a b =
      if (if b then (1 : ZMod 2) else 0) = (if a then (1 : ZMod 2) else 0)+x then
        PauliBinary.sign (z * (if b then (1 : ZMod 2) else 0)) else 0 := by
  have hBit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases hBit x with rfl | rfl <;> rcases hBit z with rfl | rfl <;> cases a <;> cases b <;>
    simp [pauliX,pauliZ,Matrix.mul_apply,PauliBinary.sign,ZMod.val_one,show (1 : ZMod 2)+1 = 0 by decide]

private theorem selectedWordPad_entry {n : ℕ} (p : Fin n → ZMod 2 × ZMod 2) (x y : Qubits n) :
    (∏ i, (pauliX ^ (p i).1.val * pauliZ ^ (p i).2.val) (x i) (y i)) =
      wordPadMatrix ((fun i => (p i).1),(fun i => (p i).2)) ((bitsEquiv _).symm x) ((bitsEquiv _).symm y) := by
  let b (a : Qubits n) := (bitsEquiv n).symm a
  have hBits (a : Qubits n) (i : Fin n) : b a i = if a i then 1 else 0 := rfl
  rw [wordPadMatrix_entry]
  have hShift : b y = b x + (fun i => (p i).1) ↔ ∀ i, b y i = b x i+(p i).1 :=
    ⟨fun h i => congrFun h i,funext⟩
  simp only [selectedRowPad_entry,← hBits]
  by_cases h : ∀ i, b y i = b x i+(p i).1
  · rw [if_pos (hShift.mpr h)]
    rw [show (bitsEquiv n).symm y = b y from rfl]
    simp only [h,if_true,dotProduct,PauliBinary.sign_sum]
  · rw [if_neg (hShift.not.mpr h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The original selected terminal pad on the complete leaf register
acts as the exact ordered word pad on each resource leaf, keeping the
common separately carried reference. -/
theorem mbqcOriginalTerminalBankPauli_leafColumns
    {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
    (width : J → ℕ) (p : (Σ j, Fin (width j)) → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (columns : ∀ j, Word (width j) → ℂ) (η : S → ℂ) (x : ((Σ j, Fin (width j)) → Bool) × S) :
    let leafWord (b : (Σ j, Fin (width j)) → Bool) (j : J) := (bitsEquiv _).symm (fun i => b ⟨j,i⟩)
    let key (j : J) := ((fun i => (p ⟨j,i⟩).1),(fun i => (p ⟨j,i⟩).2))
    (mbqcOriginalTerminalBankPauli p aux *ᵥ
      (fun z => (∏ j, columns j (leafWord z.1 j)) * η z.2)) x =
      (∏ j, (wordPadMatrix (key j) *ᵥ columns j) (leafWord x.1 j)) * (aux *ᵥ η) x.2 := by
  intro leafWord key
  let E : ((Σ j, Fin (width j)) → Bool) ≃ ∀ j, Word (width j) :=
    (Equiv.piCurry (fun j : J => fun _ : Fin (width j) => Bool)).trans
      (Equiv.piCongrRight (fun j => (bitsEquiv (width j)).symm))
  have hWord (a : (Σ j, Fin (width j)) → Bool) : E a = leafWord a := rfl
  let term (u : ∀ j, Word (width j)) (r : S) :=
    (∏ j, wordPadMatrix (key j) (leafWord x.1 j) (u j) * columns j (u j)) * (aux x.2 r * η r)
  have hEntry (a : ((Σ j, Fin (width j)) → Bool) × S) :
      mbqcOriginalTerminalBankPauli p aux x a * ((∏ j, columns j (leafWord a.1 j)) * η a.2) =
        term (E a.1) a.2 := by
    simp only [mbqcOriginalTerminalBankPauli,Matrix.kroneckerMap_apply,rowTensor,Matrix.of_apply,
      Fintype.prod_sigma,hWord,term]
    have hRow (j : J) : (∏ i : Fin (width j), (pauliX ^ (p ⟨j,i⟩).1.val * pauliZ ^ (p ⟨j,i⟩).2.val)
        (x.1 ⟨j,i⟩) (a.1 ⟨j,i⟩)) = wordPadMatrix (key j) (leafWord x.1 j) (leafWord a.1 j) :=
      selectedWordPad_entry (fun i => p ⟨j,i⟩) (fun i => x.1 ⟨j,i⟩) (fun i => a.1 ⟨j,i⟩)
    simp only [hRow,Finset.prod_mul_distrib]
    ring
  simp only [Matrix.mulVec_apply,dotProduct,Matrix.row,hEntry,Fintype.sum_prod_type]
  rw [E.sum_comp (fun u => ∑ r : S, term u r)]
  rw [Fintype.prod_sum]
  simp only [term,← Finset.mul_sum,Finset.sum_mul]

end

end QSampVerif
