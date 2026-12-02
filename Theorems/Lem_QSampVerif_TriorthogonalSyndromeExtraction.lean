import Theorems.Lem_QSampVerif_TriorthogonalSyndrome

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode
open scoped Matrix Classical

/-- Computational-label shift from the three X-check control ancillas. -/
def xCheckShift (b : Check) : Physical :=
  fun i => ∑ j, b j * xCheck j i

/-- Computational-label parity copied into the nine Z-check target ancillas. -/
def zCheckSyndrome (p : Physical) : Fin 9 → ZMod 2 :=
  fun c => zCheck c ⬝ᵥ p

/-- Pullback of the ordered syndrome extraction CNOT network. The X-check controls come
first in the physical forward network, followed by the Z-check targets. -/
def syndromePullback {Ref : Type*} (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  ψ (p + xCheckShift x) x (z + zCheckSyndrome p) r

private theorem codeword_split (l : Logical) (g : Check) (i : Fin 14) :
    codeword l g i = (∑ j : Fin 2, l j * generator (Fin.castAdd 3 j) i) + xCheckShift g i := by
  change (∑ j : Fin (2 + 3), Fin.addCases l g j * generator j i) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, xCheckShift, xCheck]

theorem codeword_add_xCheckShift (l : Logical) (g h : Check) :
    codeword l (g + h) = codeword l g + xCheckShift h := by
  funext i
  simp only [codeword_split, Pi.add_apply, xCheckShift, add_mul, Finset.sum_add_distrib,
    xCheck, add_assoc]

/-- A single outer block in exactly the same encoding convention as the Section 10
three-block transversal CCZ calculation. -/
noncomputable def encodeOuterBlock {Ref : Type*} (ψ : Logical → Ref → ℂ) (p : Physical) (r : Ref) : ℂ :=
  ∑ l : Logical, ∑ g : Check,
    if p = codeword l g then ((Real.sqrt 8)⁻¹ : ℝ) * ψ l r else 0

theorem encodeOuterBlock_xCheckShift {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (p : Physical) (r : Ref) (x : Check) :
    encodeOuterBlock ψ (p + xCheckShift x) r = encodeOuterBlock ψ p r := by
  unfold encodeOuterBlock
  apply Finset.sum_congr rfl
  intro l _
  let e := Equiv.addRight x
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro g _
  change (if p + xCheckShift x = codeword l (g + x) then _ else _) = _
  simp only [codeword_add_xCheckShift, add_right_cancel_iff]

theorem encodeOuterBlock_badZ_zero {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (p : Physical) (r : Ref) (h : zCheckSyndrome p ≠ 0) :
    encodeOuterBlock ψ p r = 0 := by
  unfold encodeOuterBlock
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro g _
  have hneq : p ≠ codeword l g := by
    intro he
    apply h
    funext a
    rw [he]
    exact zCheck_encodeRows a _
  exact if_neg hneq

/-- On arbitrary logical inputs entangled with a reference, the source's honest outer
syndrome CNOT network leaves the prepared plus/zero ancillas in product with the data. -/
theorem syndromePullback_honest {Ref : Type*} (ψ : Logical → Ref → ℂ)
    (xPlus : ℂ) (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) :
    syndromePullback (fun p _ z r => if z = 0 then xPlus * encodeOuterBlock ψ p r else 0)
      p x z r = if z = 0 then xPlus * encodeOuterBlock ψ p r else 0 := by
  unfold syndromePullback
  dsimp only
  rw [encodeOuterBlock_xCheckShift]
  by_cases h : zCheckSyndrome p = 0
  · rw [h, add_zero]
  · simp [encodeOuterBlock_badZ_zero ψ p r h]

/-- Phase label copied from the data into the X-basis check controls. -/
def xCheckPhase (p : Physical) : Check := fun c => xCheck c ⬝ᵥ p

private theorem zCheckSyndrome_add (a b : Physical) :
    zCheckSyndrome (a + b) = zCheckSyndrome a + zCheckSyndrome b := by
  funext c
  exact dotProduct_add _ _ _

private theorem xCheckShift_pairing (a : Physical) (x : Check) :
    a ⬝ᵥ xCheckShift x = xCheckPhase a ⬝ᵥ x := by
  simp only [dotProduct, xCheckShift, xCheckPhase, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The data Pauli before extraction, with no changes to ancillas. -/
noncomputable def dataPauli {Ref : Type*} (a b : Physical)
    (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  sign (b ⬝ᵥ (p + a)) * ψ (p + a) x z r

/-- The same data Pauli after propagation through the syndrome CNOT network. -/
noncomputable def propagatedSyndromePauli {Ref : Type*} (a b : Physical)
    (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  sign ((b ⬝ᵥ (p + a)) + (xCheckPhase b ⬝ᵥ x)) *
    ψ (p + a) x (z + zCheckSyndrome a) r

/-- Exact syndrome CNOT covariance. Every data-X flip contributes to each incident
Z-check target and every data-Z flip contributes to each incident X-check control. -/
theorem syndromePullback_dataPauli {Ref : Type*} (a b : Physical)
    (ψ : Physical → Check → (Fin 9 → ZMod 2) → Ref → ℂ)
    (p : Physical) (x : Check) (z : Fin 9 → ZMod 2) (r : Ref) :
    syndromePullback (dataPauli a b ψ) p x z r =
      propagatedSyndromePauli a b (syndromePullback ψ) p x z r := by
  have h (c : ZMod 2) : c + c = 0 := by decide +revert
  have hzz : zCheckSyndrome a + zCheckSyndrome a = 0 := funext fun c => h (zCheckSyndrome a c)
  have hz : z + zCheckSyndrome a + zCheckSyndrome (p + a) = z + zCheckSyndrome p := by
    rw [zCheckSyndrome_add]
    calc
      _ = z + zCheckSyndrome p + (zCheckSyndrome a + zCheckSyndrome a) := by abel
      _ = _ := by rw [hzz, add_zero]
  unfold syndromePullback dataPauli propagatedSyndromePauli
  dsimp only
  rw [hz, add_right_comm p (xCheckShift x) a, dotProduct_add, xCheckShift_pairing]

/-- Only the checks incident to the bad coordinate acquire a measurement bit flip. -/
theorem singleCoordinateSyndrome (i : Fin 14) (a b : ZMod 2) :
    (∀ c, zCheckSyndrome (Pi.single i a) c = zCheck c i * a) ∧
      (∀ c, xCheckPhase (Pi.single i b) c = xCheck c i * b) := by
  constructor
  · intro c
    simp [zCheckSyndrome, dotProduct, Pi.single_apply, mul_ite]
  · intro c
    simp [xCheckPhase, dotProduct, Pi.single_apply, mul_ite]

end QSampVerif.TriorthogonalCCZ
