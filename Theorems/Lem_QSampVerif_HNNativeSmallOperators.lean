import Theorems.Lem_QSampVerif_HNNativeObservablePlacement
import Theorems.Lem_QSampVerif_HNParityWithAuxiliaries
import Theorems.Lem_QSampVerif_NativeParityReflection

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private abbrev fit : 11 ≤ observableWidth := by decide
private abbrev activePrefix : Fin 11 ↪ Fin observableWidth := Fin.castLEEmb fit

abbrev conditionalFlag : Fin 11 := 9
abbrev squareFlag : Fin 11 := 10

private theorem auxiliarySeed_self {k : ℕ} (ψ : QState k) : auxiliarySeed (Nat.le_refl k) ψ = ψ := by
  funext x
  apply if_pos
  intro j hj
  exact False.elim ((Nat.not_le_of_lt j.isLt) hj)

private theorem embed_same {n : ℕ} (C : Layered n) :
    Steane.embedCircuit (Fin.castLEEmb (Nat.le_refl n)) C = C := by
  unfold Steane.embedCircuit
  calc
    _ = C.map id := by
      apply List.map_congr_left
      intro l _
      calc
        _ = l.map id := by
          apply List.map_congr_left
          intro i _
          cases i <;> rfl
        _ = l := List.map_id l
    _ = C := List.map_id C

private theorem liftCircuit_run (C : Layered 11) (ψ : QState 11) :
    runLayered (Steane.embedCircuit activePrefix C) (auxiliarySeed fit ψ) =
      auxiliarySeed fit (nativeSeedMatrix (Nat.le_refl 11) C *ᵥ ψ) := by
  rw [runEmbedded_auxiliarySeed (Nat.le_refl 11) fit, nativeSeedMatrix_mulVec,
    auxiliarySeed_self, embed_same]

private theorem seed_at_basis {n k : ℕ} (h : k ≤ n) (ψ : QState k) (x : Qubits k) :
    auxiliarySeed h ψ (auxiliaryBasis h x) = ψ x := by
  exact (if_pos (auxiliaryBasis_clean h x)).trans
    (congrArg ψ (funext (Steane.replaceBits_inside (Fin.castLEEmb h) (fun _ => false) x)))

private theorem observableMatrix_eq_of_basis (q : Observable 9) (M : Matrix (Qubits 11) (Qubits 11) ℂ)
    (h : ∀ (ψ : QState 11) (x : Qubits 11),
      runLayer (observableWord q) (auxiliarySeed fit ψ) (auxiliaryBasis fit x) = (M *ᵥ ψ) x) :
    observableMatrix q = M := by
  ext x i
  have hNative := h (Pi.single i 1) x
  change runLayered [observableWord q] (auxiliarySeed fit (Pi.single i 1)) (auxiliaryBasis fit x) =
      (M *ᵥ Pi.single i 1) x at hNative
  rw [← nativeSeedMatrix_apply, Matrix.mulVec_single_one] at hNative
  exact hNative

theorem matrix_eq_via_mulVec {A B : Type*} [Fintype B] [DecidableEq B] (M N : Matrix A B ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext a i
  have Hv := h (Pi.single i 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at Hv
  exact congrFun Hv a

/-- Exact live single-site Pauli words for either auxiliary half. -/
def sourceAuxX (i : Fin 11) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  nativeSeedMatrix (Nat.le_refl 11) [[.x i]]

def sourceAuxZ (i : Fin 11) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  nativeSeedMatrix (Nat.le_refl 11) [[.s i, .s i]]

theorem sourceAuxX_mulVec (i : Fin 11) (ψ : QState 11) (x : Qubits 11) :
    (sourceAuxX i *ᵥ ψ) x = ψ (Function.update x i (!x i)) := by
  rw [sourceAuxX, nativeSeedMatrix_mulVec, auxiliarySeed_self]
  exact x_apply_update i ψ x

theorem sourceAuxZ_mulVec (i : Fin 11) (ψ : QState 11) (x : Qubits 11) :
    (sourceAuxZ i *ᵥ ψ) x = answerSign (x i) * ψ x := by
  rw [sourceAuxZ, nativeSeedMatrix_mulVec, auxiliarySeed_self]
  change (Instr.s i).apply ((Instr.s i).apply ψ) x = _
  rw [nativePhaseGate_run, nativePhaseGate_run]
  cases h : x i <;> simp [answerSign, ← mul_assoc, Complex.I_mul_I]

private theorem liftAuxX (i : Fin 11) (ψ : QState 11) :
    (Instr.x (activePrefix i)).apply (auxiliarySeed fit ψ) = auxiliarySeed fit (sourceAuxX i *ᵥ ψ) :=
  liftCircuit_run [[.x i]] ψ

private theorem liftAuxZ (i : Fin 11) (ψ : QState 11) :
    runLayer [.s (activePrefix i), .s (activePrefix i)] (auxiliarySeed fit ψ) = auxiliarySeed fit (sourceAuxZ i *ᵥ ψ) :=
  liftCircuit_run [[.s i, .s i]] ψ

private theorem parityAction_seed (p : ParityLabel 9) (ψ : QState 11) :
    parityAction p (auxiliarySeed fit ψ) = auxiliarySeed fit (parityWithAux p.1 p.2 *ᵥ ψ) := by
  obtain ⟨b, m⟩ := p
  have h := runEmbedded_auxiliarySeed (by decide : 9 ≤ 11) fit [parityWord (b, m)] ψ
  exact h.trans (congrArg (auxiliarySeed fit) (parityWithAux_run b m ψ))

theorem observableMatrix_parity (p : ParityLabel 9) :
    observableMatrix (.small (.parity p)) = parityWithAux p.1 p.2 :=
  observableMatrix_eq_of_run _ _ (parityAction_seed p)

theorem observableMatrix_flagX : observableMatrix (.small .auxiliaryX) = sourceAuxX conditionalFlag :=
  observableMatrix_eq_of_run _ _ (liftAuxX conditionalFlag)

theorem observableMatrix_flagZ : observableMatrix (.small .auxiliaryZ) = sourceAuxZ conditionalFlag :=
  observableMatrix_eq_of_run _ _ (liftAuxZ conditionalFlag)

theorem observableMatrix_squareX (a b : Small 9) :
    observableMatrix (.magic a b 0 0) = sourceAuxX squareFlag :=
  observableMatrix_eq_of_run _ _ (liftAuxX squareFlag)

theorem observableMatrix_squareZ (a b : Small 9) :
    observableMatrix (.magic a b 1 1) = sourceAuxZ squareFlag :=
  observableMatrix_eq_of_run _ _ (liftAuxZ squareFlag)

theorem observableMatrix_productX (p : ParityLabel 9) :
    observableMatrix (.small (.productX p)) = parityWithAux p.1 p.2 * sourceAuxX conditionalFlag := by
  apply observableMatrix_eq_of_run
  intro ψ
  funext x
  change runLayer (smallWord (.productX p)) (auxiliarySeed fit ψ) x =
    auxiliarySeed fit ((parityWithAux p.1 p.2 * sourceAuxX conditionalFlag) *ᵥ ψ) x
  rw [smallProductX_run]
  rw [show (Instr.x conjugationWire).apply (auxiliarySeed fit ψ) = _ from liftAuxX conditionalFlag ψ,
    parityAction_seed, Matrix.mulVec_mulVec]

/-- The preserved flag chooses a diagonal block of the actual reflection. -/
def conditionalParity (a b : ParityLabel 9) : Matrix (Qubits 11) (Qubits 11) ℂ :=
  Matrix.of fun x y => if x conditionalFlag then parityWithAux b.1 b.2 x y else parityWithAux a.1 a.2 x y

theorem observableMatrix_conditional (a b : ParityLabel 9) :
    observableMatrix (.small (.conjugate a b)) = conditionalParity a b := by
  apply observableMatrix_eq_of_basis
  intro ψ x
  let y := auxiliaryBasis fit x
  have hScratch : y conjugationScratch = false := auxiliaryBasis_clean fit x _ (by decide)
  have hFlag : y conjugationWire = x conditionalFlag :=
    Steane.replaceBits_inside activePrefix (fun _ => false) x conditionalFlag
  change runLayer (smallWord (.conjugate a b)) (auxiliarySeed fit ψ) y = _
  rw [smallConjugate_run a b _ _ hScratch, parityAction_seed a, parityAction_seed b, hFlag]
  change (if x conditionalFlag then auxiliarySeed fit (parityWithAux b.1 b.2 *ᵥ ψ) (auxiliaryBasis fit x)
    else auxiliarySeed fit (parityWithAux a.1 a.2 *ᵥ ψ) (auxiliaryBasis fit x)) = _
  rw [seed_at_basis, seed_at_basis]
  cases hx : x conditionalFlag <;> simp [conditionalParity, Matrix.mulVec, dotProduct, hx]

theorem sourceAuxX_square (i : Fin 11) : sourceAuxX i * sourceAuxX i = 1 := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, sourceAuxX_mulVec, sourceAuxX_mulVec,
    Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]

theorem sourceAuxZ_square (i : Fin 11) : sourceAuxZ i * sourceAuxZ i = 1 := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, sourceAuxZ_mulVec, sourceAuxZ_mulVec]
  cases x i <;> simp [answerSign]

private theorem unitary_reflection_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hS : A * A = 1) : Aᴴ = A := by
  calc
    _ = Aᴴ * (A * A) := by rw [hS, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]

theorem sourceAuxX_hermitian (i : Fin 11) : (sourceAuxX i)ᴴ = sourceAuxX i :=
  unitary_reflection_hermitian _ (nativeSeedMatrix_isometry _ _) (sourceAuxX_square i)

theorem sourceAuxZ_hermitian (i : Fin 11) : (sourceAuxZ i)ᴴ = sourceAuxZ i :=
  unitary_reflection_hermitian _ (nativeSeedMatrix_isometry _ _) (sourceAuxZ_square i)

theorem sourceAux_anticommute (i : Fin 11) : sourceAuxX i * sourceAuxZ i = -(sourceAuxZ i * sourceAuxX i) := by
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec,
    sourceAuxZ_mulVec, sourceAuxZ_mulVec, sourceAuxX_mulVec, Function.update_self]
  cases x i <;> simp [answerSign]

theorem parityWithAux_commutes_Z (p : ParityLabel 9) (i : Fin 11) (hi : 9 ≤ i.val) :
    Commute (parityWithAux p.1 p.2) (sourceAuxZ i) := by
  show parityWithAux p.1 p.2 * sourceAuxZ i = sourceAuxZ i * parityWithAux p.1 p.2
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxZ_mulVec]
  change (∑ y, parityWithAux p.1 p.2 x y * (sourceAuxZ i *ᵥ ψ) y) =
    answerSign (x i) * (∑ y, parityWithAux p.1 p.2 x y * ψ y)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sourceAuxZ_mulVec]
  by_cases h : x i = y i
  · rw [h]
    ring
  · simp only [parityWithAux_aux_ne p.1 p.2 x y i hi h, zero_mul, mul_zero]

theorem parityWithAux_commutes_X (p : ParityLabel 9) (i : Fin 11) (hi : 9 ≤ i.val) :
    Commute (parityWithAux p.1 p.2) (sourceAuxX i) := by
  show parityWithAux p.1 p.2 * sourceAuxX i = sourceAuxX i * parityWithAux p.1 p.2
  let f (x : Qubits 11) := Function.update x i (!x i)
  have hInv (x : Qubits 11) : f (f x) = x := by
    unfold f
    rw [Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self]
  let e : Qubits 11 ≃ Qubits 11 := ⟨f, f, hInv, hInv⟩
  apply matrix_eq_via_mulVec
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAuxX_mulVec]
  change (∑ y, parityWithAux p.1 p.2 x y * (sourceAuxX i *ᵥ ψ) y) =
    ∑ y, parityWithAux p.1 p.2 (e x) y * ψ y
  have he (y : Qubits 11) : (sourceAuxX i *ᵥ ψ) y = ψ (e y) := sourceAuxX_mulVec i ψ y
  simp_rw [he]
  change (∑ y, parityWithAux p.1 p.2 x y * ψ (e y)) = ∑ y, parityWithAux p.1 p.2 (e x) y * ψ y
  rw [← e.sum_comp (fun y => parityWithAux p.1 p.2 (e x) y * ψ y)]
  apply Finset.sum_congr rfl
  intro y _
  have hs : parityWithAux p.1 p.2 (e x) (e y) = parityWithAux p.1 p.2 x y :=
    parityWithAux_flip_aux p.1 p.2 x y i hi
  rw [hs]

end

end QSampVerif.HNTest.NativeMeasurement
