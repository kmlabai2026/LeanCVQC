import Theorems.Lem_QSampVerif_CCZRegisterPadTransport
import Theorems.Lem_QSampVerif_PauliSecrecy

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Kronecker Classical

private abbrev Width (v : ℕ) := 3 * 7 ^ v
private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev PacketBank (v n : ℕ) := Fin n → Report v
private abbrev PadBank (v n : ℕ) := Fin n → Report v × Report v

/-- Flatten the discarded physical packet bank with no wire reordering
within any packet. -/
def discardedPacketWord (v n : ℕ) : PacketBank v n ≃ Word (n * Width v) where
  toFun p j :=
    let i := (finProdFinEquiv : Fin n × Fin (Width v) ≃ Fin (n * Width v)).symm j
    useReportWord v (p i.1) i.2
  invFun w j := (useReportWord v).symm (fun i => w (finProdFinEquiv (j,i)))
  left_inv p := by
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    funext j
    simp only [Prod.eta, Equiv.apply_symm_apply]

private theorem discardedPacketWord_add (v n : ℕ) (p q : PacketBank v n) :
    discardedPacketWord v n (p+q) = discardedPacketWord v n p + discardedPacketWord v n q := rfl

private theorem discardedPacketWord_dot (v n : ℕ) (p q : PacketBank v n) :
    discardedPacketWord v n p ⬝ᵥ discardedPacketWord v n q = ∑ i, p i ⬝ᵥ q i := by
  let e : Fin n × Fin (Width v) ≃ Fin (n * Width v) := finProdFinEquiv
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => (discardedPacketWord v n p) j * (discardedPacketWord v n q) j),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [discardedPacketWord, Equiv.coe_fn_mk, e, Equiv.symm_apply_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm (fun j => p i j * q i j)

/-- The independently sampled pairs of original X and Z masks on these
discarded packets are exactly a single independent full Pauli pad. -/
def discardedPadEquiv (v n : ℕ) : PadBank v n ≃ Word (n*Width v) × Word (n*Width v) where
  toFun k := (discardedPacketWord v n (fun j => (k j).1),discardedPacketWord v n (fun j => (k j).2))
  invFun p j := ((discardedPacketWord v n).symm p.1 j,(discardedPacketWord v n).symm p.2 j)
  left_inv k := by funext j; simp only [Equiv.symm_apply_apply, Prod.eta]
  right_inv p := by simp only [Equiv.apply_symm_apply, Prod.eta]

/-- The literal pad operator of the discarded lower packets before averaging. -/
noncomputable def discardedPacketPadMatrix (v n : ℕ) (k : PadBank v n) :
    Matrix (PacketBank v n) (PacketBank v n) ℂ :=
  let b := discardedPadEquiv v n k
  (binaryPad b.1 b.2).submatrix (discardedPacketWord v n) (discardedPacketWord v n)

private theorem sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha, PauliBinary.sign_add, ih]

theorem discardedPacketPadMatrix_apply (v n : ℕ) (k : PadBank v n)
    (ψ : PacketBank v n → ℂ) (out : PacketBank v n) :
    (discardedPacketPadMatrix v n k *ᵥ ψ) out =
      applyPacketPads (Equiv.refl _) (fun i => padComponents (Positions v) (k i))
        (fun x (_ : Unit) => ψ x) out () := by
  change (∑ x : PacketBank v n, (if discardedPacketWord v n x =
      discardedPacketWord v n out + discardedPacketWord v n (fun i => (k i).1)
    then PauliBinary.sign (discardedPacketWord v n (fun i => (k i).2) ⬝ᵥ discardedPacketWord v n x)
    else 0) * ψ x) = _
  rw [← discardedPacketWord_add]
  simp only [(discardedPacketWord v n).injective.eq_iff, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, discardedPacketWord_dot, sign_sum]
  rfl

/-- Deleting the original lower-track pad keys replaces the entire discarded
packet bank with an independent maximally mixed state, before the outer
ciphertext residual acts. This holds on all joint input operators. -/
theorem discardedPacketPadMatrix_average {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (ρ : Matrix (PacketBank v n × Ref) (PacketBank v n × Ref) ℂ) :
    (Fintype.card (PadBank v n) : ℂ)⁻¹ •
      (∑ k : PadBank v n, let P := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
        P * ρ * Pᴴ) =
      Matrix.of fun x y => if x.1 = y.1 then (Fintype.card (PacketBank v n) : ℂ)⁻¹ *
        ∑ a : PacketBank v n, ρ (a,x.2) (a,y.2)
      else 0 := by
  let E := discardedPadEquiv v n
  let W := discardedPacketWord v n
  let e := W.prodCongr (Equiv.refl Ref)
  let τ := ρ.submatrix e.symm e.symm
  let average := fun (k : Word (n*Width v) × Word (n*Width v)) =>
    let P := binaryPad k.1 k.2 ⊗ₖ (1 : Matrix Ref Ref ℂ)
    P * τ * Pᴴ
  have hρ : ρ = τ.submatrix e e := by
    simp [τ, Matrix.submatrix_submatrix]
  have hf (k : PadBank v n) :
      (discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ *
        (discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ))ᴴ = (average (E k)).submatrix e e := by
    let P := binaryPad (E k).1 (E k).2 ⊗ₖ (1 : Matrix Ref Ref ℂ)
    change P.submatrix e e * ρ * (P.submatrix e e)ᴴ = (P * τ * Pᴴ).submatrix e e
    rw [hρ, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp_rw [hf]
  have hs := Equiv.sum_comp E (fun k => (average k).submatrix e e)
  rw [hs, Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul, ← pow_two, ← one_div,
    Fintype.sum_prod_type]
  have hAvg := pauli_one_time_pad_secrecy τ
  ext a b
  have hEntry := congrArg (fun M => M (e a) (e b)) hAvg
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply] at hEntry ⊢
  change (1 / (Fintype.card (Word (n*Width v)) : ℂ)^2) •
      (∑ x : Word (n*Width v), ∑ z : Word (n*Width v), average (x,z) (e a) (e b)) =
      (if W a.1 = W b.1 then 1 / (Fintype.card (Word (n*Width v)) : ℂ) *
        ∑ x : Word (n*Width v), τ (x,a.2) (x,b.2) else 0) at hEntry
  simp only [W.injective.eq_iff] at hEntry
  have hSum : (∑ x : Word (n*Width v), τ (x,a.2) (x,b.2)) =
      ∑ x : PacketBank v n, ρ (x,a.2) (x,b.2) := by
    rw [← Equiv.sum_comp W (fun x => τ (x,a.2) (x,b.2))]
    apply Finset.sum_congr rfl
    intro x _
    change ρ (e.symm (e (x,a.2))) (e.symm (e (x,b.2))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hSum] at hEntry
  rw [Fintype.card_congr W, ← one_div]
  exact hEntry


/-- Prepare a concrete basis label of the discarded bank in the outer
operator with the surviving reference untouched. -/
def discardedBasisInclusion {A R : Type*} [DecidableEq A] [DecidableEq R] (a : A) :
    Matrix (A × R) R ℂ :=
  Matrix.of fun x y => if x.1 = a ∧ x.2 = y then 1 else 0

private theorem discardedBasisInclusion_entry {A R : Type*} [Fintype R]
    [DecidableEq A] [DecidableEq R] (a : A) (ρ : Matrix R R ℂ) (x y : A × R) :
    (discardedBasisInclusion (R := R) a * ρ * (discardedBasisInclusion (R := R) a)ᴴ) x y =
      if x.1 = a ∧ y.1 = a then ρ x.2 y.2 else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discardedBasisInclusion, Matrix.of_apply]
  by_cases hx : x.1 = a <;> by_cases hy : y.1 = a <;>
    simp [hx, hy, ite_mul, mul_ite]

/-- The normalized discarded factor can be represented by outer basis
labels, each with the same normalized reference weight. -/
theorem sum_discardedBasisInclusions {A R : Type*} [Fintype A] [Fintype R]
    [DecidableEq A] [DecidableEq R] (ρ : Matrix R R ℂ) :
    (∑ a : A, discardedBasisInclusion (R := R) a * ρ * (discardedBasisInclusion (R := R) a)ᴴ) =
      (1 : Matrix A A ℂ) ⊗ₖ ρ := by
  ext x y
  simp only [Matrix.sum_apply, discardedBasisInclusion_entry]
  change _ = (1 : Matrix A A ℂ) x.1 y.1 * ρ x.2 y.2
  rw [Matrix.one_apply]
  by_cases h : x.1 = y.1
  · simp [h]
  · rw [if_neg h, zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    have ha : ¬ (x.1 = a ∧ y.1 = a) := fun hf => h (hf.1.trans hf.2.symm)
    rw [if_neg ha]

/-- Removing the discarded output keys gives an explicit basis-averaged
ciphertext operator with the surviving plaintext input kept under its pad. -/
theorem discardedPacketPadMatrix_sharedResidual {B Ref : Type*}
    [Fintype Ref] [DecidableEq Ref] (v n : ℕ)
    (ρ : Matrix (PacketBank v n × Ref) (PacketBank v n × Ref) ℂ)
    (G : Matrix B (PacketBank v n × Ref) ℂ) :
    let σ := Matrix.of fun a b : Ref => ∑ x : PacketBank v n, ρ (x,a) (x,b)
    (Fintype.card (PadBank v n) : ℂ)⁻¹ •
      (∑ k : PadBank v n, let P := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
        G * (P * ρ * Pᴴ) * Gᴴ) =
    (Fintype.card (PacketBank v n) : ℂ)⁻¹ •
      (∑ a : PacketBank v n, let R : Matrix B Ref ℂ := G * (discardedBasisInclusion (R := Ref) a)
        R * σ * Rᴴ) := by
  let σ : Matrix Ref Ref ℂ := Matrix.of fun a b => ∑ x : PacketBank v n, ρ (x,a) (x,b)
  let T (k : PadBank v n) := let P := discardedPacketPadMatrix v n k ⊗ₖ (1 : Matrix Ref Ref ℂ)
    P * ρ * Pᴴ
  have h : (Fintype.card (PadBank v n) : ℂ)⁻¹ • (∑ k : PadBank v n, T k) =
      (Fintype.card (PacketBank v n) : ℂ)⁻¹ • ((1 : Matrix (PacketBank v n) (PacketBank v n) ℂ) ⊗ₖ σ) := by
    rw [discardedPacketPadMatrix_average]
    ext x y
    change (if x.1 = y.1 then _ else 0) = (Fintype.card (PacketBank v n) : ℂ)⁻¹ *
      ((1 : Matrix (PacketBank v n) (PacketBank v n) ℂ) x.1 y.1 * σ x.2 y.2)
    rw [Matrix.one_apply]
    split <;> simp [σ]
  change (Fintype.card (PadBank v n) : ℂ)⁻¹ •
      (∑ k, G * T k * Gᴴ) = _
  calc
    _ = G * ((Fintype.card (PadBank v n) : ℂ)⁻¹ • ∑ k, T k) * Gᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by
      rw [h, ← sum_discardedBasisInclusions σ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul]
      apply congrArg ((Fintype.card (PacketBank v n) : ℂ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro a _
      simp only [σ, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end QSampVerif.CCZInjection
