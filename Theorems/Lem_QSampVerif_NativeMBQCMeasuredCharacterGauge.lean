import Theorems.Lem_QSampVerif_NativeMBQCMeasuredPauli

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

private theorem add_self (a : W) : a+a = 0 := by
  funext i
  exact (by decide : ∀ x : ZMod 2, x+x = 0) (a i)

private theorem add_cancel (a b : W) : a+b+b = a := by
  rw [add_assoc,add_self,add_zero]

private theorem add_eq (r c a : W) : r = c+a ↔ c = r+a := by
  constructor <;> intro h <;> [rw [h,add_cancel]; rw [h,add_cancel]]

private theorem sign_star (t : ZMod 2) : star (PauliBinary.sign t) = PauliBinary.sign t := by
  obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t <;> simp [h]

private def wordPauli (p : W × W) : Matrix W W ℂ :=
  Matrix.of fun r c => if r = c+p.1 then PauliBinary.sign (p.2 ⬝ᵥ c) else 0

private theorem wordPauli_mul_left {S : Type*} (p : W × W) (M : Matrix W S ℂ) (r : W) (s : S) :
    (wordPauli p * M) r s = PauliBinary.sign (p.2 ⬝ᵥ (r+p.1)) * M (r+p.1) s := by
  simp only [Matrix.mul_apply,wordPauli,Matrix.of_apply,add_eq r _ p.1,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem wordPauli_mul_right {S : Type*} (M : Matrix S W ℂ) (p : W × W) (s : S) (c : W) :
    (M * wordPauli p) s c = M s (c+p.1) * PauliBinary.sign (p.2 ⬝ᵥ c) := by
  simp only [Matrix.mul_apply,wordPauli,Matrix.of_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem wordPauli_adjoint_mul (p : W × W) : (wordPauli p)ᴴ * wordPauli p = 1 := by
  ext r c
  rw [wordPauli_mul_right]
  simp only [Matrix.conjTranspose_apply,wordPauli,Matrix.of_apply,apply_ite star,star_zero,sign_star,
    Matrix.one_apply,add_left_inj,ite_mul,zero_mul]
  by_cases h : c = r
  · subst c
    rw [if_pos rfl,if_pos rfl,← PauliBinary.sign_add,CharTwo.add_self_eq_zero,PauliBinary.sign_zero]
  · rw [if_neg h,if_neg (Ne.symm h)]

private theorem wordPauli_commute (q p : W × W) :
    wordPauli q * wordPauli p = padCharacter q p • (wordPauli p * wordPauli q) := by
  ext r c
  rw [wordPauli_mul_left,Matrix.smul_apply,wordPauli_mul_right]
  simp only [wordPauli,Matrix.of_apply,smul_eq_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  have h : c+q.1+p.1 = c+p.1+q.1 := add_right_comm c q.1 p.1
  have h' : r+q.1 = c+p.1 ↔ r = c+p.1+q.1 := by
    exact eq_comm.trans (add_eq (c+p.1) r q.1)
  by_cases e : r = c+p.1+q.1
  · have e' : r = c+q.1+p.1 := e.trans h.symm
    rw [if_pos (h'.mpr e),if_pos e',e,add_cancel]
    simp only [padCharacter,dotProduct_add,← PauliBinary.sign_add]
    congr 1
    rw [show q.2 ⬝ᵥ p.1 + q.1 ⬝ᵥ p.2 + (p.2 ⬝ᵥ c + p.2 ⬝ᵥ q.1 + q.2 ⬝ᵥ c) =
        (q.2 ⬝ᵥ c + q.2 ⬝ᵥ p.1) + p.2 ⬝ᵥ c by
      rw [dotProduct_comm q.1 p.2]
      calc
        _ = (p.2 ⬝ᵥ q.1 + p.2 ⬝ᵥ q.1) + ((q.2 ⬝ᵥ c + q.2 ⬝ᵥ p.1) + p.2 ⬝ᵥ c) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]]
  · exact Eq.trans (if_neg (fun x => e (h'.mp x))) (if_neg (fun x => e (x.trans h))).symm

/-- The physical measured-word Pauli lifted by the identity on the
entire original unmeasured joint register. -/
def mbqcMeasuredCharacterGauge {A : Type*} [DecidableEq A] (q : W × W) : Matrix (W × A) (W × A) ℂ :=
  wordPauli q ⊗ₖ (1 : Matrix A A ℂ)

/-- An uncharged measured vertex carries the ordinary original read. -/
theorem mbqcMeasuredCharacterGauge_zero {A : Type*} [DecidableEq A] :
    mbqcMeasuredCharacterGauge (A := A) 0 = 1 := by
  have h : wordPauli 0 = 1 := by
    ext i j
    simp only [wordPauli,Matrix.of_apply,Prod.fst_zero,Prod.snd_zero,add_zero,zero_dotProduct,
      PauliBinary.sign_zero,Matrix.one_apply]
  rw [mbqcMeasuredCharacterGauge,h,Matrix.one_kronecker_one]

/-- The character gauge changes neither the reference mass nor the
norm of any joint vertex and spectator vector. -/
theorem mbqcMeasuredCharacterGauge_isometry {A : Type*} [Fintype A] [DecidableEq A] (q : W × W) :
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    Qᴴ * Q = 1 := by
  simp only [mbqcMeasuredCharacterGauge,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,wordPauli_adjoint_mul,Matrix.one_mul,Matrix.one_kronecker_one]

private theorem mbqcMeasuredCharacterGauge_conjugates {A : Type*} [Fintype A] [DecidableEq A] (q p : W × W) :
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    let P := mbqcMeasuredCharacterGauge (A := A) p
    Q * P * Qᴴ = padCharacter q p • P := by
  intro Q P
  have h : Q * P = padCharacter q p • (P * Q) := by
    simp only [Q,P,mbqcMeasuredCharacterGauge,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      wordPauli_commute q p,Matrix.smul_kronecker]
  rw [h,Matrix.smul_mul,Matrix.mul_assoc,mul_eq_one_comm.mp (mbqcMeasuredCharacterGauge_isometry (A := A) q),Matrix.mul_one]

private theorem retainedPaddedBranch_eq_gaugedRead {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (d : W) (p : W × W) :
    retainedPaddedBranch M d p =
      (M * mbqcMeasuredCharacterGauge p).submatrix (fun j => (d+p.1,j)) id := by
  have hEntry (r : W × B) (j : W × A) :
      (M * mbqcMeasuredCharacterGauge (A := A) p) r j =
        M r (j.1+p.1,j.2) * PauliBinary.sign (p.2 ⬝ᵥ j.1) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [mbqcMeasuredCharacterGauge,Matrix.kroneckerMap_apply,wordPauli,Matrix.of_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single (j.1+p.1)]
    · rw [Finset.sum_eq_single j.2]
      · simp only [if_true,mul_one]
      · intro b _ h
        simp only [h,if_false,mul_zero]
      · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
    · intro a _ h
      simp only [h,if_false,zero_mul,mul_zero,Finset.sum_const_zero]
    · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
  ext i j
  exact (hEntry (d+p.1,i) j).symm

/-- At a fixed complete physical raw measurement, a consumed key
character can be moved to the two measured-word gauges without acting
on any live spectator. The original read index is identical. -/
theorem retainedPaddedBranch_absorbCharacter {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (W × B) (W × A) ℂ) (d : W) (p q : W × W) (P : Matrix A A ℂ) :
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    let prior := (1 : Matrix W W ℂ) ⊗ₖ P
    padCharacter q p • (retainedPaddedBranch M d p * prior) =
      retainedPaddedBranch (M * Q) d p * prior * Qᴴ := by
  intro Q prior
  let select := fun j : B => (d+p.1,j)
  let D := mbqcMeasuredCharacterGauge (A := A) p
  have hComm : prior * Qᴴ = Qᴴ * prior := by
    simp only [prior,Q,mbqcMeasuredCharacterGauge,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [retainedPaddedBranch_eq_gaugedRead,retainedPaddedBranch_eq_gaugedRead,Matrix.mul_assoc,hComm,
    ← Matrix.mul_assoc]
  change padCharacter q p • ((M * D).submatrix select id * prior) =
    (((M * Q) * D).submatrix select id * Qᴴ) * prior
  have hSub : (((M*Q)*D).submatrix select id) * Qᴴ =
      ((((M*Q)*D)*Qᴴ).submatrix select id) :=
    by simpa only [Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul ((M*Q)*D) Qᴴ select id id Function.bijective_id).symm
  rw [hSub,Matrix.mul_assoc M Q D,Matrix.mul_assoc M (Q*D) Qᴴ,mbqcMeasuredCharacterGauge_conjugates q p,
    Matrix.mul_smul,Matrix.submatrix_smul]
  change padCharacter q p • ((M*D).submatrix select id * prior) =
    (padCharacter q p • (M*D).submatrix select id) * prior
  rw [Matrix.smul_mul]

end

end QSampVerif.NativeFixedTranscript
