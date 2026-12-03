import Theorems.Lem_QSampVerif_HNNativeTwirlChart
import Theorems.Lem_QSampVerif_SourceTwirl

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private noncomputable def wordOperator {m : ℕ} (c : Layered m) : Matrix (Qubits m) (Qubits m) ℂ :=
  (nativeCircuitLinear c).toMatrix'

theorem wordOperator_mulVec {m : ℕ} (c : Layered m) (ψ : QState m) :
    wordOperator c *ᵥ ψ = runLayered c ψ := by
  rw [← Matrix.toLin'_apply, wordOperator, Matrix.toLin'_toMatrix', nativeCircuitLinear_apply]

private theorem wordOperator_append {m : ℕ} (a b : Layered m) :
    wordOperator (a ++ b) = wordOperator b * wordOperator a := by
  apply Matrix.mulVec_injective
  funext ψ
  rw [← Matrix.mulVec_mulVec, wordOperator_mulVec, wordOperator_mulVec, wordOperator_mulVec]
  exact List.foldl_append

private theorem wordOperator_nil (m : ℕ) : wordOperator ([] : Layered m) = 1 := by
  apply Matrix.mulVec_injective
  funext ψ
  rw [wordOperator_mulVec, Matrix.one_mulVec]
  rfl

/-- A native word acts on density operators by its literal unitary channel. -/
noncomputable def nativeWordChannel {m : ℕ} (c : Layered m) :
    Matrix (Qubits m) (Qubits m) ℂ →ₗ[ℝ] Matrix (Qubits m) (Qubits m) ℂ where
  toFun ρ := wordOperator c * ρ * (wordOperator c)ᴴ
  map_add' a b := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r a := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem nativeWordChannel_append {m : ℕ} (a b : Layered m) :
    nativeWordChannel (a ++ b) = (nativeWordChannel b).comp (nativeWordChannel a) := by
  ext ρ x y
  change (wordOperator (a ++ b) * ρ * (wordOperator (a ++ b))ᴴ) x y = _
  simp only [wordOperator_append, Matrix.conjTranspose_mul, nativeWordChannel, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]

@[simp] theorem nativeWordChannel_nil (m : ℕ) :
    nativeWordChannel ([] : Layered m) = LinearMap.id := by
  ext ρ x y
  change (wordOperator ([] : Layered m) * ρ * (wordOperator ([] : Layered m))ᴴ) x y = ρ x y
  simp only [wordOperator_nil, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem nativeWordChannel_dyad {m : ℕ} (c : Layered m) (u v : QState m) :
    nativeWordChannel c (Matrix.vecMulVec u (star v)) =
      Matrix.vecMulVec (runLayered c u) (star (runLayered c v)) := by
  change wordOperator c * Matrix.vecMulVec u (star v) * (wordOperator c)ᴴ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    wordOperator_mulVec, wordOperator_mulVec]

theorem nativeWordChannel_trace {m : ℕ} (c : Layered m) (ρ : Matrix (Qubits m) (Qubits m) ℂ) :
    (nativeWordChannel c ρ).trace = ρ.trace := by
  have h : (wordOperator c)ᴴ * wordOperator c = 1 :=
    (⟨[], c, []⟩ : RoundStep m).responseMatrix_unitary []
  change (wordOperator c * ρ * (wordOperator c)ᴴ).trace = _
  rw [Matrix.trace_mul_comm (wordOperator c * ρ), ← Matrix.mul_assoc, h, Matrix.one_mul]


private def extendedTwirlWord (n j : ℕ) : Layered (regularTagWidth n) :=
  if h : j < 19 then nativeSourceTwirlWord n ⟨j, h⟩ else []

/-- Conjugation by the actual native implementation of the indicated Pauli. -/
noncomputable def nativeTwirlGenerator (n j : ℕ) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ]
      Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  nativeWordChannel (extendedTwirlWord n j)

/-- The fair coins choose the circuit for one branch of the prefix channel.
The last operator is applied first, as in the order of Section 12.3. -/
def nativeTwirlPrefixWord (n : ℕ) : (k : ℕ) → Qubits k → Layered (regularTagWidth n)
  | 0, _ => []
  | k + 1, r => (if r 0 then extendedTwirlWord n k else []) ++ nativeTwirlPrefixWord n k (Fin.tail r)

/-- The larger recursion has the same explicit physical Pauli choice
for each successive prefix slot. -/
theorem nativeTwirlPrefixWord_succ (n k : ℕ) (r : Qubits (k+1)) :
    nativeTwirlPrefixWord n (k+1) r =
      (if h : k < 19 then if r 0 then nativeSourceTwirlWord n ⟨k,h⟩ else [] else []) ++
        nativeTwirlPrefixWord n k (Fin.tail r) := by
  cases h : r 0 <;> simp [nativeTwirlPrefixWord,extendedTwirlWord,h]


private theorem nativePrefix_coin_cons (n k : ℕ) (b : Bool) (r : Qubits k) :
    nativeTwirlPrefixWord n (k + 1) (controlCons b r) =
      (if b then extendedTwirlWord n k else []) ++ nativeTwirlPrefixWord n k r := rfl

/-- Independent uniform coins in the native prefix realize exactly the
positive trace-preserving prefix channel in the source expansion. -/
theorem nativeTwirlPrefix_average (n k : ℕ)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ k) • (∑ r : Qubits k, nativeWordChannel (nativeTwirlPrefixWord n k r) ρ) =
      sourceTwirlPrefix (nativeTwirlGenerator n) k ρ := by
  induction k generalizing ρ with
  | zero =>
    let t : Qubits 0 := fun i => i.elim0
    have h : (Finset.univ : Finset (Qubits 0)) = {t} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim i t
    simp only [h, Finset.sum_singleton, nativeTwirlPrefixWord, nativeWordChannel_nil, sourceTwirlPrefix, pow_zero, one_smul]
  | succ k ih =>
    have hSplit :
        (∑ r : Qubits (k + 1), nativeWordChannel (nativeTwirlPrefixWord n (k + 1) r) ρ) =
          ∑ b : Bool, ∑ r : Qubits k, nativeWordChannel (nativeTwirlPrefixWord n (k + 1) (controlCons b r)) ρ := by
      let f (z : Bool × Qubits k) := nativeWordChannel (nativeTwirlPrefixWord n (k + 1) (controlCons z.1 z.2)) ρ
      have hf := Fintype.sum_equiv (controlSplit k).symm f
        (fun r => nativeWordChannel (nativeTwirlPrefixWord n (k + 1) r) ρ) (fun _ => rfl)
      exact hf.symm.trans (Fintype.sum_prod_type f)
    rw [hSplit]
    simp only [nativePrefix_coin_cons, nativeWordChannel_append, LinearMap.comp_apply, Fintype.sum_bool,
      Bool.false_eq_true, if_false, if_true, nativeWordChannel_nil, LinearMap.id_apply]
    rw [pow_succ', ← smul_smul, smul_add, ih, ih]
    simp only [sourceTwirlPrefix, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, nativeTwirlGenerator, add_comm]

/-- The plus or minus continuation before applying the fixed prefix.
The prefix ignores the records from the old first response. -/
def nativeTwirlOuterWord (n : ℕ) (j : Fin 19) (usePauli : Bool) (bits : Qubits j.val) :
    Layered (regularTagWidth n) :=
  (if usePauli then nativeSourceTwirlWord n j else []) ++ nativeTwirlPrefixWord n j.val bits

theorem nativeTwirlOuter_average (n : ℕ) (j : Fin 19) (b : Bool)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    ((1 / 2 : ℝ) ^ j.val) • (∑ bits : Qubits j.val, nativeWordChannel (nativeTwirlOuterWord n j b bits) ρ) =
      sourceTwirlPrefix (nativeTwirlGenerator n) j.val (if b then nativeTwirlGenerator n j.val ρ else ρ) := by
  have h : nativeTwirlGenerator n j.val = nativeWordChannel (nativeSourceTwirlWord n j) := by
    simp only [nativeTwirlGenerator, extendedTwirlWord, j.isLt, dif_pos]
  cases b <;>
    simp only [nativeTwirlOuterWord, if_false, if_true, Bool.false_eq_true, nativeWordChannel_append,
      LinearMap.comp_apply, nativeWordChannel_nil, LinearMap.id_apply, h, nativeTwirlPrefix_average]

/-- Every source twirl term is the half difference of the two concrete
native channel averages on the retained data chart. -/
theorem nativeSourceTwirlTerm_eq (n : ℕ) (j : Fin 19)
    (ρ : Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ) :
    sourceTwirlTerm (nativeTwirlGenerator n) j.val ρ =
      (1 / 2 : ℝ) •
        (((1 / 2 : ℝ) ^ j.val) • (∑ bits : Qubits j.val, nativeWordChannel (nativeTwirlOuterWord n j false bits) ρ) -
         ((1 / 2 : ℝ) ^ j.val) • (∑ bits : Qubits j.val, nativeWordChannel (nativeTwirlOuterWord n j true bits) ρ)) := by
  rw [nativeTwirlOuter_average, nativeTwirlOuter_average]
  rfl

end QSampVerif.HNTest
