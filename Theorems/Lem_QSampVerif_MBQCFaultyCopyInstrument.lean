import Theorems.Lem_QSampVerif_CCZUsePlaintextBudget
import Theorems.Lem_QSampVerif_MBQCLocalRecordedNorm

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Each private record projects the faulty preparation onto its corresponding
output vector, represented as a rank-one map on the ideal plaintext. -/
def faultyCopyRecordKraus {D E : Type*} (ideal : D → ℂ) (a : E × D → ℂ) (e : E) : Matrix D D ℂ :=
  Matrix.vecMulVec (fun x => a (e,x)) (star ideal)

private theorem sum_star_mul_self {D : Type*} [Fintype D] (u : D → ℂ) :
    (∑ x, star (u x) * u x) = (bornWeight u : ℂ) := by
  rw [bornWeight,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Applying one plaintext Kraus operator to the ideal normalized copy
produces the exact faulty output amplitude of that private record. -/
theorem faultyCopyRecordKraus_mulVec {D E : Type*} [Fintype D]
    (ideal : D → ℂ) (a : E × D → ℂ) (hIdeal : bornWeight ideal = 1) (e : E) :
    faultyCopyRecordKraus ideal a e *ᵥ ideal = fun x => a (e,x) := by
  funext x
  simp only [faultyCopyRecordKraus, Matrix.mulVec, dotProduct,Matrix.vecMulVec_apply,Pi.star_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_star_mul_self, hIdeal, Complex.ofReal_one,mul_one]

/-- Keeping the private faulty-copy record as a Kraus label gives exactly
the reduced output density when the label is discarded. -/
theorem faultyCopyRecordKraus_reconstruct {D E : Type*} [Fintype D] [Fintype E]
    (ideal : D → ℂ) (a : E × D → ℂ) (hIdeal : bornWeight ideal = 1) :
    (∑ e, faultyCopyRecordKraus ideal a e * Matrix.vecMulVec ideal (star ideal) *
      (faultyCopyRecordKraus ideal a e)ᴴ) =
      traceExtracted (Matrix.vecMulVec a (star a)) := by
  ext x y
  rw [Matrix.sum_apply]
  unfold traceExtracted
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, faultyCopyRecordKraus_mulVec ideal a hIdeal]
  rfl

private theorem faultyCopyRecordKraus_effect {D E : Type*} [Fintype D] [Fintype E]
    (ideal : D → ℂ) (a : E × D → ℂ) :
    (∑ e, (faultyCopyRecordKraus ideal a e)ᴴ * faultyCopyRecordKraus ideal a e) =
      (bornWeight a : ℂ) • Matrix.vecMulVec ideal (star ideal) := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,faultyCopyRecordKraus,
    Matrix.vecMulVec_apply,Pi.star_apply,star_mul,star_star,Matrix.smul_apply,smul_eq_mul]
  calc
    _ = ∑ e, ∑ j, (star (a (e,j)) * a (e,j)) * (ideal x * star (ideal y)) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [← Finset.sum_mul]
      rw [← Fintype.sum_prod_type (fun p : E × D => star (a p) * a p), sum_star_mul_self a]

/-- The rank-one maps for all records of a faulty copy are jointly trace
nonincreasing whenever the actual coherent faulty vector has mass at most one. -/
theorem faultyCopyRecordKraus_budget {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E]
    (ideal : D → ℂ) (a : E × D → ℂ) (hIdeal : bornWeight ideal = 1) (hA : bornWeight a ≤ 1) :
    (∑ e, (faultyCopyRecordKraus ideal a e)ᴴ * faultyCopyRecordKraus ideal a e) ≤ 1 := by
  let Q := Matrix.vecMulVec ideal (star ideal)
  have hQ : Q.PosSemidef := Matrix.posSemidef_vecMulVec_self_star ideal
  have hSQ : Q * Q = Q := by
    unfold Q
    rw [Matrix.vecMulVec_mul_vecMulVec]
    change Matrix.vecMulVec ideal ((∑ i, star (ideal i) * ideal i) • star ideal) = _
    rw [sum_star_mul_self, hIdeal, Complex.ofReal_one, one_smul]
  have hC : (1 - Q).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1-Q)
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.isHermitian.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, hSQ, sub_self, sub_zero] at h
    exact h
  rw [faultyCopyRecordKraus_effect, Matrix.le_iff]
  change (1 - (bornWeight a : ℂ) • Q).PosSemidef
  have hr : (0 : ℂ) ≤ 1 - (bornWeight a : ℂ) := by
    exact Complex.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr hA,by simp⟩
  convert hC.add (hQ.smul hr) using 1
  rw [sub_smul, one_smul]
  abel

/-- The physical local brickwork record, including actual trap rejection
and a bounded Fourier multiplier, is a valid faulty plaintext instrument. -/
theorem mbqcLocalRecordedKraus {rows cols n : ℕ} {D E : Type*}
    [Fintype D] [DecidableEq D] [Fintype E]
    (L : MBQCQuantumGrid rows cols n) (choice : MBQCCopyChoice) (flip sign : ℕ → ℕ → Bool)
    (u : QState n) (hu : bornWeight u ≤ 1) (keep : Qubits n → Bool) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (chart : E × D ≃ Qubits n) (ideal : D → ℂ) (hIdeal : bornWeight ideal = 1) :
    let v := runLayered (mbqcLocalPlainCircuit L choice flip sign) u
    let a : E × D → ℂ := fun p => if keep (chart p) then c*v (chart p) else 0
    let K := faultyCopyRecordKraus ideal a
    (∑ e, K e * Matrix.vecMulVec ideal (star ideal) * (K e)ᴴ) =
      traceExtracted (Matrix.vecMulVec a (star a)) ∧
    (∑ e, (K e)ᴴ * K e) ≤ 1 := by
  intro v a K
  have hA : bornWeight a ≤ 1 := by
    let b (x : Qubits n) := if keep x then c*v x else 0
    change (∑ p, ‖b (chart p)‖ ^ 2) ≤ 1
    rw [chart.sum_comp (fun x => ‖b x‖ ^ 2)]
    exact (bornWeight_mbqcLocalRecorded_le L choice flip sign u keep c hc).trans hu
  exact ⟨faultyCopyRecordKraus_reconstruct ideal a hIdeal, faultyCopyRecordKraus_budget ideal a hIdeal hA⟩

/-- Faulty-copy reconstruction may be tensored over the actual affected copy
set. The resulting family is trace nonincreasing on entangled inputs. -/
theorem faultyCopyRecordKraus_tensor_budget {I D E : Type*} [Fintype I] [Fintype D] [DecidableEq D] [Fintype E]
    (ideal : I → D → ℂ) (a : I → E × D → ℂ)
    (hIdeal : ∀ i, bornWeight (ideal i) = 1) (hA : ∀ i, bornWeight (a i) ≤ 1) :
    let K := fun i => faultyCopyRecordKraus (ideal i) (a i)
    (∑ j, (tensorCopyKraus K j)ᴴ * tensorCopyKraus K j) ≤ 1 := by
  exact CCZInjection.tensorCopyKraus_accepted_budget _ fun i =>
    faultyCopyRecordKraus_budget (ideal i) (a i) (hIdeal i) (hA i)

/-- The simultaneous private record and plaintext amplitudes of all
affected copies, retaining each copy's own register types. -/
def jointFaultyCopyRecord {I : Type*} [Fintype I] {D E : I → Type*}
    (a : ∀ i, E i × D i → ℂ) (p : (∀ i, E i) × (∀ i, D i)) : ℂ :=
  ∏ i, a i (p.1 i,p.2 i)

/-- The joint plaintext Kraus family is exactly the product of the
local reconstructions, even for heterogeneous preparation copies. -/
theorem jointFaultyCopyRecordKraus_apply {I : Type*} [Fintype I] {D E : I → Type*}
    (ideal : ∀ i, D i → ℂ) (a : ∀ i, E i × D i → ℂ) (e : ∀ i, E i) (x y : ∀ i, D i) :
    faultyCopyRecordKraus (fun y => ∏ i, ideal i (y i)) (jointFaultyCopyRecord a) e x y =
      ∏ i, faultyCopyRecordKraus (ideal i) (a i) (e i) (x i) (y i) := by
  simp only [faultyCopyRecordKraus, Matrix.vecMulVec_apply, Pi.star_apply, jointFaultyCopyRecord, star_prod,
    Finset.prod_mul_distrib]

private theorem bornWeight_product {I : Type*} [Fintype I] {D : I → Type*} [∀ i, Fintype (D i)]
    (u : ∀ i, D i → ℂ) : bornWeight (fun x : ∀ i, D i => ∏ i, u i (x i)) = ∏ i, bornWeight (u i) := by
  simp only [bornWeight,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun i x => ‖u i x‖ ^ 2)).symm

private theorem bornWeight_jointFaultyCopyRecord {I : Type*} [Fintype I] {D E : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, Fintype (E i)] (a : ∀ i, E i × D i → ℂ) :
    bornWeight (jointFaultyCopyRecord a) = ∏ i, bornWeight (a i) := by
  rw [bornWeight, Fintype.sum_prod_type]
  simp only [jointFaultyCopyRecord,norm_prod,← Finset.prod_pow]
  calc
    _ = ∑ e : ∀ i, E i, ∏ i, ∑ x : D i, ‖a i (e i,x)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro e _
      exact (Fintype.prod_sum (fun i (x : D i) => ‖a i (e i,x)‖ ^ 2)).symm
    _ = ∏ i, ∑ e : E i, ∑ x : D i, ‖a i (e,x)‖ ^ 2 :=
      (Fintype.prod_sum (fun i (e : E i) => ∑ x : D i, ‖a i (e,x)‖ ^ 2)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [bornWeight,Fintype.sum_prod_type]

/-- Exact joint reconstruction and trace-nonincreasing budget for the
copies touched by defective sources. The index type can be the subtype
of the actual touched-copy set, with no conditions on unaffected copies. -/
theorem jointFaultyCopyRecordKraus_reconstruct {I : Type*} [Fintype I] {D E : I → Type*}
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Fintype (E i)]
    (ideal : ∀ i, D i → ℂ) (a : ∀ i, E i × D i → ℂ) (hIdeal : ∀ i, bornWeight (ideal i) = 1)
    (hA : ∀ i, bornWeight (a i) ≤ 1) :
    let u := fun x : ∀ i, D i => ∏ i, ideal i (x i)
    let v := jointFaultyCopyRecord a
    let K := faultyCopyRecordKraus u v
    (∑ e, K e * Matrix.vecMulVec u (star u) * (K e)ᴴ) =
      traceExtracted (Matrix.vecMulVec v (star v)) ∧
    (∑ e, (K e)ᴴ * K e) ≤ 1 := by
  intro u v K
  have hU : bornWeight u = 1 := by
    rw [bornWeight_product]
    simp only [hIdeal, Finset.prod_const_one]
  have hV : bornWeight v ≤ 1 := by
    rw [bornWeight_jointFaultyCopyRecord]
    exact Finset.prod_le_one (fun i _ => by unfold bornWeight; positivity) (fun i _ => hA i)
  exact ⟨faultyCopyRecordKraus_reconstruct u v hU, faultyCopyRecordKraus_budget u v hU hV⟩

end

end QSampVerif
