import Theorems.Lem_QSampVerif_NativeSharedCorePlacement
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.NativeMeasurement Steane
open IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

def SharedEvalRecord.operator {n gates reports : ℕ} (record : SharedEvalRecord n gates reports) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let e := Fin.castLEEmb record.dataFits
  reportRows (nativeCircuitLinear (embedCircuit e record.circuit.circ)).toMatrix'
    (fun x => decide (desiredReport record.circuit.outW (x ∘ e) = record.reply))

theorem SharedEvalRecord.operator_mulVec {n gates reports : ℕ} (record : SharedEvalRecord n gates reports)
    (ψ : QState n) : record.operator *ᵥ ψ = sharedEvalCoreStep ψ record := by
  funext x
  unfold operator
  rw [reportRows_mulVec]
  simp only [decide_eq_true_eq,sharedEvalCoreStep]
  have h := congrFun (nativeCircuitLinear_apply
    (embedCircuit (Fin.castLEEmb record.dataFits) record.circuit.circ) ψ) x
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  exact if_congr Iff.rfl h rfl

/-- The Gram effect of one selected chronological path on the original
prover core, with the padded report projection at each step. -/
def sharedEvalPathEffect {n gates reports : ℕ} : List (SharedEvalRecord n gates reports) →
    Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | record :: rest => record.operatorᴴ * sharedEvalPathEffect rest * record.operator

theorem sharedEvalPathEffect_quad {n gates reports : ℕ} (records : List (SharedEvalRecord n gates reports))
    (ψ : QState n) : (quad (sharedEvalPathEffect records) ψ).re =
    bornWeight (records.foldl sharedEvalCoreStep ψ) := by
  induction records generalizing ψ with
  | nil => simp only [sharedEvalPathEffect,List.foldl_nil,quad,Matrix.one_mulVec,dotProduct,
      Pi.star_apply,Complex.re_sum,bornWeight,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.sq_norm]
  | cons record rest ih =>
    rw [sharedEvalPathEffect,List.foldl_cons,← record.operator_mulVec,← ih]
    unfold quad
    simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

/-- The mass of each passing physical path depends only on the ordered
reduced input density of the used wires. This holds before summing reports. -/
theorem sharedEvalCoreFold_placed_marginal {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ : QState m) :
    bornWeight (large.foldl sharedEvalCoreStep ψ) =
      ((sharedEvalPathEffect small) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [sharedEvalCoreFold_placed_weight e small large hPlaced]
  simp_rw [← sharedEvalPathEffect_quad]
  rw [← Complex.re_sum,referenceMarginal_quad_trace]

/-- Feeding a rank-one conditional prepared state multiplies the compact
path weight by exactly the original preparation branch mass. -/
theorem sharedEvalCoreFold_placed_rankOne {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ : QState m) (base : QState n) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    bornWeight (large.foldl sharedEvalCoreStep ψ) = weight*bornWeight (small.foldl sharedEvalCoreStep base) := by
  have hTrace (E : Matrix (Qubits n) (Qubits n) ℂ) :
      (E * Matrix.vecMulVec base (star base)).trace = quad E base := by
    change (∑ i : Qubits n, ∑ j : Qubits n, E i j*(base j*star (base i))) =
      ∑ i : Qubits n, star (base i)*∑ j : Qubits n, E i j*base j
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [sharedEvalCoreFold_placed_marginal e small large hPlaced,hMarginal,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,hTrace,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sharedEvalPathEffect_quad]

end

end QSampVerif.NativeEvalProgram
