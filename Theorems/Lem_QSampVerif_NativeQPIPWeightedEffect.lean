import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Observable of any bounded test of the actual accepted output symbol.
Rejected transcripts carry zero weight. -/
def nativeAcceptedWeightedEffect {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  ∑ o, (weight o : ℂ) • adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history

/-- The source comparison may use the literal weighted acceptance
observable. It is an effect on every incoming source density, including
mixed states and any spectator workspace. -/
theorem nativeAcceptedWeightedEffect_isEffect {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) :
    IndependentEnsembleHybrid.IsEffect (nativeAcceptedWeightedEffect P next output start rounds history weight) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let E (o : O) := adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history
  let F := nativeAcceptedWeightedEffect P next output start rounds history weight
  have hE (o : O) : (E o).PosSemidef := (adaptiveEffect_bounded P next _ start rounds history).1
  have hAll : ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - ∑ o, E o).PosSemidef := by
    change ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) -
      ∑ o, adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history).PosSemidef
    rw [adaptiveEffect_output_sum P next output]
    exact (adaptiveEffect_bounded P next _ start rounds history).2
  have hPos : F.PosSemidef := by
    unfold F nativeAcceptedWeightedEffect
    apply Matrix.posSemidef_sum
    intro o _
    exact (hE o).smul (Complex.nonneg_iff.mpr ⟨(hWeight o).1,rfl⟩)
  have hRest : (∑ o, (((1 - weight o : ℝ) : ℂ)) • E o).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro o _
    exact (hE o).smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hWeight o).2,rfl⟩)
  refine ⟨hPos,?_⟩
  have hEq : (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - F =
      (1 - ∑ o, E o) + ∑ o, (((1 - weight o : ℝ) : ℂ)) • E o := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,Finset.sum_sub_distrib]
    change _ = (1 - ∑ o, E o) + ((∑ o, E o) - F)
    abel
  change ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - F).PosSemidef
  rw [hEq]
  exact hAll.add hRest

/-- The weighted accepted histogram is exactly the trace pairing against
the native effect before any real or imaginary parts are discarded. -/
theorem nativeAcceptedWeightedEffect_trace {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (nativeAcceptedWeightedEffect P next output start rounds history weight * ρ).trace =
      ∑ o, (weight o : ℂ) * nativeAcceptedOutput P next output start rounds history ρ o := by
  unfold nativeAcceptedWeightedEffect
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  rfl

private theorem blockDiagonal_pos {A Θ : Type*} [Fintype A] [Fintype Θ] [DecidableEq Θ]
    (E : Θ → Matrix A A ℂ) (hE : ∀ θ, (E θ).PosSemidef) : (Matrix.blockDiagonal E).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun θ => (hE θ).isHermitian.eq)
  · intro u
    have h (p : A × Θ) : (Matrix.blockDiagonal E *ᵥ u) p = (E p.2 *ᵥ fun a => u (a,p.2)) p.1 := by
      rcases p with ⟨a,θ⟩
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single θ]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    simp only [dotProduct,h,Pi.star_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro θ _
    exact (hE θ).dotProduct_mulVec_nonneg (fun a => u (a,θ))

/-- The literal private verifier tape may stay in a classical register.
The combined effect uses the original adaptive continuation in each
sector, without averaging or conditioning the quantum input first. -/
theorem nativeAcceptedWeightedEffect_privateTape_isEffect {Θ O : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype O] [DecidableEq O] (P : Prover) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) :
    IndependentEnsembleHybrid.IsEffect (Matrix.blockDiagonal (fun θ =>
      nativeAcceptedWeightedEffect P (next θ) (output θ) start rounds (history θ) weight)) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let _ : DecidableEq (Qubits P.n × Θ) := Classical.decEq _
  let E (θ : Θ) := nativeAcceptedWeightedEffect P (next θ) (output θ) start rounds (history θ) weight
  have h (θ : Θ) : IndependentEnsembleHybrid.IsEffect (E θ) :=
    nativeAcceptedWeightedEffect_isEffect P (next θ) (output θ) start rounds (history θ) weight hWeight
  refine ⟨blockDiagonal_pos E (fun θ => (h θ).1),?_⟩
  change ((1 : Matrix (Qubits P.n × Θ) (Qubits P.n × Θ) ℂ) - Matrix.blockDiagonal E).PosSemidef
  have hOne : Matrix.blockDiagonal (fun _ : Θ => (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)) =
      (1 : Matrix (Qubits P.n × Θ) (Qubits P.n × Θ) ℂ) := by
    ext ⟨i,θ⟩ ⟨j,η⟩
    by_cases hθη : θ = η <;> simp [Matrix.blockDiagonal_apply,Matrix.one_apply,hθη]
  rw [← hOne,← Matrix.blockDiagonal_sub]
  exact blockDiagonal_pos _ (fun θ => (h θ).2)

/-- The exact histogram average pairs the original classical tape
blocks with the correct verifier-dependent continuation. -/
theorem nativeAcceptedWeightedEffect_privateTape_trace {Θ O : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype O] [DecidableEq O] (P : Prover) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (weight : O → ℝ)
    (ρ : Θ → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (Matrix.blockDiagonal (fun θ => nativeAcceptedWeightedEffect P (next θ) (output θ) start rounds (history θ) weight) *
      Matrix.blockDiagonal ρ).trace = ∑ θ, ∑ o, (weight o : ℂ) *
        nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o := by
  rw [← Matrix.blockDiagonal_mul,Matrix.trace_blockDiagonal]
  simp only [nativeAcceptedWeightedEffect_trace]

end

end QSampVerif.NativeFixedTranscript
