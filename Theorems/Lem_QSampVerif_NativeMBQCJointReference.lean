import Theorems.Lem_QSampVerif_NativeMBQCDirectInterleave
import Theorems.Lem_QSampVerif_InstrumentFourier

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev W := Fin 1 → ZMod 2

namespace NativeMBQCReferenceLayout

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem trace_reindex {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (ρ : Matrix Y Y ℂ) :
    (ρ.submatrix e e).trace = ρ.trace :=
  e.sum_comp (fun x => ρ x x)

/-- Restoring precisely the consumed coordinate preserves reference trace. -/
theorem prior_trace (L : NativeMBQCReferenceLayout A B) (Ω : Matrix B B ℂ) :
    (L.prior Ω).trace = Ω.trace := by
  cases L with
  | raw e =>
    exact trace_reindex e.symm Ω
  | measured e =>
    rw [prior,trace_reindex,Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one]
    have h : Fintype.card W = 2 := by decide
    rw [h]
    norm_num

omit [Fintype A] in
/-- Restoring independent maximally mixed coordinates preserves positivity. -/
theorem prior_pos (L : NativeMBQCReferenceLayout A B) (Ω : Matrix B B ℂ) (hΩ : Ω.PosSemidef) :
    (L.prior Ω).PosSemidef := by
  cases L with
  | raw e =>
    exact hΩ.submatrix e.symm
  | measured e =>
    let d : ℝ := (Fintype.card W : ℝ)⁻¹
    have hScale : (d • (1 : Matrix W W ℂ)) = (Fintype.card W : ℂ)⁻¹ • (1 : Matrix W W ℂ) := by
      ext i j
      simp [d,Complex.real_smul]
    change ((((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω).submatrix e.symm e.symm |>.PosSemidef
    rw [← hScale]
    exact ((Matrix.PosSemidef.one.smul (by positivity : 0 ≤ d)).kronecker hΩ).submatrix e.symm

end NativeMBQCReferenceLayout

/-- For a fixed public correction sequence, every terminal reference
pulls back to one positive equal-trace reference shared by all physical
adaptive replies and all earlier ciphertext Kraus components. -/
theorem nativeMBQCInterleavedDirectOperator_pullReference {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (undo : (k : ℕ) → Matrix (D k) (D k) ℂ) (hUndo : ∀ k, (undo k)ᴴ * undo k = 1)
    (k : ℕ) (Ω : Matrix (D k) (D k) ℂ) (hΩ : Ω.PosSemidef) :
    ∃ initialRef : Matrix (D 0) (D 0) ℂ, initialRef.PosSemidef ∧ initialRef.trace = Ω.trace ∧
      ∀ (next : Transcript → Str) (history : Transcript) (initial : Matrix (Qubits n) (D 0) ℂ),
        (∑ h : NativeMBQCInterleavedHistory step layout k,
          refMass Ω (nativeMBQCInterleavedDirectOperator step cap layout next history
            (fun j _ => undo j) initial k h)) = refMass initialRef initial := by
  induction k with
  | zero =>
    refine ⟨Ω,hΩ,rfl,?_⟩
    intro next history initial
    change (∑ _ : Unit, refMass Ω initial) = _
    exact Fintype.sum_unique _
  | succ k ih =>
    let previous := undo k * (layout k).prior Ω * (undo k)ᴴ
    have hPos : previous.PosSemidef := ((layout k).prior_pos Ω hΩ).mul_mul_conjTranspose_same (undo k)
    have hTrace : previous.trace = Ω.trace := by
      unfold previous
      rw [Matrix.trace_mul_cycle, hUndo k, Matrix.one_mul, (layout k).prior_trace Ω]
    obtain ⟨initialRef,hInitPos,hInitTrace,hInit⟩ := ih previous hPos
    refine ⟨initialRef,hInitPos,hInitTrace.trans hTrace,?_⟩
    intro next history initial
    rw [← hInit next history initial]
    change (∑ p : NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro past _
    rw [Fintype.sum_prod_type]
    exact (layout k).directBranch_reference (step k) cap
      (next (nativeMBQCInterleavedTranscript step layout next history k past)) _ (undo k) Ω

/-- All jointly carried ciphertext components have the single terminal
reference budget, with arbitrary original prover workspace. -/
theorem nativeMBQCInterleavedDirectOperator_jointBudget {J : Type*} [Fintype J] {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (undo : (k : ℕ) → Matrix (D k) (D k) ℂ) (hUndo : ∀ k, (undo k)ᴴ * undo k = 1)
    (k : ℕ) (Ω : Matrix (D k) (D k) ℂ) (hΩ : Ω.PosSemidef)
    (next : J → Transcript → Str) (history : J → Transcript) (initial : J → Matrix (Qubits n) (D 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) :
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout k,
      refMass Ω (nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j)
        (fun t _ => undo t) (initial j) k h)) ≤ Ω.trace.re := by
  obtain ⟨ρ,hρ,hTrace,h⟩ := nativeMBQCInterleavedDirectOperator_pullReference step cap layout undo hUndo k Ω hΩ
  simp_rw [h]
  exact (referenceMass_family_le ρ hρ initial hInitial).trans_eq (congrArg Complex.re hTrace)

private theorem krausFamily_of_reference_le {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
    (K : I → Matrix B A ℂ) (h : ∀ Ω : Matrix A A ℂ, Ω.PosSemidef → (∑ i, refMass Ω (K i)) ≤ Ω.trace.re) :
    (∑ i, (K i)ᴴ * K i) ≤ 1 := by
  apply Matrix.le_iff.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (1 - ∑ i, (K i)ᴴ * K i)ᴴ = _
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · intro x
    let Ω := Matrix.vecMulVec x (star x)
    have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    have hQuad (M : Matrix A A ℂ) : (star x) ⬝ᵥ (M *ᵥ x) = (M * Ω).trace := by
      unfold Ω
      rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
    have hReal {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z :=
      Complex.ext rfl (Complex.nonneg_iff.mp hz).2
    have hComplex : (star x) ⬝ᵥ ((1 - ∑ i, (K i)ᴴ * K i) *ᵥ x) =
        ((Ω.trace.re - ∑ i, refMass Ω (K i) : ℝ) : ℂ) := by
      rw [hQuad,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.trace_sub,Matrix.trace_sum,
        Complex.ofReal_sub,Complex.ofReal_sum,hReal hΩ.trace_nonneg]
      apply congrArg (Ω.trace - ·)
      apply Finset.sum_congr rfl
      intro i _
      unfold refMass
      rw [hReal (hΩ.mul_mul_conjTranspose_same (K i)).trace_nonneg]
      exact (Matrix.trace_mul_cycle (K i) Ω (K i)ᴴ).symm
    rw [hComplex]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (h Ω hΩ))

/-- The output ciphertext components of the joint native preparation
have the full Kraus inequality on the surviving encrypted register. -/
theorem nativeMBQCInterleavedDirectOperator_jointKraus {J : Type*} [Fintype J] {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (undo : (k : ℕ) → Matrix (D k) (D k) ℂ) (hUndo : ∀ k, (undo k)ᴴ * undo k = 1) (k : ℕ)
    (next : J → Transcript → Str) (history : J → Transcript) (initial : J → Matrix (Qubits n) (D 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) :
    let K j := nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j) (fun t _ => undo t) (initial j) k
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout k, (K j h)ᴴ * K j h) ≤ 1 := by
  intro K
  let F := fun p : J × NativeMBQCInterleavedHistory step layout k => K p.1 p.2
  have h := krausFamily_of_reference_le F (by
    intro Ω hΩ
    rw [Fintype.sum_prod_type]
    exact nativeMBQCInterleavedDirectOperator_jointBudget step cap layout undo hUndo k Ω hΩ next history initial hInitial)
  simpa only [Fintype.sum_prod_type,F] using h

end QSampVerif.NativeFixedTranscript
