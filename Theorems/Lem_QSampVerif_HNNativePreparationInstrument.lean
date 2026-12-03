import Theorems.Lem_QSampVerif_HNNativeIdealSourceKraus
import Theorems.Lem_QSampVerif_HNNativeDefectFamilies

set_option autoImplicit false
set_option maxRecDepth 2500
set_option maxHeartbeats 70000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker ComplexOrder

/-- Common records for either of the two physical alternatives at a defective
source call. The unused half has the zero Kraus operator. -/
abbrev NativePreparationRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) :=
  SourceRecord S κ L first ⊕ (IdealTwirlCoins × SourceRecord S κ L first)

noncomputable def nativePreparationOperator {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) :
    NativePreparationRecord S κ L first → Matrix (RetainedBasis n) (Qubits n) ℂ :=
  if ideal then Sum.elim (fun _ => 0) (nativeIdealBranchOperator S κ L first B anchor axes reference v)
  else Sum.elim (nativeRealBranchOperator S κ L first B anchor axes decode v) (fun _ => 0)

private theorem sum_conjTranspose_mul_sum {A B I J : Type*} [Fintype B] [Fintype I] [Fintype J]
    (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ) :
    (∑ s : I ⊕ J, ((Sum.elim K L) s)ᴴ * (Sum.elim K L) s) =
      (∑ i, (K i)ᴴ * K i) + ∑ j, (L j)ᴴ * L j := by
  rw [Fintype.sum_sum_type]
  rfl

private theorem krausApply_sum {A B I J : Type*} [Fintype A] [Fintype I] [Fintype J]
    (K : I → Matrix B A ℂ) (L : J → Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    krausApply (Sum.elim K L) ρ = krausApply K ρ + krausApply L ρ := by
  unfold krausApply
  rw [Fintype.sum_sum_type]
  rfl

private theorem krausFamily_sumLeft {A B V I J : Type*} [Fintype B] [Fintype V] [Fintype I] [Fintype J]
    [DecidableEq A] (K : V → I → Matrix B A ℂ) (hK : IsKrausFamily (fun p : V × I => K p.1 p.2)) :
    IsKrausFamily (fun p : V × (I ⊕ J) => Sum.elim (K p.1) (fun _ => 0) p.2) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type] at hK ⊢
  simp only [sum_conjTranspose_mul_sum, Matrix.conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
    add_zero, hK]

private theorem krausFamily_sumRight {A B V I J : Type*} [Fintype B] [Fintype V] [Fintype I] [Fintype J]
    [DecidableEq A] (K : V → J → Matrix B A ℂ) (hK : IsKrausFamily (fun p : V × J => K p.1 p.2)) :
    IsKrausFamily (fun p : V × (I ⊕ J) => Sum.elim (fun _ => 0) (K p.1) p.2) := by
  unfold IsKrausFamily at hK ⊢
  rw [Fintype.sum_prod_type] at hK ⊢
  simp only [sum_conjTranspose_mul_sum, Matrix.conjTranspose_zero, Matrix.zero_mul, Finset.sum_const_zero,
    zero_add, hK]

/-- Incoherent zero padding keeps the full instrument normalized for either
choice, so the selected outcome retains precisely its original weight. -/
theorem nativePreparationOperator_krausFamily {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) :
    IsKrausFamily (fun p : Qubits 9 × NativePreparationRecord S κ L first =>
      nativePreparationOperator S κ L first B anchor axes reference decode ideal p.1 p.2) := by
  cases ideal
  · exact krausFamily_sumLeft (J := IdealTwirlCoins × SourceRecord S κ L first)
      (nativeRealBranchOperator S κ L first B anchor axes decode)
      (nativeRealBranchOperator_krausFamily S κ L first B anchor axes decode)
  · exact krausFamily_sumRight (I := SourceRecord S κ L first)
      (nativeIdealBranchOperator S κ L first B anchor axes reference)
      (nativeIdealBranchOperator_krausFamily S κ L first B anchor axes reference)

/-- An actual answer branch supplies the composable Section 13 operator on
arbitrary joint quantum memory, with prior and future reports kept as records. -/
noncomputable def nativePreparationInstrument {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) :
    SourceBranchInstrument (Qubits n) (RetainedBasis n) (NativePreparationRecord S κ L first) :=
  .ofAnswerFamily (nativePreparationOperator S κ L first B anchor axes reference decode ideal)
    (nativePreparationOperator_krausFamily S κ L first B anchor axes reference decode ideal) v

theorem nativePreparationInstrument_apply {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op ρ =
      if ideal then nativeIdealSourceBranch S κ L first B anchor axes reference v ρ
      else nativeRealSourceBranch S κ L first B anchor axes decode v ρ := by
  cases ideal
  · change krausApply (Sum.elim (nativeRealBranchOperator S κ L first B anchor axes decode v)
      (fun _ : IdealTwirlCoins × SourceRecord S κ L first => 0)) ρ = _
    rw [krausApply_sum]
    simp only [nativeRealSourceBranch, krausApply, Matrix.zero_mul, Finset.sum_const_zero, add_zero, if_false,
      Bool.false_eq_true]
  · change krausApply (Sum.elim (fun _ : SourceRecord S κ L first => 0)
      (nativeIdealBranchOperator S κ L first B anchor axes reference v)) ρ = _
    rw [krausApply_sum]
    simp only [nativeIdealSourceBranch, krausApply, Matrix.zero_mul, Finset.sum_const_zero, zero_add, if_true]

/-- Equation (13.6) preserves every answer's weight and normalizes the sum
of the branches on arbitrary incoming states. -/
theorem nativePreparationInstrument_sum_trace {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    (∑ v : Qubits 9, (krausApply
      (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op ρ).trace) = ρ.trace :=
  SourceBranchInstrument.complete_sum_trace
    (nativePreparationOperator S κ L first B anchor axes reference decode ideal)
    (nativePreparationOperator_krausFamily S κ L first B anchor axes reference decode ideal) ρ

/-- Both choices admit the same uniform-answer rewrite for Fourier expansion. -/
theorem nativePreparationInstrument_uniform_answer {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (reference : Question 9)
    (decode : RSPFirstDecoder) (ideal : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let labelBlock (v : Qubits 9) := (Matrix.single v v (1 : ℂ)) ⊗ₖ krausApply
      (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op ρ
    (∑ v, labelBlock v) = (512 : ℂ) • ((1 / 512 : ℂ) • ∑ v, labelBlock v) := by
  dsimp only
  rw [smul_smul, show (512 : ℂ) * (1 / 512) = 1 by norm_num, one_smul]

/-- Both source choices realize the actual native experiment, with the
same answer boundary used by the physical source-defect expansion. -/
theorem nativePreparationInstrument_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (decode : RSPFirstDecoder) (ideal : Bool) (v : Qubits 9) :
    let ψ := runLayered prep (zeroState n)
    krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode ideal v).op
      (Matrix.vecMulVec ψ (star ψ)) =
      if ideal then measureRetainedLabel n axes (nativeDephaseTwirl
        (physicalRetainedSourceDensity S κ L first B prep anchor reference)) v
      else nativeLabelledSource S κ L first B prep anchor axes decode false v := by
  dsimp only
  rw [nativePreparationInstrument_apply]
  cases ideal
  · exact nativeRealSourceBranch_actual S κ L first B prep anchor axes decode v
  · exact nativeIdealSourceBranch_actual S κ L first B prep anchor axes reference v

/-- The Section 13 operators are exactly the two summands of the physical
source difference, with no change of state, answer law, or register indexing. -/
theorem nativePreparationInstrument_defect {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : Fin 9 → Axis)
    (reference : Question 9) (decode : RSPFirstDecoder) :
    let ψ := runLayered prep (zeroState n)
    let ρ := Matrix.vecMulVec ψ (star ψ)
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    let refDensity := physicalRetainedSourceDensity S κ L first B prep anchor reference
    let alternative (i : Fin 19) := physicalRetainedForcedDensity S κ L first B prep anchor i
    let requested := physicalRetainedSourceDensity S κ L first B prep anchor (preparationQuestion 9 axes)
    (fun v => krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode false v).op ρ) -
      (fun v => krausApply (nativePreparationInstrument S κ L first B anchor axes reference decode true v).op ρ) =
      (∑ f : SourceDefectFamily, sourceDefectCoefficient f •
        nativeSourceDefectFamily S κ L first B prep anchor axes decode f) +
      measureRetainedLabel n axes ((requested - refDensity) + ∑ i, T i (refDensity - alternative i)) := by
  dsimp only
  have hReal := funext (nativePreparationInstrument_actual S κ L first B prep anchor axes reference decode false)
  have hIdeal := funext (nativePreparationInstrument_actual S κ L first B prep anchor axes reference decode true)
  simp only [Bool.false_eq_true, if_false, if_true] at hReal hIdeal
  rw [hReal, hIdeal]
  exact nativeSourceDefect_120 S κ L first B prep anchor axes decode reference

/-- A native defective call has Section 13's Fourier mass bound after
arbitrary surrounding operations and record-dependent acceptance. The
register outside the actual source packet can be entangled with it. -/
theorem nativePreparationInstrument_fourier_joint_budget {n : ℕ} {G A B T R U : Type*}
    [AddCommGroup G] [Fintype G] [Fintype A] [Fintype B] [Fintype T] [Fintype R] [Fintype U]
    [DecidableEq A] [DecidableEq B] [DecidableEq T] [DecidableEq (RetainedBasis n)] (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (reference : Question 9) (decode : RSPFirstDecoder)
    (previous : SourceBranchInstrument A (T × Qubits n) R)
    (choose : G → R → Bool × ((Fin 9 → Axis) × Qubits 9))
    (later : G → R × NativePreparationRecord S κ L first → SourceBranchInstrument (T × RetainedBasis n) B U)
    (accept : (R × NativePreparationRecord S κ L first) × U → Bool)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (hTrace : Ω.trace.re = 1) :
    let operation (u : G) :=
      ((previous.thenBranch fun r =>
        let choice := choose u r
        (nativePreparationInstrument S κ L first next anchor choice.2.1 reference decode choice.1 choice.2.2)
          |>.withSpectator (T := T)).thenBranch (later u)).filter accept
    (∑ s, ∑ χ : AddChar G ℂ,
      refMass Ω (instrumentFourierCoeff (fun u => (operation u).op s) χ)) ≤ 1 := by
  dsimp only
  exact SourceBranchInstrument.fourier_joint_budget _ Ω hΩ hTrace

end QSampVerif.HNTest.NativeLabel
