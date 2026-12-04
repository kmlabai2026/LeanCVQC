import Theorems.Lem_QSampVerif_HNTestLeaves
import Theorems.Lem_QSampVerif_NativeParityReflection
import Theorems.Lem_QSampVerif_NativeGroupDilation
import Theorems.Lem_QSampVerif_ExtendedPauliDilation

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket
open scoped Matrix

/-- Restrict the mask to defined report positions. Extra bits of a short
report have the same zero convention as the source predicate. -/
def reportMask {k w : ℕ} (a : Qubits k) : List (Fin w) :=
  (List.finRange w).filter (fun i => if h : i.val < k then a ⟨i.val, h⟩ else false)

private def parityFold {A : Type*} (xs : List A) (pick read : A → Bool) : Bool :=
  xs.foldr (fun i b => xor (pick i && read i) b) false

private theorem parityFold_xor {A : Type*} (xs : List A) (a b r : A → Bool) :
    parityFold xs (fun x => xor (a x) (b x)) r = xor (parityFold xs a r) (parityFold xs b r) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change xor (xor (a i) (b i) && r i) (parityFold xs (fun x => xor (a x) (b x)) r) =
      xor (xor (a i && r i) (parityFold xs a r)) (xor (b i && r i) (parityFold xs b r))
    rw [ih]
    cases a i <;> cases b i <;> cases r i <;> cases parityFold xs a r <;> cases parityFold xs b r <;> rfl

private theorem parityReport_filter {k : ℕ} (xs : List (Fin k)) (pick : Fin k → Bool) (r : Str) :
    parityReport ((xs.filter pick).map Fin.val) r = parityFold xs pick (fun i => r.getD i.val false) := by
  simp only [parityReport, parityFold, List.foldr_map, List.foldr_filter]
  congr 1
  funext i p
  cases pick i <;> simp

private theorem parityFold_eq_sum {A : Type*} (xs : List A) (pick read : A → Bool) :
    parityFold xs pick read = (xs.map fun i => pick i && read i).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change xor (pick i && read i) (parityFold xs pick read) = (pick i && read i) + _
    rw [ih]
    rfl

theorem reportMask_parity_eq_dot {k w : ℕ} (a : Qubits k) (r : Str) (h : k ≤ w) :
    parityReport ((reportMask (w := w) a).map Fin.val) r = dotBits (fun i => r.getD i.val false) a := by
  rw [reportMask, parityReport_filter, parityFold_eq_sum, List.finRange, List.map_ofFn, List.sum_ofFn]
  let e := Fin.castLEEmb h
  let f (i : Fin w) := (if hi : i.val < k then a ⟨i.val, hi⟩ else false) && r.getD i.val false
  have hs : ∑ i ∈ (Finset.univ : Finset (Fin k)).map e, f i = ∑ i : Fin w, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hlt : ¬ i.val < k := by
      intro hlt
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    change f i = false
    simp [f, hlt]
  rw [Finset.sum_map] at hs
  change (∑ i : Fin w, f i) = ∑ j : Fin k, (r.getD j.val false && a j)
  refine hs.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  change ((if hj : j.val < k then a ⟨j.val, hj⟩ else false) && r.getD j.val false) = _
  simp [j.isLt, Bool.and_comm]

theorem reportMask_parity_xor {k w : ℕ} (a b : Qubits k) (r : Str) :
    parityReport ((reportMask (w := w) (fun i => xor (a i) (b i))).map Fin.val) r =
      xor (parityReport ((reportMask (w := w) a).map Fin.val) r) (parityReport ((reportMask (w := w) b).map Fin.val) r) := by
  simp only [reportMask, parityReport_filter]
  have h (i : Fin w) : (if hi : i.val < k then xor (a ⟨i.val, hi⟩) (b ⟨i.val, hi⟩) else false) =
      xor (if hi : i.val < k then a ⟨i.val, hi⟩ else false) (if hi : i.val < k then b ⟨i.val, hi⟩ else false) := by
    by_cases hi : i.val < k <;> simp [hi]
  rw [funext h, parityFold_xor]

def pureBasisCode (k : ℕ) (W : Axis) : Str := (Question.basis (.pure W) : Question k).code

def pauliBasisWord {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) : Layered n :=
  B.nativeParityReflection (pureBasisCode k W) (reportMask a)

noncomputable def pauliBasisMatrix {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  B.responseSign (pureBasisCode k W) (parityReport ((reportMask (w := B.outW.length) a).map Fin.val))

/-- Every pure question's parity family is an exact Boolean representation,
including in the case of short or repeated prover readouts. -/
theorem pauliBasisMatrix_xor {n k : ℕ} (B : RoundStep n) (W : Axis) (a b : Qubits k) :
    pauliBasisMatrix B W a * pauliBasisMatrix B W b = pauliBasisMatrix B W (fun i => xor (a i) (b i)) := by
  unfold pauliBasisMatrix
  rw [B.responseSign_mul_xor]
  congr 1
  funext r
  exact (reportMask_parity_xor (w := B.outW.length) a b r).symm

def pauliNormalWord {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) : Layered n :=
  pauliBasisWord B Z (fun j => (w j).z) ++ pauliBasisWord B G (fun j => (w j).g) ++
    pauliBasisWord B X (fun j => (w j).x)

noncomputable def pauliNormalMatrix {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B X (fun j => (w j).x) * pauliBasisMatrix B G (fun j => (w j).g) *
    pauliBasisMatrix B Z (fun j => (w j).z)

private theorem run_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

theorem pauliBasisWord_run {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) (ψ : QState n) :
    runLayered (pauliBasisWord B W a) ψ = pauliBasisMatrix B W a *ᵥ ψ :=
  B.nativeParityReflection_run _ _ _

theorem pauliBasisWord_numInstr_le {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    numInstr (pauliBasisWord B W a) ≤ 8 * (n + numInstr B.circ) + 2 * B.outW.length := by
  have h := B.nativeParityReflection_numInstr_le (pureBasisCode k W) (reportMask a)
  have hMask : (reportMask (w := B.outW.length) a).length ≤ B.outW.length := by
    unfold reportMask
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange B.outW.length)
  change numInstr (pauliBasisWord B W a) ≤ _ at h
  omega

theorem pauliNormalWord_run {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) (ψ : QState n) :
    runLayered (pauliNormalWord B w) ψ = pauliNormalMatrix B w *ᵥ ψ := by
  simp only [pauliNormalWord, pauliNormalMatrix, run_append, pauliBasisWord_run, Matrix.mulVec_mulVec, Matrix.mul_assoc]

def coordinateMask {k : ℕ} (j : Fin k) : Qubits k := fun i => decide (i = j)

/-- The prover's phase operator on the distinguished coordinate, as in
Holler–Natarajan Definition 4.5. -/
noncomputable def pauliPhaseOperator {n k : ℕ} (B : RoundStep n) (j : Fin k) : Matrix (Qubits n) (Qubits n) ℂ :=
  pauliBasisMatrix B Y (coordinateMask j) * pauliBasisMatrix B Z (coordinateMask j) *
    pauliBasisMatrix B X (coordinateMask j)

def pauliPhaseWord {n k : ℕ} (B : RoundStep n) (j : Fin k) : Layered n :=
  pauliBasisWord B X (coordinateMask j) ++ pauliBasisWord B Z (coordinateMask j) ++
    pauliBasisWord B Y (coordinateMask j)

theorem pauliPhaseWord_run {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    runLayered (pauliPhaseWord B j) ψ = pauliPhaseOperator B j *ᵥ ψ := by
  simp only [pauliPhaseWord, pauliPhaseOperator, run_append, pauliBasisWord_run, Matrix.mulVec_mulVec, Matrix.mul_assoc]

noncomputable def pauliPhasePower {n k : ℕ} (B : RoundStep n) (j : Fin k) (p : ZMod 4) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  answerSign (p.val.testBit 1) • (if p.val.testBit 0 then pauliPhaseOperator B j else 1)

noncomputable def compiledPauliMatrix {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  pauliPhasePower B j g.phase * pauliNormalMatrix B g.word

noncomputable def phaseAnchorInput {n : ℕ} (ψ : QState n) : QState (n + 1) := withPacket ψ (fun _ => true)

private def scalarPhase {n : ℕ} (p : ℕ) : Layered (n + 1) :=
  List.replicate p [.s (packetWire n 1 0)]

private theorem scalarPhase_run {n : ℕ} (p : ℕ) (ψ : QState (n + 1)) (x : Qubits (n + 1)) :
    runLayered (scalarPhase p) ψ x = (if x (packetWire n 1 0) then Complex.I else 1) ^ p * ψ x := by
  induction p generalizing ψ with
  | zero => simp [scalarPhase, runLayered]
  | succ p ih =>
    change runLayered (scalarPhase p) ((Instr.s (packetWire n 1 0)).apply ψ) x = _
    rw [ih, nativePhaseGate_run, pow_succ, mul_assoc]

private theorem scalarPhase_anchored {n : ℕ} (p : ℕ) (ψ : QState n) :
    runLayered (scalarPhase p) (phaseAnchorInput ψ) = phaseAnchorInput ((Complex.I ^ p) • ψ) := by
  funext x
  rw [scalarPhase_run]
  by_cases h : x ∘ packetWire n 1 = (fun _ => true)
  · have hOne : x (packetWire n 1 0) = true := congrFun h 0
    simp only [phaseAnchorInput, withPacket, h, hOne, if_true, Pi.smul_apply, smul_eq_mul]
  · simp only [phaseAnchorInput, withPacket, if_neg h, mul_zero]

private theorem phaseSign_eq (b : Bool) : Complex.I ^ (if b then 2 else 0) = answerSign b := by
  cases b <;> simp [answerSign, Complex.I_sq]

/-- A native normal-form word applies the prover's phase operator for an
odd central exponent. A fixed initialized wire implements its scalar sign. -/
def compiledPauliWord {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) : Layered (n + 1) :=
  Steane.embedCircuit (coreWire n 1)
    (pauliNormalWord B g.word ++ (if g.phase.val.testBit 0 then pauliPhaseWord B j else [])) ++
    scalarPhase (if g.phase.val.testBit 1 then 2 else 0)

theorem compiledPauliWord_place {n m k : ℕ} (B : RoundStep n) (C : RoundStep m) (j : Fin k)
    (g : ExtendedPauli k) (e : Fin n ↪ Fin m) (f : Fin (n + 1) ↪ Fin (m + 1))
    (hBody : ∀ i, f (coreWire n 1 i) = coreWire m 1 (e i))
    (hAnchor : f (packetWire n 1 0) = packetWire m 1 0)
    (hNormal : pauliNormalWord C g.word = Steane.embedCircuit e (pauliNormalWord B g.word))
    (hPhase : pauliPhaseWord C j = Steane.embedCircuit e (pauliPhaseWord B j)) :
    compiledPauliWord C j g = Steane.embedCircuit f (compiledPauliWord B j g) := by
  have h : (coreWire n 1).trans f = e.trans (coreWire m 1) := Function.Embedding.ext hBody
  have hScalar (p : ℕ) : (scalarPhase p : Layered (m+1)) =
      Steane.embedCircuit f (scalarPhase p) := by
    simp only [scalarPhase,Steane.embedCircuit,List.map_replicate,List.map_cons,List.map_nil,
      Steane.embedInstr,hAnchor]
  cases hOdd : g.phase.val.testBit 0 with
  | false => simp only [compiledPauliWord,hOdd,Bool.false_eq_true,if_false,hNormal,List.append_nil,
      native_embedCircuit_append,native_embedCircuit_trans,h,← hScalar]
  | true => simp only [compiledPauliWord,hOdd,if_true,hNormal,hPhase,native_embedCircuit_append,
      native_embedCircuit_trans,h,← hScalar]

theorem compiledPauliWord_run {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) (ψ : QState n) :
    runLayered (compiledPauliWord B j g) (phaseAnchorInput ψ) =
      phaseAnchorInput (compiledPauliMatrix B j g *ᵥ ψ) := by
  unfold compiledPauliWord
  rw [run_append]
  rw [show ∀ w : Layered n, runLayered (Steane.embedCircuit (coreWire n 1) w) (phaseAnchorInput ψ) =
    phaseAnchorInput (runLayered w ψ) from fun w => withPacket_embed w ψ (fun _ => true)]
  rw [scalarPhase_anchored, phaseSign_eq, run_append, pauliNormalWord_run]
  simp only [compiledPauliMatrix, pauliPhasePower, Matrix.smul_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  split
  · rw [pauliPhaseWord_run, Matrix.mulVec_mulVec]
  · simp [runLayered]

private theorem phaseAnchorInput_smul {n : ℕ} (c : ℂ) (ψ : QState n) :
    c • phaseAnchorInput ψ = phaseAnchorInput (c • ψ) := by
  funext z
  simp only [phaseAnchorInput, withPacket, Pi.smul_apply, smul_eq_mul]
  split <;> simp

private theorem matrixProduct_isometry {A : Type*} [Fintype A] [DecidableEq A]
    (U V : Matrix A A ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) : (U * V)ᴴ * (U * V) = 1 := by
  calc
    _ = Vᴴ * (Uᴴ * U) * V := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, hV]

theorem pauliBasisMatrix_isometry {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    (pauliBasisMatrix B W a)ᴴ * pauliBasisMatrix B W a = 1 := by
  unfold pauliBasisMatrix
  rw [B.responseSign_hermitian, B.responseSign_square]

theorem pauliBasisMatrix_selfadjoint {n k : ℕ} (B : RoundStep n) (W : Axis) (a : Qubits k) :
    (pauliBasisMatrix B W a)ᴴ = pauliBasisMatrix B W a :=
  B.responseSign_hermitian _ _

theorem pauliNormalMatrix_isometry {n k : ℕ} (B : RoundStep n) (w : Fin k → ExtendedPauliLetter) :
    (pauliNormalMatrix B w)ᴴ * pauliNormalMatrix B w = 1 :=
  matrixProduct_isometry _ _ (matrixProduct_isometry _ _ (pauliBasisMatrix_isometry B _ _)
    (pauliBasisMatrix_isometry B _ _)) (pauliBasisMatrix_isometry B _ _)

theorem pauliPhaseOperator_isometry {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    (pauliPhaseOperator B j)ᴴ * pauliPhaseOperator B j = 1 :=
  matrixProduct_isometry _ _ (matrixProduct_isometry _ _ (pauliBasisMatrix_isometry B _ _)
    (pauliBasisMatrix_isometry B _ _)) (pauliBasisMatrix_isometry B _ _)

theorem pauliPhasePower_isometry {n k : ℕ} (B : RoundStep n) (j : Fin k) (p : ZMod 4) :
    (pauliPhasePower B j p)ᴴ * pauliPhasePower B j p = 1 := by
  have h (U : Matrix (Qubits n) (Qubits n) ℂ) (hU : Uᴴ * U = 1) (b : Bool) :
      (answerSign b • U)ᴴ * (answerSign b • U) = 1 := by
    cases b <;> simp [answerSign, hU]
  apply h
  split
  · exact pauliPhaseOperator_isometry B j
  · simp

theorem compiledPauliMatrix_isometry {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    (compiledPauliMatrix B j g)ᴴ * compiledPauliMatrix B j g = 1 :=
  matrixProduct_isometry _ _ (pauliPhasePower_isometry B j _) (pauliNormalMatrix_isometry B _)

theorem phaseBits_add_two (p : ZMod 4) :
    (p + 2).val.testBit 1 = !(p.val.testBit 1) ∧ (p + 2).val.testBit 0 = p.val.testBit 0 := by decide +revert

theorem compiledPauliMatrix_sign {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    compiledPauliMatrix B j (g * ExtendedPauli.central k 2) = -compiledPauliMatrix B j g := by
  rw [ExtendedPauli.central_mul_coords]
  obtain ⟨hs, hr⟩ := phaseBits_add_two g.phase
  have hSign (b : Bool) : answerSign (!b) = -answerSign b := by
    cases b <;> simp [answerSign]
  simp only [compiledPauliMatrix, pauliPhasePower, hs, hr, hSign, neg_smul, Matrix.neg_mul]

/-- Native execution of the regular-basis isometry uses actual pure-basis
prover responses and the phase convention of the extended Pauli group. -/
noncomputable def compiledPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    Layered (NativeFiniteChoice.width (n + 1) (2 * (2 + 3 * k))) :=
  nativeGroupDilation (extendedPauliDilationLabels k) (compiledPauliWord B j)

theorem compiledPauliDilation_run {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    let labels := extendedPauliDilationLabels k
    let tags := 2 * (2 + 3 * k)
    runLayered (compiledPauliDilation B j) (state tags (blankLabels tags (phaseAnchorInput ψ))) =
      state tags (fun y => phaseAnchorInput (fun a => (groupDilation (compiledPauliMatrix B j) *ᵥ ψ)
        (labels y, a))) := by
  dsimp only [compiledPauliDilation, nativeGroupDilation]
  rw [uniformDilation_run]
  congr 1
  funext y
  rw [compiledPauliWord_run, phaseAnchorInput_smul]
  apply congrArg phaseAnchorInput
  funext a
  rw [Pi.smul_apply, groupDilation_mulVec_entry, extendedPauli_tag_card, Nat.cast_pow, Nat.cast_ofNat,
    selectorScale_pow_twice]
  simp [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

end QSampVerif.HNTest
