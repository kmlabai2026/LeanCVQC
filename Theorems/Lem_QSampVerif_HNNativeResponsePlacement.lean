import Theorems.Lem_QSampVerif_HNNativeConditionedEffects
import Theorems.Lem_QSampVerif_NativeRoundSerializer

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity ExtendedPauli
open scoped Matrix

/-- Place both the response instructions and their ordered classical ports
on any ordered injective payload layout. -/
def placeSourceRound {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k) : RoundStep d :=
  ⟨B.inW.map e, Steane.embedCircuit e B.circ, B.outW.map e⟩

@[simp] theorem placeSourceRound_report_length {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k) :
    (placeSourceRound e B).outW.length = B.outW.length := List.length_map _

/-- The live source core is placed in its original wire order. Its
native loader and response therefore lift instruction for instruction. -/
theorem placeSourceRound_nativeResponse {k d : ℕ} (e : Fin k ↪ Fin d) (he : StrictMono e)
    (B : RoundStep k) (msg : Str) :
    (placeSourceRound e B).nativeResponse msg = Steane.embedCircuit e (B.nativeResponse msg) := by
  let small := (List.finRange k).filter (xmask B.inW (padEnc msg))
  let large := (List.finRange d).filter (xmask (B.inW.map e) (padEnc msg))
  have hList : large = small.map e := by
    apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_finRange d |>.filter _)
    · exact (List.Pairwise.map e (fun i j h => he h)
        (show small.Pairwise (· < ·) from (List.pairwise_lt_finRange k).filter _))
    · intro j
      change j ∈ (List.finRange d).filter _ ↔ j ∈ ((List.finRange k).filter _).map e
      simp only [List.mem_filter,List.mem_finRange,true_and,List.mem_map]
      constructor
      · intro h
        by_contra hOff
        have hn : ¬∃ i, e i = j := by
          rintro ⟨i,rfl⟩
          exact hOff ⟨i,(NativeRoundSerializer.xmask_embedded e B.inW (padEnc msg) i).symm.trans h,rfl⟩
        exact Bool.false_ne_true ((NativeRoundSerializer.xmask_outside e B.inW (padEnc msg) j hn).symm.trans h)
      · rintro ⟨i,hi,rfl⟩
        exact (NativeRoundSerializer.xmask_embedded e B.inW (padEnc msg) i).trans hi
  change singletonLayers ([large.map Instr.x] ++ Steane.embedCircuit e B.circ) =
    Steane.embedCircuit e (singletonLayers ([small.map Instr.x] ++ B.circ))
  rw [native_embedCircuit_singletonLayers,native_embedCircuit_append,hList]
  congr 2
  simp only [Steane.embedCircuit,List.map_cons,List.map_nil,List.map_map]
  rfl

private theorem embedOp_blockDiagonal {k d : ℕ} (e : Fin k ↪ Fin d)
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    embedOp M e = (Matrix.blockDiagonal (fun _ : PayloadSpectators e => M)).submatrix
      (wireSubsetBasisEquiv e) (wireSubsetBasisEquiv e) := by
  classical
  ext x y
  have h : (∀ j : Fin d, j ∉ Set.range e → x j = y j) ↔
      (wireSubsetBasisEquiv e x).2 = (wireSubsetBasisEquiv e y).2 := by
    exact ⟨fun he => funext fun j => he j.val j.property, fun he j hj => congrFun he ⟨j, hj⟩⟩
  simp only [embedOp, Matrix.of_apply, h, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  rfl

theorem embedOp_mul {k d : ℕ} (e : Fin k ↪ Fin d)
    (A B : Matrix (Qubits k) (Qubits k) ℂ) :
    embedOp (A * B) e = embedOp A e * embedOp B e := by
  classical
  simp only [embedOp_blockDiagonal, Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

theorem embedOp_adjoint {k d : ℕ} (e : Fin k ↪ Fin d) (A : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp A e)ᴴ = embedOp Aᴴ e := by
  classical
  simp only [embedOp_blockDiagonal, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

theorem embedOp_one {k d : ℕ} (e : Fin k ↪ Fin d) :
    embedOp (1 : Matrix (Qubits k) (Qubits k) ℂ) e = 1 := by
  classical
  rw [embedOp_blockDiagonal]
  change (Matrix.blockDiagonal (1 : PayloadSpectators e → Matrix (Qubits k) (Qubits k) ℂ)).submatrix _ _ = _
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

theorem embedOp_sub {k d : ℕ} (e : Fin k ↪ Fin d) (A B : Matrix (Qubits k) (Qubits k) ℂ) :
    embedOp (A - B) e = embedOp A e - embedOp B e := by
  ext x y
  simp only [embedOp, Matrix.of_apply, Matrix.sub_apply]
  split <;> simp

theorem embedOp_smul {k d : ℕ} {R : Type*} [SMulZeroClass R ℂ]
    (e : Fin k ↪ Fin d) (c : R) (A : Matrix (Qubits k) (Qubits k) ℂ) :
    embedOp (c • A) e = c • embedOp A e := by
  ext x y
  simp only [embedOp, Matrix.of_apply, Matrix.smul_apply]
  split <;> simp

theorem embedOp_diagonal {k d : ℕ} (e : Fin k ↪ Fin d) (f : Qubits k → ℂ) :
    embedOp (Matrix.diagonal f) e = Matrix.diagonal (fun x : Qubits d => f (x ∘ e)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [embedOp]
  · rw [Matrix.diagonal_apply_ne _ h]
    simp only [embedOp, Matrix.of_apply]
    split
    · rename_i hOutside
      apply Matrix.diagonal_apply_ne
      intro hData
      apply h
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun hData i
      · exact hOutside j hj
    · rfl

theorem placeSourceRound_responseMatrix {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k) (msg : Str) :
    (placeSourceRound e B).responseMatrix msg = embedOp (B.responseMatrix msg) e := by
  apply Matrix.mulVec_injective
  funext ψ x
  rw [RoundStep.responseMatrix_mulVec, NativeFirstSuccess.embedOp_mulVec_fiber]
  change runLayered (Steane.embedCircuit e B.circ) (loadX (B.inW.map e) (padEnc msg) ψ) x =
      (B.responseMatrix msg *ᵥ fun y => ψ (Steane.replaceBits e x y)) (x ∘ e)
  rw [Steane.runEmbedded_apply, NativeRoundSerializer.loadX_embedded, RoundStep.responseMatrix_mulVec]

private theorem report_ofFn_get {n : ℕ} (out : List (Fin n)) (x : Qubits n) :
    (List.ofFn fun j => x (out.get j)) = out.map x := by
  rw [show (fun j => x (out.get j)) = x ∘ out.get from rfl, ← List.map_ofFn, List.ofFn_get]

theorem placeSourceRound_report {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k) (x : Qubits d) :
    (List.ofFn fun j => x ((placeSourceRound e B).outW.get j)) =
      (List.ofFn fun j => (x ∘ e) (B.outW.get j)) := by
  simp only [report_ofFn_get, placeSourceRound, List.map_map]

theorem placeSourceRound_responseEffect {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k)
    (msg : Str) (predicate : Str → Bool) :
    (placeSourceRound e B).responseEffect msg predicate = embedOp (B.responseEffect msg predicate) e := by
  simp only [RoundStep.responseEffect, placeSourceRound_responseMatrix, embedOp_mul, embedOp_adjoint,
    embedOp_diagonal, placeSourceRound_report]

theorem placeSourceRound_responseSign {k d : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k)
    (msg : Str) (predicate : Str → Bool) :
    (placeSourceRound e B).responseSign msg predicate = embedOp (B.responseSign msg predicate) e := by
  simp only [RoundStep.responseSign, embedOp_sub, embedOp_smul, embedOp_one, placeSourceRound_responseEffect]

theorem embedOp_sum {k d : ℕ} {I : Type*} [Fintype I] (e : Fin k ↪ Fin d)
    (A : I → Matrix (Qubits k) (Qubits k) ℂ) : embedOp (∑ i, A i) e = ∑ i, embedOp (A i) e := by
  ext x y
  simp only [embedOp, Matrix.of_apply, Matrix.sum_apply]
  split <;> simp_all

theorem placeSourceRound_pauliMatrix {k d h : ℕ} (e : Fin k ↪ Fin d) (B : RoundStep k)
    (anchor : Fin h) (g : ExtendedPauli h) :
    compiledPauliMatrix (placeSourceRound e B) anchor g = embedOp (compiledPauliMatrix B anchor g) e := by
  have hAxis (w : Axis) (mask : Qubits h) : pauliBasisMatrix (placeSourceRound e B) w mask =
      embedOp (pauliBasisMatrix B w mask) e := by
    let m (len : ℕ) := (reportMask (w := len) mask).map Fin.val
    unfold pauliBasisMatrix
    rw [placeSourceRound_responseSign]
    exact congrArg (fun p => embedOp (B.responseSign (pureBasisCode h w) (parityReport (m p))) e)
      (placeSourceRound_report_length e B)
  simp only [compiledPauliMatrix, pauliPhasePower, pauliPhaseOperator, pauliNormalMatrix,
    embedOp_mul, embedOp_smul, hAxis]
  split <;> simp [embedOp_mul, embedOp_one]

end QSampVerif.HNTest.NativeLabel
