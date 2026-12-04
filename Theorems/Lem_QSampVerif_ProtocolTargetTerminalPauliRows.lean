import Theorems.Lem_QSampVerif_ProtocolTargetTerminalPauliChart

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout
open scoped Matrix Classical

noncomputable section

private abbrev TerminalStart (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length

private abbrev Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) :=
  NativeMeasuredWord (targetReadPadWidth v lam C j)

private abbrev TerminalWord (v n : ℕ) := NativeMeasuredWord (n*(3*7^v))

private def targetTerminalAcceptedRowsEquiv {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let k := TerminalStart lam C
    let h := C.outW.length
    (∀ i : Fin h, ↥(R.accept (k+i))) ≃ ↥(nativeTerminalPauliAccept v h π output) :=
  Equiv.subtypePiEquivPi.symm.trans
    ((targetTerminalReadWord v lam C).subtypeEquiv
      (fun w => (targetTerminalReadWord_mem π cap b output step msg raw w).symm))

/-- Group the terminal Z clear rows at a fixed original arbitrary
response and Pauli history. The returned matrix still uses the full
ciphertext map of that history and its surviving work registers. -/
theorem targetNativeTerminalPauliRows_eq {v lam ambient : ℕ} {C : TargetCircuit} {L : ℕ → Type*} {Outer : Type*}
    [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let k := TerminalStart lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let select (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : Word v lam C j) := R.accept j
    ∀ (U : ∀ j, Matrix (Word v lam C j × L (j+1)) (L j) ℂ)
      (chart : ∀ j, k ≤ j → j < k+h → L j ≃ Word v lam C j × L (j+1)),
    (∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (u : L j → ℂ), U j *ᵥ u = u ∘ (chart j h₁ h₂).symm) →
    ∀ (source : Qubits h → L last → ℂ) (ψ : L k → ℂ)
      (F : Matrix Outer (L last) ℂ),
    (∀ (w : ∀ i : Fin h, Word v lam C (k+i)) r,
      ψ ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (Word v lam C) k h w,r)) =
        nativeTerminalPauliInput π source (targetTerminalReadWord v lam C w,r)) →
    ∀ q : FutureUseMasks m k h,
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    (∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (F *ᵥ loadedSuffixPlain m L U select accept k h q y ψ)) =
    ∑ y ∈ nativeTerminalPauliAccept v h π output,
      let u (r : L last) := nativeTerminalPauliInput π source (y+qFlat.1,r)
      physicalConjugation F (amplitudeDensity u) := by
  intro R m k h last select accept U chart hU source ψ F hInput q table qFlat
  let eTable := terminalReadOutcomesEquiv select accept k h
  let e := eTable.symm.trans (targetTerminalAcceptedRowsEquiv π cap b output step msg raw)
  have hFlat (y : FutureUseOutcomes m select accept k h) :
      (e y).val = targetTerminalReadWord v lam C (fun i => (eTable.symm y i).val) := rfl
  have hRow (y : FutureUseOutcomes m select accept k h) :
      loadedSuffixPlain m L U select accept k h q y ψ =
        fun r => nativeTerminalPauliInput π source ((e y).val+qFlat.1,r) := by
    let a := eTable.symm y
    have hSlice := loadedSuffixPlain_terminalReadBasis U select accept k h chart hU q y ψ
    have hShift : terminalReadShifted select accept k h q y =
        terminalReadWordsEquiv (Word v lam C) k h (fun i => (a i).val+(table i).1) := by
      have he := terminalReadShifted_table (m := m) select accept k h table a
      have hTable : futureUseMasksEquiv m k h table = q := (futureUseMasksEquiv m k h).apply_symm_apply q
      have hRows : terminalReadOutcomesEquiv (m := m) select accept k h a = y := eTable.apply_symm_apply y
      rw [hTable,hRows] at he
      exact he
    rw [hSlice,hShift]
    funext r
    rw [hInput]
    apply congrArg (fun w => nativeTerminalPauliInput π source (w,r))
    exact (targetTerminalReadWord_add v lam C (fun i => (a i).val) (fun i => (table i).1)).trans
      (congrArg (·+qFlat.1) (hFlat y).symm)
  let term (y : TerminalWord v h) :=
    let u (r : L last) := nativeTerminalPauliInput π source (y+qFlat.1,r)
    physicalConjugation F (amplitudeDensity u)
  calc
    _ = ∑ y : FutureUseOutcomes m select accept k h, term (e y).val := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hRow]
      exact (physicalConjugation_dyad F _ _).symm
    _ = ∑ y : ↥(nativeTerminalPauliAccept v h π output), term y.val :=
      e.sum_comp (fun y : ↥(nativeTerminalPauliAccept v h π output) => term y.val)
    _ = _ := Finset.sum_coe_sort _ _

/-- The terminal clear rows give their exact accepted conditional
operator after an arbitrary fixed ciphertext map. -/
private theorem nativeTerminalPauliClearRows_lowWeight {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : Matrix B R ℂ) (q : TerminalWord v packets × TerminalWord v packets)
    (hLow : ∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).card < 3^v) :
    (∑ y ∈ nativeTerminalPauliAccept v packets π b,
      let u (r : R) := nativeTerminalPauliInput π ψ (y+q.1,r)
      physicalConjugation F (amplitudeDensity u)) =
    if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v packets q j) then
      physicalConjugation F (amplitudeDensity (ψ b)) else 0 := by
  simp only [amplitudeDensity,← map_sum,nativeTerminalPauliPlainRows_lowWeight π ψ b q hLow]
  split
  · rfl
  · exact map_zero _

/-- A trapped clear terminal row has zero output through the same fixed
ciphertext operator, including when its Pauli weight is high. -/
private theorem nativeTerminalPauliClearRows_trapZero {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : Matrix B R ℂ) (q : TerminalWord v packets × TerminalWord v packets) (j : Fin packets)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked) :
    (∑ y ∈ nativeTerminalPauliAccept v packets π b,
      let u (r : R) := nativeTerminalPauliInput π ψ (y+q.1,r)
      physicalConjugation F (amplitudeDensity u)) = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  have hz := nativeTerminalPauliDiagonal_trapZero π ψ b (fun _ => F) q j hTrap y hy
  rw [nativePacketDecodedPauliBranch_apply] at hz
  have hSign : PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) ≠ 0 := PauliBinary.sign_ne_zero _
  have hZero : F *ᵥ (fun r => nativeTerminalPauliInput π ψ (y+q.1,r)) = 0 :=
    (smul_eq_zero.mp hz).resolve_left hSign
  simp only [amplitudeDensity,physicalConjugation_dyad,hZero]
  ext z w
  simp only [Matrix.vecMulVec_apply,Pi.zero_apply,Pi.star_apply,zero_mul,Matrix.zero_apply]

/-- The terminal clear law holds for any fixed outer operator on the
remaining chart. In particular the operator may be formed directly
from every original raw reply on a prover of any workspace width. -/
theorem targetNativeTerminalPauliRows_ofOperator {v lam ambient : ℕ} {C : TargetCircuit} {L : ℕ → Type*} {Outer : Type*}
    [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let k := TerminalStart lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let select (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : Word v lam C j) := R.accept j
    ∀ (U : ∀ j, Matrix (Word v lam C j × L (j+1)) (L j) ℂ)
      (chart : ∀ j, k ≤ j → j < k+h → L j ≃ Word v lam C j × L (j+1)),
    (∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (u : L j → ℂ), U j *ᵥ u = u ∘ (chart j h₁ h₂).symm) →
    ∀ (source : Qubits h → L last → ℂ) (ψ : L k → ℂ)
      (F : Matrix Outer (L last) ℂ),
    (∀ (w : ∀ i : Fin h, Word v lam C (k+i)) r,
      ψ ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (Word v lam C) k h w,r)) =
        nativeTerminalPauliInput π source (targetTerminalReadWord v lam C w,r)) →
    ∀ q : FutureUseMasks m k h,
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    let result := ∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (F *ᵥ loadedSuffixPlain m L U select accept k h q y ψ)
    ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).card < 3^v) →
      result = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
        physicalConjugation F (amplitudeDensity (source output)) else 0) ∧
    (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked → result = 0) := by
  intro R m k h last select accept U chart hU source ψ F hInput q table qFlat result
  have hRows : result =
      ∑ y ∈ nativeTerminalPauliAccept v h π output,
        let u (r : L last) := nativeTerminalPauliInput π source (y+qFlat.1,r)
        physicalConjugation F (amplitudeDensity u) :=
    targetNativeTerminalPauliRows_eq π cap b output step msg raw U chart hU source ψ F hInput q
  exact ⟨fun hLow => hRows.trans (nativeTerminalPauliClearRows_lowWeight π source output F qFlat hLow),
    fun j hTrap => hRows.trans (nativeTerminalPauliClearRows_trapZero π source output F qFlat j hTrap)⟩

/-- The literal terminal Pauli path has the compiled conditional row
whenever its low-weight errors pass the original decoder. A checked
trap hit kills the same chronological branch at any Pauli weight. -/
theorem targetNativeTerminalPauliRows_factor {v lam ambient : ℕ} {C : TargetCircuit} {L A : ℕ → Type*}
    [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)] [∀ j, Fintype (A j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let k := TerminalStart lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let select (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : Word v lam C j) := R.accept j
    ∀ (U : ∀ j, Matrix (Word v lam C j × L (j+1)) (L j) ℂ)
      (chart : ∀ j, k ≤ j → j < k+h → L j ≃ Word v lam C j × L (j+1)),
    (∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (u : L j → ℂ), U j *ᵥ u = u ∘ (chart j h₁ h₂).symm) →
    ∀ (source : Qubits h → L last → ℂ) (ψ : L k → ℂ)
      (physical : ∀ j, Word v lam C j × A j ≃ Qubits ambient)
      (W : ∀ j, Matrix (Word v lam C j × L (j+1)) (L j) ℂ)
      (K : Matrix (Qubits ambient) (L k) ℂ)
      (endPad : Matrix (L last) (L last) ℂ),
    (∀ (w : ∀ i : Fin h, Word v lam C (k+i)) r,
      ψ ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (Word v lam C) k h w,r)) =
        nativeTerminalPauliInput π source (targetTerminalReadWord v lam C w,r)) →
    ∀ q : FutureUseMasks m k h,
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    let F := R.fixedPauliOperator physical W k h q K * endPad
    let result := ∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (R.fixedPauliOperator physical W k h q K *ᵥ
        (endPad *ᵥ loadedSuffixPlain m L U select accept k h q y ψ))
    ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).card < 3^v) →
      result = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
        physicalConjugation F (amplitudeDensity (source output)) else 0) ∧
    (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked → result = 0) := by
  intro R m k h last select accept U chart hU source ψ physical W K endPad hInput q table qFlat F result
  simp only [result,Matrix.mulVec_mulVec]
  exact targetNativeTerminalPauliRows_ofOperator π cap b output step msg raw U chart hU source ψ F hInput q

end

end QSampVerif
