import Theorems.Lem_QSampVerif_HNNativeDataTag
import Theorems.Lem_QSampVerif_HNExtractedPreparation

set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag ExtendedPauli
open scoped Matrix

/-- The original conjugation flag remains available after extracting the nine data bits. -/
def retainedFlagWire (n : ℕ) : Fin (regularTagWidth n) :=
  selectorWire (n + 1) regularTagCount 0

private theorem flagBitPhase_onSelector (n : ℕ) :
    bitPhaseWord (retainedFlagWire n) =
      Steane.embedCircuit (selectorWire (n + 1) regularTagCount) (bitPhaseWord 0) := rfl

private theorem centralFlagZ_eq_retainedFlag (n : ℕ) :
    centralFlagZ n 9 = bitPhaseWord (retainedFlagWire n) := rfl

private theorem retainedDataTagCircuit_flag (v : QState regularTagCount) :
    runLayered retainedDataTagCircuit (bitPhase 0 v) = bitPhase 0 (runLayered retainedDataTagCircuit v) := by
  apply run_flatten_commutes
  intro w hw u
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  apply TagCoordinate.dataChart_phase_offCoordinate
  · intro h
    have he := congrArg Fin.val h
    change 0 = k.val + 1 + 1 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change 0 = 9 + (9 + k.val) + 1 + 1 at he
    omega

private def retainedDataChartTail (n : ℕ) : Layered (regularTagWidth n) :=
  Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit

/-- The implemented chart of signed source amplitudes onto literal retained
data and flag wires, preserving the remaining tag and body registers. -/
noncomputable def retainedSignedDataChart (n : ℕ) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
  (nativeCircuitLinear (retainedDataChartTail n)).comp (signedNativeChart n)

theorem retainedSignedDataChart_apply {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n v =
      runLayered (retainedDataBasis n) (headedRegularState (minusBasisEmbedding *ᵥ v)) := by
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply, signedNativeChart_apply]
  exact (List.foldl_append ..).symm

theorem retainedSignedDataChart_bornWeight {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (retainedSignedDataChart n v) = bornWeight v := by
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  exact (runLayered_preserves_born_weight _ _).trans (signedNativeChart_bornWeight v)

private theorem embed_regular_action {n : ℕ} (g : ExtendedPauli 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    groupDilationAction g *ᵥ (minusBasisEmbedding *ᵥ v) =
      minusBasisEmbedding *ᵥ (minusSectorAction g *ᵥ v) := by
  have h := congrArg (fun m => m *ᵥ v) (minusSectorAction_intertwine (A := Qubits n) g)
  exact (Matrix.mulVec_mulVec _ _ _).trans (h.trans (Matrix.mulVec_mulVec _ _ _).symm)

theorem retainedSignedDataChart_X {n : ℕ} (j : Fin 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (xWord (coordinateMask j)) *ᵥ v) =
      runLayered (bitFlipWord (retainedDataWire n j)) (retainedSignedDataChart n v) := by
  simp only [retainedSignedDataChart_apply, ← embed_regular_action]
  exact retainedDataBasis_X j (minusBasisEmbedding *ᵥ v)

theorem retainedSignedDataChart_Z {n : ℕ} (j : Fin 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (zWord (coordinateMask j)) *ᵥ v) =
      runLayered (bitPhaseWord (retainedDataWire n j)) (retainedSignedDataChart n v) := by
  have hV : groupDilationAction (central 9 2) *ᵥ (minusBasisEmbedding *ᵥ v) = -(minusBasisEmbedding *ᵥ v) := by
    rw [embed_regular_action, minusSectorAction_centralTwo, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
  simp only [retainedSignedDataChart_apply, ← embed_regular_action]
  exact retainedDataBasis_Z j _ hV

theorem retainedSignedDataChart_flag {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (sourceConjugationFlag *ᵥ v) =
      runLayered (bitPhaseWord (retainedFlagWire n)) (retainedSignedDataChart n v) := by
  have hV (w : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
      runLayered (centralFlagBasis n 9) (headedRegularState w) =
        state regularTagCount (fun b a => runLayered ([[.h 1], [.s 0], [.h 0]] : Layered regularTagCount)
          (fun t => regularTagAmplitudes w t a) b) := by
    have hC : centralFlagBasis n 9 =
        Steane.embedCircuit (selectorWire (n + 1) regularTagCount) [[.h 1], [.s 0], [.h 0]] := rfl
    rw [hC, headedRegularState_eq_regularTagAmplitudes, run_onSelector]
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  rw [← signedNativeChart_flag v, centralFlagZ_eq_retainedFlag]
  simp only [retainedDataChartTail, flagBitPhase_onSelector, signedNativeChart_apply, hV, run_onSelector]
  apply congrArg (state regularTagCount)
  funext b a
  simp only [run_bitPhaseWord, retainedDataTagCircuit_flag]

private def nativeBitY {m : ℕ} (i : Fin m) : Layered m :=
  [[.s i], [.s i], [.s i], [.x i], [.s i]]

private theorem run_nativeBitY {m : ℕ} (i : Fin m) (v : QState m) :
    runLayered (nativeBitY i) v = Complex.I • bitFlip i (bitPhase i v) := by
  funext b
  have hX (w : QState m) (x : Qubits m) :
      (Instr.x i).apply w x = w (flipAt i x) := congrFun (run_bitFlipWord i w) x
  change (Instr.s i).apply ((Instr.x i).apply
    ((Instr.s i).apply ((Instr.s i).apply ((Instr.s i).apply v)))) b = _
  simp only [nativePhaseGate_run, hX, bitFlip, bitPhase, Pi.smul_apply, smul_eq_mul, flipAt_apply_eq]
  cases b i <;> simp [answerSign]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul], neg_mul]

/-- The flag-corrected Y from Section 12.3 is the usual Y on the first
retained data wire and Z on the conjugation flag. -/
def nativeCorrectedY (n : ℕ) (j : Fin 9) : Layered (regularTagWidth n) :=
  nativeBitY (retainedDataWire n j) ++ bitPhaseWord (retainedFlagWire n)

private theorem correctedY_logical {A : Type*} [Fintype A] [DecidableEq A] (j : Fin 9)
    (v : MinusBasis 9 A → ℂ) :
    minusSectorAction (yWord (coordinateMask j)) *ᵥ v =
      Complex.I • (sourceConjugationFlag *ᵥ (minusSectorAction (xWord (coordinateMask j)) *ᵥ
        (minusSectorAction (zWord (coordinateMask j)) *ᵥ v))) := by
  have h := congrArg (fun x : MinusBasis 9 A → ℂ => Complex.I • x) (sourceConjugationFlag_product A j v)
  rw [smul_smul, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_smul] at h
  exact h.symm

theorem retainedSignedDataChart_correctedY {n : ℕ} (j : Fin 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (yWord (coordinateMask j)) *ᵥ v) =
      runLayered (nativeCorrectedY n j) (retainedSignedDataChart n v) := by
  rw [correctedY_logical, map_smul, retainedSignedDataChart_flag, retainedSignedDataChart_X, retainedSignedDataChart_Z]
  have hRun (u w : Layered (regularTagWidth n)) (z : QState (regularTagWidth n)) :
      runLayered (u ++ w) z = runLayered w (runLayered u z) := List.foldl_append
  simp only [nativeCorrectedY, hRun, run_nativeBitY, Steane.runLayered_smul, run_bitFlipWord, run_bitPhaseWord]

/-- Native Pauli stages in the paper's order X₁, Z₁, …, X₉, Z₉,
then the corrected Y on the first retained qubit. -/
def nativeSourceTwirlWord (n : ℕ) (i : Fin 19) : Layered (regularTagWidth n) :=
  if h : i.val < 18 then
    let j : Fin 9 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then bitFlipWord (retainedDataWire n j) else bitPhaseWord (retainedDataWire n j)
  else nativeCorrectedY n 0

/-- The represented group element corresponding to one of the 19 operators. -/
def sourceTwirlTagElement (i : Fin 19) : ExtendedPauli 9 :=
  if h : i.val < 18 then
    let j : Fin 9 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then xWord (coordinateMask j) else zWord (coordinateMask j)
  else yWord (coordinateMask 0)

theorem retainedSignedDataChart_twirlWord {n : ℕ} (i : Fin 19) (v : MinusBasis 9 (Qubits n) → ℂ) :
    retainedSignedDataChart n (minusSectorAction (sourceTwirlTagElement i) *ᵥ v) =
      runLayered (nativeSourceTwirlWord n i) (retainedSignedDataChart n v) := by
  unfold nativeSourceTwirlWord sourceTwirlTagElement
  by_cases h : i.val < 18
  · simp only [h, dif_pos]
    by_cases hEven : i.val % 2 = 0
    · simp only [hEven, if_true]
      exact retainedSignedDataChart_X _ v
    · simp only [hEven, if_false]
      exact retainedSignedDataChart_Z _ v
  · simp only [h]
    exact retainedSignedDataChart_correctedY _ v

theorem nativeSourceTwirlWord_size (n : ℕ) (i : Fin 19) : numInstr (nativeSourceTwirlWord n i) ≤ 7 := by
  unfold nativeSourceTwirlWord
  by_cases h : i.val < 18
  · simp only [h, dif_pos]
    by_cases hEven : i.val % 2 = 0
    · simp only [hEven, if_true]
      change 1 ≤ 7
      decide
    · simp only [hEven, if_false]
      change 2 ≤ 7
      decide
  · simp only [h]
    change 7 ≤ 7
    exact le_rfl

/-- The nineteen terms address the corresponding extracted preparation axis. -/
def sourceTwirlCoordinate (i : Fin 19) : Axis × Fin 9 :=
  if h : i.val < 18 then
    (if i.val % 2 = 0 then X else Z, ⟨i.val / 2, by omega⟩)
  else (Y, 0)

theorem sourceTwirlTagElement_eq_axis (i : Fin 19) :
    sourceTwirlTagElement i = pauliAxisWord (sourceTwirlCoordinate i).1 (coordinateMask (sourceTwirlCoordinate i).2) := by
  unfold sourceTwirlTagElement sourceTwirlCoordinate
  by_cases h : i.val < 18
  · simp only [h, dif_pos]
    by_cases he : i.val % 2 = 0 <;> simp only [he, if_true, if_false] <;> rfl
  · simp only [h]
    rfl

theorem sourceTwirlAxis_isPauli (i : Fin 19) :
    (sourceTwirlCoordinate i).1 ≠ F ∧ (sourceTwirlCoordinate i).1 ≠ G := by
  unfold sourceTwirlCoordinate
  split
  · split
    · exact (by decide : X ≠ F ∧ X ≠ G)
    · exact (by decide : Z ≠ F ∧ Z ≠ G)
  · decide

/-- The physical twirl Word and the tensor operator used by
`sourcePreparationIsometry` represent exactly the same signed action. -/
theorem sourcePreparation_twirlTagMatrix {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 19) :
    let site := sourceTwirlCoordinate i
    sourceAxisSite 9 (MinusBasis 9 (Qubits n)) site.2 site.1 *ₘ sourcePreparationIsometry B anchor =
      sourceCanonicalChart 9 (Qubits n) *ₘ
        (minusSectorAction (sourceTwirlTagElement i) *ₘ sourceSignedDilation B anchor) := by
  let site := sourceTwirlCoordinate i
  let E := sourceCanonicalChart 9 (Qubits n)
  let P := sourceAxisSite 9 (MinusBasis 9 (Qubits n)) site.2 site.1
  let U := minusSectorAction (A := Qubits n) (sourceTwirlTagElement i)
  let V := sourceSignedDilation B anchor
  have h : E *ₘ U = P *ₘ E := by
    have hs := sourceCanonicalChart_coordinate (A := Qubits n) site.1 site.2
    rw [canonicalAxisParity_pauli _ _ (sourceTwirlAxis_isPauli i)] at hs
    exact (congrArg (fun g => E *ₘ minusSectorAction g) (sourceTwirlTagElement_eq_axis i)).trans hs
  change P *ₘ (E *ₘ V) = E *ₘ (U *ₘ V)
  calc
    _ = (P *ₘ E) *ₘ V := (Matrix.mul_assoc _ _ _).symm
    _ = (E *ₘ U) *ₘ V := congrArg (fun M => M *ₘ V) h.symm
    _ = _ := Matrix.mul_assoc _ _ _

end QSampVerif.HNTest
