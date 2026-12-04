import Theorems.Lem_QSampVerif_HNNativeDephasingX
import Theorems.Lem_QSampVerif_HNDephasingPacket

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli
open scoped Matrix

abbrev regularTagWidth (n : ℕ) := NativeFiniteChoice.width (n + 1) (headTagTail 9 + 2)

private noncomputable def headedRegularLinear (n : ℕ) :
    (((ExtendedPauli 9 × ExtendedPauli 9) × Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) where
  toFun := headedRegularState
  map_add' u v := by
    unfold headedRegularState
    rw [← state_add]
    apply congrArg (state (headTagTail 9 + 2))
    funext r x
    simp only [phaseAnchorInput, withPacket, Pi.add_apply]
    split <;> simp
  map_smul' c v := by
    unfold headedRegularState
    rw [← state_smul]
    apply congrArg (state (headTagTail 9 + 2))
    funext r x
    simp only [phaseAnchorInput, withPacket, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> simp

private theorem headedRegularState_bornWeight {n : ℕ} (v : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n → ℂ) :
    bornWeight (headedRegularState v) = bornWeight v := by
  rw [headedRegularState, state_bornWeight]
  simp only [phaseAnchorInput, withPacket_bornWeight]
  simp only [bornWeight]
  let f (g : ExtendedPauli 9 × ExtendedPauli 9) : ℝ := ∑ a : Qubits n, ‖v (g, a)‖ ^ 2
  calc
    _ = ∑ g, f g := Fintype.sum_equiv (headedPauliLabels 9) _ f (fun _ => rfl)
    _ = _ := (Fintype.sum_prod_type
      (fun p : (ExtendedPauli 9 × ExtendedPauli 9) × Qubits n => ‖v p‖ ^ 2)).symm

/-- The signed representation on actual output wires, with its conjugation
flag in the post-H/S/H basis. -/
noncomputable def signedNativeChart (n : ℕ) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
  (nativeCircuitLinear (centralFlagBasis n 9)).comp
    ((headedRegularLinear n).comp (minusBasisEmbedding (n := 9) (A := Qubits n)).mulVecLin)

theorem signedNativeChart_apply {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    signedNativeChart n v =
      runLayered (centralFlagBasis n 9) (headedRegularState (minusBasisEmbedding *ᵥ v)) := by
  simp only [signedNativeChart, LinearMap.comp_apply, nativeCircuitLinear_apply, Matrix.mulVecLin_apply]
  rfl

theorem signedNativeChart_bornWeight {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (signedNativeChart n v) = bornWeight v := by
  rw [signedNativeChart_apply]
  exact (runLayered_preserves_born_weight _ _).trans
    ((headedRegularState_bornWeight _).trans (bornWeight_isometry _ minusBasisEmbedding_isometry _))

private theorem regularSigned_translate {n : ℕ} (g : ExtendedPauli 9) (v : MinusBasis 9 (Qubits n) → ℂ) :
    groupDilationAction g *ᵥ (minusBasisEmbedding *ᵥ v) = minusBasisEmbedding *ᵥ (minusSectorAction g *ᵥ v) := by
  have h := congrArg (fun M => M *ᵥ v) (minusSectorAction_intertwine (A := Qubits n) g)
  exact (Matrix.mulVec_mulVec _ _ _).trans (h.trans (Matrix.mulVec_mulVec _ _ _).symm)

theorem signedNativeChart_flag {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    runLayered (centralFlagZ n 9) (signedNativeChart n v) =
      signedNativeChart n ((sourceConjugationFlag (A := Qubits n)) *ᵥ v) := by
  have h := regularSigned_translate (central 9 2) v
  have hMinus : groupDilationAction (central 9 2) *ᵥ (minusBasisEmbedding *ᵥ v) = -(minusBasisEmbedding *ᵥ v) :=
    h.trans (by rw [minusSectorAction_centralTwo, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg])
  rw [signedNativeChart_apply, signedNativeChart_apply, centralFlagBasis_intertwines _ hMinus]
  apply congrArg (fun w => runLayered (centralFlagBasis n 9) (headedRegularState w))
  rw [regularSigned_translate, sourceConjugationFlag, Matrix.smul_mulVec, Matrix.mulVec_smul]

private theorem run_firstRegularX_signed {n : ℕ} (v : MinusBasis 9 (Qubits n) → ℂ) :
    runLayered (firstRegularX n) (headedRegularState (minusBasisEmbedding *ᵥ v)) =
      headedRegularState (minusBasisEmbedding *ᵥ (minusSectorAction (xWord (coordinateMask (0 : Fin 9))) *ᵥ v)) := by
  rw [run_firstRegularX, regularSigned_translate]

/-- The physical data wires of the native GH input. All other wires can
start at zero, including the phase anchor prior to its preparation. -/
def regularTagInputWire (n : ℕ) : Fin n ↪ Fin (regularTagWidth n) :=
  (coreWire n 1).trans (bodyWire (n + 1) (headTagTail 9 + 2))

private def initializeTagAnchor (n : ℕ) : Layered (regularTagWidth n) :=
  Steane.embedCircuit (bodyWire (n + 1) (headTagTail 9 + 2)) [[.x (packetWire n 1 0)]]

private theorem oneBitX_basis :
    runLayered ([[.x 0]] : Layered 1) (basisAmplitudes (fun _ => false)) =
      basisAmplitudes (fun _ => true) := by
  funext b
  have hUpdate (t : Bool) : Function.update b 0 t = fun _ => t := by
    funext i
    fin_cases i
    exact Function.update_self _ _ _
  have hBasis (t : Bool) : (b = fun _ => t) ↔ b 0 = t := by
    rw [funext_iff, Fin.forall_fin_one]
  cases hb : b 0
  all_goals
    have hNe : (fun _ : Fin 1 => true) ≠ (fun _ => false) := by
      intro h
      exact Bool.noConfusion (congrFun h 0)
    simp [runLayered, runLayer, Instr.apply, apply1, xMat, basisAmplitudes, hUpdate, hBasis, hb, hNe]

theorem run_initializeTagAnchor {n : ℕ} (ψ : QState n) :
    runLayered (initializeTagAnchor n) (Steane.onRegister (regularTagInputWire n) ψ) =
      state (headTagTail 9 + 2) (blankLabels (headTagTail 9 + 2) (phaseAnchorInput ψ)) := by
  rw [regularTagInputWire, ← Steane.onRegister_comp, ← Steane.withPacket_zero_onRegister,
    initializeTagAnchor, Steane.run_onRegister, blankLabels_onRegister]
  apply congrArg (Steane.onRegister _)
  change runLayered (Steane.embedCircuit (packetWire n 1) [[.x 0]]) _ = _
  exact withPacket_compute [[.x 0]] _ _ oneBitX_basis ψ

private noncomputable def acceptedAmplitude {m : ℕ} (answer : Fin m) : QState m →ₗ[ℂ] QState m where
  toFun v := fun x => if x answer then v x else 0
  map_add' u v := by funext x; cases h : x answer <;> simp [h]
  map_smul' c u := by funext x; cases h : x answer <;> simp [h]

/-- An arbitrary native continuation and one measured acceptance wire
define a contraction on the signed source output. -/
noncomputable def nativeSignedDetector {n : ℕ} (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n)) :
    (MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] QState (regularTagWidth n) :=
  ((acceptedAmplitude answer).comp (nativeCircuitLinear c)).comp (signedNativeChart n)

private theorem nativeSignedDetector_bornWeight {n : ℕ} (c : Layered (regularTagWidth n))
    (answer : Fin (regularTagWidth n)) (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (nativeSignedDetector c answer v) =
      ∑ x : Qubits (regularTagWidth n), if x answer then ‖runLayered c (signedNativeChart n v) x‖ ^ 2 else 0 := by
  unfold bornWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [nativeSignedDetector, LinearMap.comp_apply, nativeCircuitLinear_apply]
  have h : acceptedAmplitude answer (runLayered c (signedNativeChart n v)) x =
      if x answer then runLayered c (signedNativeChart n v) x else 0 := rfl
  rw [h]
  cases x answer <;> simp

theorem nativeSignedDetector_contracts {n : ℕ} (c : Layered (regularTagWidth n))
    (answer : Fin (regularTagWidth n)) (v : MinusBasis 9 (Qubits n) → ℂ) :
    bornWeight (nativeSignedDetector c answer v) ≤ bornWeight v := by
  rw [nativeSignedDetector_bornWeight]
  calc
    _ ≤ bornWeight (runLayered c (signedNativeChart n v)) := by
      apply Finset.sum_le_sum
      intro x _
      split <;> simp
    _ = _ := (runLayered_preserves_born_weight _ _).trans (signedNativeChart_bornWeight v)

private def insertMeasuredDephasingAxis {n : ℕ} (B : RoundStep n) (i : Fin 3) (b : Bool) :
    Layered (regularTagWidth n) :=
  if b then Steane.embedCircuit (regularTagInputWire n) (pauliBasisWord B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)))
  else []

private theorem run_insertMeasuredDephasingAxis {n : ℕ} (B : RoundStep n) (i : Fin 3) (b : Bool) (ψ : QState n) :
    runLayered (insertMeasuredDephasingAxis B i b) (Steane.onRegister (regularTagInputWire n) ψ) =
      Steane.onRegister (regularTagInputWire n)
        (if b then pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)) *ᵥ ψ else ψ) := by
  cases b
  · rfl
  · simp only [insertMeasuredDephasingAxis, if_true, Steane.run_onRegister, pauliBasisWord_run]

private def placedRegularX (n : ℕ) (i : Fin 3) : Layered (regularTagWidth n) :=
  if i = 1 then firstRegularX n else []

private def placedCentralFlagZ (n : ℕ) (i : Fin 3) : Layered (regularTagWidth n) :=
  if i = 2 then [] else centralFlagZ n 9

private def dephasingReadoutCore {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 3) :
    Layered (regularTagWidth n) :=
  initializeTagAnchor n ++ headedPauliDilation B anchor ++ placedRegularX n i ++ centralFlagBasis n 9 ++
    placedCentralFlagZ n i

/-- Native continuation for any of the three dephasing comparisons,
with an optional input parity reflection and an arbitrary output readout. -/
def nativeDephasingReadoutWord {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 3) (b : Bool)
    (c : Layered (regularTagWidth n)) : Layered (regularTagWidth n) :=
  insertMeasuredDephasingAxis B i b ++ dephasingReadoutCore B anchor i ++ c

theorem nativeDephasingReadoutWord_tag {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) :
    nativeDephasingReadoutWord B anchor 2 false c =
      Steane.embedCircuit (bodyWire (n + 1) (headTagTail 9 + 2)) [[.x (packetWire n 1 0)]] ++
        headedPauliDilation B anchor ++ centralFlagBasis n 9 ++ c := by
  simp [nativeDephasingReadoutWord,insertMeasuredDephasingAxis,dephasingReadoutCore,
    initializeTagAnchor,placedRegularX,placedCentralFlagZ]


private theorem threeWay {A : Type*} (a b c : A) (i : Fin 3) :
    (![a, b, c] : Fin 3 → A) i = if i = 1 then b else if i = 2 then c else a := by
  fin_cases i <;> rfl

private noncomputable def regularXMatrix (n : ℕ) : Matrix (MinusBasis 9 (Qubits n)) (MinusBasis 9 (Qubits n)) ℂ :=
  minusSectorAction (xWord (coordinateMask (0 : Fin 9)))

private noncomputable def dephasingReadoutState {n : ℕ} (i : Fin 3) (v : MinusBasis 9 (Qubits n) → ℂ) :
    MinusBasis 9 (Qubits n) → ℂ :=
  let z := if i = 1 then regularXMatrix n *ᵥ v else v
  if i = 2 then z else (sourceConjugationFlag (A := Qubits n)) *ᵥ z

private theorem run_dephasingReadoutCore {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (i : Fin 3) (ψ : QState n) :
    runLayered (dephasingReadoutCore B anchor i) (Steane.onRegister (regularTagInputWire n) ψ) =
      signedNativeChart n (dephasingReadoutState i (sourceSignedDilation B anchor *ᵥ ψ)) := by
  let v := sourceSignedDilation B anchor *ᵥ ψ
  have hSigned : groupDilation (compiledPauliMatrix B anchor) *ᵥ ψ = minusBasisEmbedding *ᵥ v := by
    have h := minusSectorDilation_embed (compiledPauliMatrix B anchor) (compiledPauliMatrix_sign B anchor)
    exact (congrArg (fun M => M *ᵥ ψ) h.symm).trans (Matrix.mulVec_mulVec _ _ _).symm
  let z := if i = 1 then regularXMatrix n *ᵥ v else v
  have hX : runLayered (placedRegularX n i) (headedRegularState (minusBasisEmbedding *ᵥ v)) =
      headedRegularState (minusBasisEmbedding *ᵥ z) := by
    by_cases hi : i = 1
    · simp only [placedRegularX, hi, if_true, z]
      exact run_firstRegularX_signed v
    · simp only [placedRegularX, hi, if_false, z]
      rfl
  have hAppend (u w : Layered (regularTagWidth n)) (x : QState (regularTagWidth n)) :
      runLayered (u ++ w) x = runLayered w (runLayered u x) := List.foldl_append
  simp only [dephasingReadoutCore, hAppend, run_initializeTagAnchor, run_headedPauliDilation, hSigned, hX]
  rw [← signedNativeChart_apply]
  by_cases hi : i = 2
  · simp only [placedCentralFlagZ, hi, if_true, dephasingReadoutState,
      z, v, show (2 : Fin 3) ≠ 1 from by decide, if_false]
    rfl
  · simp only [placedCentralFlagZ, hi, if_false, dephasingReadoutState]
    exact signedNativeChart_flag z
/-- With neither auxiliary reflection selected, the native extraction
prepares the full retained signed state before any output measurement. -/
theorem run_nativeDephasingReadoutWord_source {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (ψ : QState n) :
    runLayered (nativeDephasingReadoutWord B anchor 2 false c) (Steane.onRegister (regularTagInputWire n) ψ) =
      runLayered c (signedNativeChart n (sourceSignedDilation B anchor *ᵥ ψ)) := by
  have hAppend (u v : Layered (regularTagWidth n)) (φ : QState (regularTagWidth n)) :
      runLayered (u ++ v) φ = runLayered v (runLayered u φ) := List.foldl_append
  rw [nativeDephasingReadoutWord, hAppend, hAppend, run_insertMeasuredDephasingAxis,
    run_dephasingReadoutCore, dephasingReadoutState]
  simp only [Bool.false_eq_true, if_false, if_true, show (2 : Fin 3) ≠ 1 by decide]

/-- Exact native realizations of all six acceptance detectors in the
single-coordinate proof of HN Lemma 4.31. -/
theorem nativeDephasingReadoutWord_value {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (answer : Fin (regularTagWidth n))
    (i : Fin 3) (b : Bool) (ψ : QState n) :
    bornWeight (dephasingPacketDetector B anchor 0 (nativeSignedDetector c answer) i b ψ) =
      ∑ x : Qubits (regularTagWidth n), if x answer then
        ‖runLayered (nativeDephasingReadoutWord B anchor i b c)
          (Steane.onRegister (regularTagInputWire n) ψ) x‖ ^ 2 else 0 := by
  let φ := if b then pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)) *ᵥ ψ else ψ
  let v := sourceSignedDilation B anchor *ᵥ φ
  let u := dephasingReadoutState i v
  have hOpt : dephasingPacketDetector B anchor 0 (nativeSignedDetector c answer) i b ψ =
      dephasingInputDetectors B anchor 0 (nativeSignedDetector c answer) i φ := by
    cases b <;> simp only [dephasingPacketDetector, φ, Bool.false_eq_true, if_false, if_true,
      LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have hD : dephasingPacketDetector B anchor 0 (nativeSignedDetector c answer) i b ψ =
      nativeSignedDetector c answer u := by
    rw [hOpt]
    simp only [dephasingInputDetectors, threeWay, u, v, dephasingReadoutState]
    have hAxis : pauliAxisWord X (coordinateMask (0 : Fin 9)) = xWord (coordinateMask (0 : Fin 9)) := rfl
    by_cases h₁ : i = 1
    · simp only [h₁, show (1 : Fin 3) ≠ 2 from by decide, if_true, if_false,
        LinearMap.comp_apply, Matrix.mulVecLin_apply, regularXMatrix, hAxis]
    · by_cases h₂ : i = 2
      · simp only [h₂, show (2 : Fin 3) ≠ 1 from by decide, if_true, if_false,
          LinearMap.comp_apply, Matrix.mulVecLin_apply]
      · simp only [h₁, h₂, if_false, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  rw [hD, nativeSignedDetector_bornWeight]
  have hAppend (p w : Layered (regularTagWidth n)) (x : QState (regularTagWidth n)) :
      runLayered (p ++ w) x = runLayered w (runLayered p x) := List.foldl_append
  simp only [nativeDephasingReadoutWord, hAppend, run_insertMeasuredDephasingAxis, run_dephasingReadoutCore, u, v, φ]

/-- Its gate count is that of the output readout, the native GH isometry,
one optional prover parity reflection, and at most four additional gates. -/
theorem nativeDephasingReadoutWord_size {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (c : Layered (regularTagWidth n)) (i : Fin 3) (b : Bool) :
    numInstr (nativeDephasingReadoutWord B anchor i b c) ≤
      numInstr c + numInstr (flaggedPauliDilation B anchor) + parityFactorBudget B + 4 := by
  have hAppend (p w : Layered (regularTagWidth n)) : numInstr (p ++ w) = numInstr p + numInstr w := by simp [numInstr]
  have hStart : numInstr (initializeTagAnchor n) = 1 := NativeRoutedLookup.embedCircuit_numInstr _ _
  have hP : numInstr (insertMeasuredDephasingAxis B i b) ≤ parityFactorBudget B := by
    cases b
    · exact Nat.zero_le _
    · change numInstr (Steane.embedCircuit (regularTagInputWire n)
        (pauliBasisWord B (sourceDephasingAxis i) (coordinateMask (0 : Fin 9)))) ≤ _
      rw [NativeRoutedLookup.embedCircuit_numInstr]
      exact pauliBasisWord_numInstr_le _ _ _
  have hX : numInstr (placedRegularX n i) ≤ 1 := by
    unfold placedRegularX
    split
    · exact (firstRegularX_numInstr n).le
    · exact Nat.zero_le _
  have hZ : numInstr (placedCentralFlagZ n i) ≤ 2 := by
    unfold placedCentralFlagZ
    split
    · exact Nat.zero_le _
    · exact (centralFlagZ_numInstr n 9).le
  simp only [nativeDephasingReadoutWord, dephasingReadoutCore, flaggedPauliDilation, hAppend, hStart]
  omega

end QSampVerif.HNTest
