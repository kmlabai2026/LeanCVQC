import Theorems.Lem_QSampVerif_HNSourceDilation
import Theorems.Lem_QSampVerif_NativeHeadPhase

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli
open scoped Matrix

/-- The rest of the two regular-group tags after the first central exponent. -/
abbrev headTagTail (k : ℕ) : ℕ := 3 * k + (2 + 3 * k)

private def controlPairEquiv (n : ℕ) : Qubits (n + 2) ≃ Qubits 2 × Qubits n where
  toFun x := (![x 0, x 1], Fin.tail (Fin.tail x))
  invFun p := controlCons (p.1 0) (controlCons (p.1 1) p.2)
  left_inv x := by
    funext i
    refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
  right_inv p := by
    rcases p with ⟨h, t⟩
    change (![h 0, h 1], t) = (h, t)
    congr 1
    funext i
    fin_cases i <;> rfl

/-- Lay out the first two selector bits as the central exponent of the
first group tag. All other group coordinates remain binary spectators. -/
def headedPauliLabels (k : ℕ) : Qubits (headTagTail k + 2) ≃ ExtendedPauli k × ExtendedPauli k :=
  (controlPairEquiv (headTagTail k)).trans
    (((Equiv.refl _).prodCongr (qubitsAppendEquiv (3 * k) (2 + 3 * k))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr
          ((Equiv.prodCongr phaseTag (wordTag k)).trans
            { toFun := fun p => ⟨p.1, p.2⟩
              invFun := fun g => (g.phase, g.word)
              left_inv := fun p => by cases p; rfl
              right_inv := fun g => by cases g; rfl })
          (normalTag k))))

private theorem headedPauliLabels_apply {k : ℕ} (lo hi : Bool) (r : Qubits (headTagTail k)) :
    headedPauliLabels k (controlCons lo (controlCons hi r)) =
      (⟨phaseTag ![lo, hi], wordTag k ((qubitsAppendEquiv (3 * k) (2 + 3 * k) r).1)⟩,
        normalTag k ((qubitsAppendEquiv (3 * k) (2 + 3 * k) r).2)) := rfl

private theorem headTag_count (k : ℕ) : headTagTail k + 2 = 2 * (2 + 3 * k) := by unfold headTagTail; omega

private theorem central_inv {k : ℕ} (p : ZMod 4) :
    (central k p)⁻¹ = central k (-p) := by
  apply inv_eq_of_mul_eq_one_left
  rw [central_mul, neg_add_cancel]
  rfl

private theorem headedPauliLabels_hi {k : ℕ} (lo hi : Bool) (r : Qubits (headTagTail k)) :
    headedPauliLabels k (controlCons lo (controlCons (!hi) r)) =
      (central k 2 * (headedPauliLabels k (controlCons lo (controlCons hi r))).1,
        (headedPauliLabels k (controlCons lo (controlCons hi r))).2) := by
  simp only [headedPauliLabels_apply, central_left_coords, Prod.mk.injEq, and_true]
  refine congrArg (fun p => ExtendedPauli.mk p _) ?_
  rw [add_comm]
  exact phaseTag_flip_high ![lo, hi]

private theorem headedPauliLabels_rotate {k : ℕ} (lo hi : Bool) (r : Qubits (headTagTail k)) :
    headedPauliLabels k (controlCons (!lo) (controlCons (xor hi (!lo)) r)) =
      ((central k 1)⁻¹ * (headedPauliLabels k (controlCons lo (controlCons hi r))).1,
        (headedPauliLabels k (controlCons lo (controlCons hi r))).2) := by
  simp only [headedPauliLabels_apply, central_inv, central_left_coords, Prod.mk.injEq, and_true]
  refine congrArg (fun p => ExtendedPauli.mk p _) ?_
  cases lo <;> cases hi <;> decide

private theorem regularTranslation {G A : Type*} [Group G] [Fintype G] [Fintype A]
    [DecidableEq G] [DecidableEq A] (g : G) (ψ : (G × G) × A → ℂ) (p : (G × G) × A) :
    (groupDilationAction g *ᵥ ψ) p = ψ ((g⁻¹ * p.1.1, p.1.2), p.2) := by
  classical
  simp [Matrix.mulVec, dotProduct, groupDilationAction_entry]

/-- The compiled regular dilation before the three-gate conjugation flag change. -/
def headedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    Layered (width (n + 1) (headTagTail k + 2)) :=
  uniformDilation (headTagTail k + 2) (fun y =>
    compiledPauliWord B j ((headedPauliLabels k y).2 * (headedPauliLabels k y).1⁻¹))

private theorem phaseAnchor_smul {n : ℕ} (c : ℂ) (ψ : QState n) :
    c • phaseAnchorInput ψ = phaseAnchorInput (c • ψ) := by
  funext z
  simp only [phaseAnchorInput, withPacket, Pi.smul_apply, smul_eq_mul]
  split <;> simp

/-- The original Gowers–Hatami isometry, placed on explicit binary phase
and word tracks with its phase anchor and fresh scratch. -/
noncomputable def headedRegularState {n k : ℕ} (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) :
    QState (width (n + 1) (headTagTail k + 2)) :=
  state (headTagTail k + 2) (fun y => phaseAnchorInput (fun a => v (headedPauliLabels k y, a)))

theorem run_headedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    runLayered (headedPauliDilation B j)
      (state (headTagTail k + 2) (blankLabels (headTagTail k + 2) (phaseAnchorInput ψ))) =
        headedRegularState (groupDilation (compiledPauliMatrix B j) *ᵥ ψ) := by
  rw [headedPauliDilation, uniformDilation_run, headedRegularState]
  congr 1
  funext y
  rw [compiledPauliWord_run, phaseAnchor_smul]
  apply congrArg phaseAnchorInput
  funext a
  rw [Pi.smul_apply, groupDilation_mulVec_entry, extendedPauli_tag_card, Nat.cast_pow, Nat.cast_ofNat,
    show selectorScale ^ (headTagTail k + 2) = _ by
      calc
        _ = selectorScale ^ (2 * (2 + 3 * k)) := congrArg (selectorScale ^ ·) (headTag_count k)
        _ = _ := selectorScale_pow_twice (2 + 3 * k)]
  simp [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]

/-- Native three-gate conjugation-flag change of basis. -/
def centralFlagBasis (n k : ℕ) : Layered (width (n + 1) (headTagTail k + 2)) :=
  Steane.embedCircuit (headPhaseWires (width (n + 1) (headTagTail k))) headPhaseBasis

/-- Native reflection of the measured conjugation flag. -/
def centralFlagZ (n k : ℕ) : Layered (width (n + 1) (headTagTail k + 2)) :=
  Steane.embedCircuit (headPhaseWires (width (n + 1) (headTagTail k))) headPhaseZ

@[simp] theorem centralFlagBasis_numInstr (n k : ℕ) : numInstr (centralFlagBasis n k) = 3 := by
  exact NativeRoutedLookup.embedCircuit_numInstr _ _

@[simp] theorem centralFlagZ_numInstr (n k : ℕ) : numInstr (centralFlagZ n k) = 2 := by
  exact NativeRoutedLookup.embedCircuit_numInstr _ _

/-- The compiled extraction followed by its physical flag basis. -/
def flaggedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) :
    Layered (width (n + 1) (headTagTail k + 2)) :=
  headedPauliDilation B j ++ centralFlagBasis n k

theorem run_flaggedPauliDilation {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    runLayered (flaggedPauliDilation B j)
      (state (headTagTail k + 2) (blankLabels (headTagTail k + 2) (phaseAnchorInput ψ))) =
      runLayered (centralFlagBasis n k) (headedRegularState (groupDilation (compiledPauliMatrix B j) *ᵥ ψ)) := by
  unfold flaggedPauliDilation runLayered
  rw [List.foldl_append]
  change runLayered (centralFlagBasis n k) (runLayered (headedPauliDilation B j) _) = _
  rw [run_headedPauliDilation]
  rfl

theorem flaggedPauliDilation_numInstr_le {n k : ℕ} (B : RoundStep n) (j : Fin k)
    (size : ℕ) (hSize : ∀ g, numInstr (compiledPauliWord B j g) ≤ size) :
    numInstr (flaggedPauliDilation B j) ≤ (headTagTail k + 2) + 152 ^ (headTagTail k + 2) * (size + 1) + 3 := by
  have h : numInstr (flaggedPauliDilation B j) =
      numInstr (headedPauliDilation B j) + numInstr (centralFlagBasis n k) := by
    simp [flaggedPauliDilation, numInstr]
  rw [h, centralFlagBasis_numInstr]
  exact Nat.add_le_add_right (uniformDilation_numInstr_le _ _ size (fun _ => hSize _)) 3

private noncomputable def flagSlices {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) (b : Qubits 2) :
    QState (width (n + 1) (headTagTail k)) :=
  state (headTagTail k) (fun r => phaseAnchorInput (fun a =>
    v (headedPauliLabels k (controlCons (b 0) (controlCons (b 1) r)), a)))

private theorem regularState_eq_slices {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) :
    headedRegularState v = state 2 (flagSlices v) :=
  state_headPhase _ _

private theorem flagSlices_smul {n k : ℕ} (c : ℂ)
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) (b : Qubits 2) :
    flagSlices (c • v) b = c • flagSlices v b := by
  unfold flagSlices
  rw [← state_smul]
  congr 1
  funext r
  rw [phaseAnchor_smul]
  rfl

private theorem flagSlices_minus {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ)
    (hv : groupDilationAction (central k 2) *ᵥ v = -v) (lo : Bool) :
    flagSlices v ![lo, true] = (-1 : ℂ) • flagSlices v ![lo, false] := by
  unfold flagSlices
  rw [← state_smul]
  congr 1
  funext r
  rw [phaseAnchor_smul]
  apply congrArg phaseAnchorInput
  funext a
  have h := congrFun hv (headedPauliLabels k (controlCons lo (controlCons false r)), a)
  rw [regularTranslation, central_inv, show -(2 : ZMod 4) = 2 by decide] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
  have hLabels : headedPauliLabels k (controlCons lo (controlCons true r)) =
      (central k 2 * (headedPauliLabels k (controlCons lo (controlCons false r))).1,
        (headedPauliLabels k (controlCons lo (controlCons false r))).2) :=
    headedPauliLabels_hi lo false r
  rw [hLabels]
  exact h

private theorem flagSlices_rotate {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) (b : Qubits 2) :
    flagSlices (groupDilationAction (central k 1) *ᵥ v) b = flagSlices v ![!(b 0), xor (b 1) (!(b 0))] := by
  unfold flagSlices
  congr 1
  funext r
  apply congrArg phaseAnchorInput
  funext a
  rw [regularTranslation]
  change v (((central k 1)⁻¹ * _, _), a) =
    v (headedPauliLabels k (controlCons (!(b 0)) (controlCons (xor (b 1) (!(b 0))) r)), a)
  rw [headedPauliLabels_rotate]

private theorem centralFlagBasis_run {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ) :
    runLayered (centralFlagBasis n k) (headedRegularState v) =
      state 2 (fun b x => runLayered headPhaseBasis (fun b' => flagSlices v b' x) b) := by
  rw [regularState_eq_slices]
  exact run_headPhaseWires _ _

/-- On the physical minus sector, the normalized order-four translation is
the actual native Z reflection on the first wire after the basis change. -/
theorem centralFlagBasis_intertwines {n k : ℕ}
    (v : (ExtendedPauli k × ExtendedPauli k) × Qubits n → ℂ)
    (hv : groupDilationAction (central k 2) *ᵥ v = -v) :
    runLayered (centralFlagZ n k) (runLayered (centralFlagBasis n k) (headedRegularState v)) =
      runLayered (centralFlagBasis n k)
        (headedRegularState ((-Complex.I) • (groupDilationAction (central k 1) *ᵥ v))) := by
  rw [centralFlagBasis_run, centralFlagBasis_run]
  change runLayered (Steane.embedCircuit (headPhaseWires _) headPhaseZ) (state 2 _) = _
  rw [run_headPhaseWires]
  congr 1
  funext b a
  rw [run_headPhaseZ]
  have hSlices (b' : Qubits 2) :
      flagSlices ((-Complex.I) • (groupDilationAction (central k 1) *ᵥ v)) b' a =
        (-Complex.I) * phaseRotation (fun t => flagSlices v t a) b' := by
    rw [flagSlices_smul, flagSlices_rotate]
    rfl
  simp only [hSlices]
  change _ = runLayered headPhaseBasis ((-Complex.I) • phaseRotation (fun t => flagSlices v t a)) b
  rw [Steane.runLayered_smul]
  have hb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
  have hR := run_headPhaseBasis_rotation (fun t => flagSlices v t a)
    (fun lo => by simpa using congrFun (flagSlices_minus v hv lo) a) (b 0) (b 1)
  rw [hb] at hR
  rw [Pi.smul_apply, smul_eq_mul, hR, ← mul_assoc]
  cases b 0 <;> simp

private theorem compiledDilation_minus {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    groupDilationAction (central k 2) *ᵥ (groupDilation (compiledPauliMatrix B j) *ᵥ ψ) =
      -(groupDilation (compiledPauliMatrix B j) *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec]
  have h := groupDilation_central_sign (compiledPauliMatrix B j) (central k 2) (compiledPauliMatrix_sign B j)
  exact (congrArg (fun m => m *ᵥ ψ) h).trans (Matrix.neg_mulVec _ _)

/-- Two S gates on the output of the compiled extraction apply the exact
conjugation flag reflection needed by the dephasing test in HN Lemma 4.31. -/
theorem run_flaggedPauliDilation_reflection {n k : ℕ} (B : RoundStep n) (j : Fin k) (ψ : QState n) :
    let v := groupDilation (compiledPauliMatrix B j) *ᵥ ψ
    runLayered (centralFlagZ n k)
      (runLayered (flaggedPauliDilation B j)
        (state (headTagTail k + 2) (blankLabels (headTagTail k + 2) (phaseAnchorInput ψ)))) =
      runLayered (centralFlagBasis n k)
        (headedRegularState ((-Complex.I) • (groupDilationAction (central k 1) *ᵥ v))) := by
  rw [run_flaggedPauliDilation]
  exact centralFlagBasis_intertwines _ (compiledDilation_minus B j ψ)

/-- The signed source dilation and the extracted native state use the
same amplitudes, under the central-minus embedding and the flag chart. -/
theorem run_flaggedPauliDilation_signed {n : ℕ} (B : RoundStep n) (j : Fin 9) (ψ : QState n) :
    runLayered (flaggedPauliDilation B j)
      (state (headTagTail 9 + 2) (blankLabels (headTagTail 9 + 2) (phaseAnchorInput ψ))) =
      runLayered (centralFlagBasis n 9)
        (headedRegularState (minusBasisEmbedding *ᵥ (sourceSignedDilation B j *ᵥ ψ))) := by
  rw [run_flaggedPauliDilation, Matrix.mulVec_mulVec]
  have h := minusSectorDilation_embed (compiledPauliMatrix B j) (compiledPauliMatrix_sign B j)
  exact congrArg (fun M => runLayered (centralFlagBasis n 9) (headedRegularState (M *ᵥ ψ))) h.symm

/-- The physical flag reflection represents the same central operator
in the signed source space used by the rigidity estimates. -/
theorem run_flaggedPauliDilation_signed_reflection {n : ℕ} (B : RoundStep n) (j : Fin 9) (ψ : QState n) :
    runLayered (centralFlagZ n 9) (runLayered (flaggedPauliDilation B j)
      (state (headTagTail 9 + 2) (blankLabels (headTagTail 9 + 2) (phaseAnchorInput ψ)))) =
      runLayered (centralFlagBasis n 9) (headedRegularState (minusBasisEmbedding *ᵥ
        (((-Complex.I) • minusSectorAction (A := Qubits n) (central 9 1)) *ᵥ
          (sourceSignedDilation B j *ᵥ ψ)))) := by
  rw [run_flaggedPauliDilation_reflection]
  have hJ : minusBasisEmbedding *ₘ sourceSignedDilation B j = groupDilation (compiledPauliMatrix B j) :=
    minusSectorDilation_embed _ (compiledPauliMatrix_sign B j)
  let R := groupDilationAction (A := Qubits n) (central 9 1)
  let T := minusSectorAction (A := Qubits n) (central 9 1)
  let J := minusBasisEmbedding (n := 9) (A := Qubits n)
  let V := sourceSignedDilation B j
  have hAct : R *ₘ J = J *ₘ T := minusSectorAction_intertwine _
  have h : R *ᵥ (groupDilation (compiledPauliMatrix B j) *ᵥ ψ) = J *ᵥ (T *ᵥ (V *ᵥ ψ)) := by
    calc
      _ = R *ᵥ (J *ᵥ (V *ᵥ ψ)) := congrArg (fun w => R *ᵥ w)
        ((congrArg (fun M => M *ᵥ ψ) hJ.symm).trans (Matrix.mulVec_mulVec (v := ψ) J V).symm)
      _ = (R *ₘ J) *ᵥ (V *ᵥ ψ) := Matrix.mulVec_mulVec _ _ _
      _ = (J *ₘ T) *ᵥ (V *ᵥ ψ) := congrArg (fun M => M *ᵥ (V *ᵥ ψ)) hAct
      _ = _ := (Matrix.mulVec_mulVec _ _ _).symm
  apply congrArg (fun u => runLayered (centralFlagBasis n 9) (headedRegularState u))
  change (-Complex.I) • (R *ᵥ (groupDilation (compiledPauliMatrix B j) *ᵥ ψ)) =
    J *ᵥ (((-Complex.I) • T) *ᵥ (V *ᵥ ψ))
  rw [h, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- A full candidate group word uses at most six native parity reflections
and two anchor phase gates. -/
theorem compiledPauliWord_numInstr_le {n k : ℕ} (B : RoundStep n) (j : Fin k) (g : ExtendedPauli k) :
    numInstr (compiledPauliWord B j g) ≤ 6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 2 := by
  let N := 8 * (n + numInstr B.circ) + 2 * B.outW.length
  have hAppend {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hNormal : numInstr (pauliNormalWord B g.word) ≤ 3 * N := by
    simp only [pauliNormalWord, hAppend]
    have hX := pauliBasisWord_numInstr_le B X (fun i => (g.word i).x)
    have hG := pauliBasisWord_numInstr_le B G (fun i => (g.word i).g)
    have hZ := pauliBasisWord_numInstr_le B Z (fun i => (g.word i).z)
    change _ ≤ N at hX hG hZ
    omega
  have hPhase : numInstr (pauliPhaseWord B j) ≤ 3 * N := by
    simp only [pauliPhaseWord, hAppend]
    have hX := pauliBasisWord_numInstr_le B X (coordinateMask j)
    have hZ := pauliBasisWord_numInstr_le B Z (coordinateMask j)
    have hY := pauliBasisWord_numInstr_le B Y (coordinateMask j)
    change _ ≤ N at hX hZ hY
    omega
  change numInstr (Steane.embedCircuit (coreWire n 1)
    (pauliNormalWord B g.word ++ (if g.phase.val.testBit 0 then pauliPhaseWord B j else [])) ++
    List.replicate (if g.phase.val.testBit 1 then 2 else 0) [.s (packetWire n 1 0)]) ≤ 6 * N + 2
  rw [hAppend, NativeRoutedLookup.embedCircuit_numInstr, hAppend]
  have hOptional : numInstr (if g.phase.val.testBit 0 then pauliPhaseWord B j else []) ≤ 3 * N := by
    cases g.phase.val.testBit 0
    · exact Nat.zero_le _
    · exact hPhase
  have hAnchor : numInstr (List.replicate (if g.phase.val.testBit 1 then 2 else 0)
      [.s (packetWire n 1 0)]) ≤ 2 := by
    cases g.phase.val.testBit 1
    · exact Nat.zero_le 2
    · exact Nat.le_refl 2
  omega

/-- For the source's fixed nine-coordinate test, the gate count is linear
in the prover width, response size, and number of output wires. -/
theorem flaggedPauliDilation_size {n : ℕ} (B : RoundStep n) (j : Fin 9) :
    numInstr (flaggedPauliDilation B j) ≤
      58 + 152 ^ 58 * (6 * (8 * (n + numInstr B.circ) + 2 * B.outW.length) + 3) + 3 := by
  exact flaggedPauliDilation_numInstr_le B j _ (compiledPauliWord_numInstr_le B j)

end QSampVerif.HNTest
