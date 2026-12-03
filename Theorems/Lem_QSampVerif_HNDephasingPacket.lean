import Theorems.Lem_QSampVerif_HNSignedDephasing

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Matrix

/-- A native continuation certifies the detector on every concrete encrypted
first response, aggregating the original measured report. -/
def RealizesSourceDetector {n m : ℕ} {C : Type*} [Fintype C]
    (first : RoundStep n) (prep : Layered n) (M : QState n →ₗ[ℂ] (C → ℂ))
    (T : FixedPacketTest m) : Prop :=
  ∀ ek ct : Str, T.packetValue ek ct =
    ∑ r : Qubits first.outW.length,
      bornWeight (M (project first.outW r (runLayered first.circ
        (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n))))))

theorem sourceDetectorValue_eq_packet {n m : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (T : FixedPacketTest m)
    (hT : RealizesSourceDetector first prep M T) (q : Question 9) :
    sourceDetectorValue S κ L first prep M q =
      T.encryptedPacketValue S κ L (Question.frameWidth 9) (q.fixedCode (Question.frameWidth 9)) := by
  let ℓ := Question.frameWidth 9
  let c : ℝ := ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹
  have hc : 0 ≤ c := by positivity
  simp only [sourceDetectorValue, dephasingEnsembleWeight, FixedPacketTest.encryptedPacketValue,
    Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => ?_
  let keys := S.gen κ L (List.ofFn g)
  let ct := S.enc κ keys.1 (q.fixedCode ℓ) (List.ofFn e)
  let φ := runLayered first.circ (loadX first.inW (padEnc (tup [keys.2, ct]))
    (runLayered prep (zeroState n)))
  change (∑ r : Qubits first.outW.length,
      bornWeight (M (Complex.ofReal (Real.sqrt c) • project first.outW r φ))) = c * T.packetValue keys.2 ct
  rw [hT keys.2 ct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, bornWeight_scaleSqrt c hc]

/-- For a certified detector, the CPA adversary is the literal two-round
packet program, with the same ciphertext and key caps as the source test. -/
theorem sourceDetectorHiding_of_indcpa {n m : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L K N : ℕ) (first : RoundStep n) (prep : Layered n)
    (M : QState n →ₗ[ℂ] (C → ℂ)) (T : FixedPacketTest m)
    (hT : RealizesSourceDetector first prep M T) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSize : ∀ q p : Question 9, q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((T.cpaProver K N (true :: q.fixedCode (Question.frameWidth 9) ++ p.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    SourceDetectorHiding S κ L first prep M η := by
  intro q p hq hp
  let ℓ := Question.frameWidth 9
  let s (b : Bool) := if b then p.fixedCode ℓ else q.fixedCode ℓ
  have hLen (b : Bool) : (s b).length = ℓ := by
    cases b
    · exact sourceQuestion_frame_length q hq
    · exact sourceQuestion_frame_length p hp
  have hPayload (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ ℓ)) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 (s b) (List.ofFn e)).length ≤ N :=
    hCap g e (s b) (hLen b)
  rw [sourceDetectorValue_eq_packet S κ L first prep M T hT,
    sourceDetectorValue_eq_packet S κ L first prep M T hT]
  exact T.encryptedPacketValue_hiding S κ L ℓ K N s hLen hPayload σ η
    (hSize q p hq hp) hSecure


private def packetPaddedRound {n m : ℕ} (s : RoundStep n) (e : Fin n ↪ Fin m) : RoundStep m where
  inW := s.inW.map e
  circ := Steane.embedCircuit e s.circ
  outW := s.outW.map e

private def packetPaddedReport {n m : ℕ} (out : List (Fin n)) (e : Fin n ↪ Fin m) :
    Qubits out.length ≃ Qubits (out.map e).length :=
  Equiv.arrowCongr (finCongr (List.length_map (as := out) e).symm) (Equiv.refl Bool)

private theorem packetPadded_project {n m : ℕ} (e : Fin n ↪ Fin m) (out : List (Fin n))
    (r : Qubits out.length) (ψ : QState n) :
    project (out.map e) (packetPaddedReport out e r) (Steane.onRegister e ψ) =
      Steane.onRegister e (project out r ψ) := by
  funext x
  have hBits : (∀ j : Fin (out.map e).length, x ((out.map e).get j) = packetPaddedReport out e r j) ↔
      ∀ j : Fin out.length, (x ∘ e) (out.get j) = r j := by
    let f := finCongr (List.length_map (as := out) e)
    have hg j : (out.map e).get j = e (out.get (f j)) := by
      simp [f, List.get_eq_getElem, finCongr, Fin.cast]
    have hr j : packetPaddedReport out e r j = r (f j) := rfl
    simp only [hg, hr]
    constructor
    · intro h j
      simpa only [Function.comp_apply, f.apply_symm_apply] using h (f.symm j)
    · intro h j
      exact h (f j)
  unfold project Steane.onRegister
  by_cases hx : Steane.outsideZero e x <;> simp only [hBits, hx, if_true, if_false, ite_self]

private def detectorPaddedOut {n m : ℕ} (first : RoundStep n) (e : Fin n ↪ Fin m) := (packetPaddedRound first e).outW

/-- The packet distinguisher for a native continuation on the original prover
register and a fresh workspace. The first report is copied to a separate
register before the detector, whose readout ignores the report. -/
def nativeEventPacketTest {n m : ℕ} (first : RoundStep n) (prep : Layered n) (e : Fin n ↪ Fin m)
    (c : Layered m) (answer : Fin m) : FixedPacketTest (m + (detectorPaddedOut first e).length) where
  prepare := Steane.embedCircuit (coreWire m (detectorPaddedOut first e).length) (Steane.embedCircuit e prep)
  first := packetPaddedRound (packetPaddedRound first e) (coreWire m (detectorPaddedOut first e).length)
  effect := NativeForgottenReport.runWithForgottenReport (detectorPaddedOut first e) c
  answer := coreWire m (detectorPaddedOut first e).length answer

theorem nativeEventPacketTest_realizes {n m : ℕ} {C : Type*} [Fintype C]
    (first : RoundStep n) (prep : Layered n) (e : Fin n ↪ Fin m) (c : Layered m) (answer : Fin m)
    (M : QState n →ₗ[ℂ] (C → ℂ))
    (hM : ∀ ψ : QState n, bornWeight (M ψ) =
      ∑ x : Qubits m, if x answer then ‖runLayered c (Steane.onRegister e ψ) x‖ ^ 2 else 0) :
    RealizesSourceDetector first prep M (nativeEventPacketTest first prep e c answer) := by
  intro ek ct
  let out := detectorPaddedOut first e
  let φ := runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) (runLayered prep (zeroState n)))
  let s : Qubits out.length := fun _ => false
  have hPrep : runLayered (nativeEventPacketTest first prep e c answer).prepare (zeroState _) =
      withPacket (Steane.onRegister e (runLayered prep (zeroState n))) s := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit e prep)) (zeroState _) = _
    rw [← withPacket_zero m out.length, withPacket_embed, ← Steane.onRegister_zero e, Steane.run_onRegister]
  have hResponse : runLayered (nativeEventPacketTest first prep e c answer).first.circ
      (loadX (nativeEventPacketTest first prep e c answer).first.inW (padEnc (tup [ek, ct]))
        (withPacket (Steane.onRegister e (runLayered prep (zeroState n))) s)) =
      withPacket (Steane.onRegister e φ) s := by
    change runLayered (Steane.embedCircuit (coreWire m out.length) (Steane.embedCircuit e first.circ))
      (loadX ((first.inW.map e).map (coreWire m out.length)) _
        (withPacket (Steane.onRegister e (runLayered prep (zeroState n))) s)) = _
    rw [withPacket_load_core, withPacket_embed, Steane.onRegister_loadX, Steane.run_onRegister]
  have hFresh : NativeForgottenReport.freshReport out (Steane.onRegister e φ) = withPacket (Steane.onRegister e φ) s := by
    funext x
    simp only [NativeForgottenReport.freshReport, withPacket, NativeForgottenReport.dataWire,
      NativeForgottenReport.reportWire, coreWire, packetWire, Function.comp_def, funext_iff, s]
    rfl
  unfold FixedPacketTest.packetValue
  rw [hPrep, hResponse, ← hFresh]
  change (∑ x : Qubits (m + out.length), if (x ∘ NativeForgottenReport.dataWire m out.length) answer
      then ‖runLayered (NativeForgottenReport.runWithForgottenReport out c)
        (NativeForgottenReport.freshReport out (Steane.onRegister e φ)) x‖ ^ 2 else 0) = _
  rw [NativeForgottenReport.runWithForgottenReport_event out c (Steane.onRegister e φ) (fun x => x answer)]
  let f := packetPaddedReport first.outW e
  let mass (r : Qubits out.length) : ℝ :=
    ∑ y, if y answer then ‖runLayered c (project out r (Steane.onRegister e φ)) y‖ ^ 2 else 0
  change (∑ r, mass r) = _
  refine (Equiv.sum_comp f mass).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold mass
  change (∑ y, if y answer then ‖runLayered c
    (project (first.outW.map e) (packetPaddedReport first.outW e r) (Steane.onRegister e φ)) y‖ ^ 2 else 0) =
    bornWeight (M (project first.outW r φ))
  rw [packetPadded_project, hM]

/-- The continuations before and after insertion of the measured X, Z
or Y reflection. -/
noncomputable def dephasingPacketDetector {n : ℕ} {C : Type*} (B : RoundStep n) (anchor j : Fin 9)
    (M : (ExtendedPauli.MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ))
    (i : Fin 3) (insert : Bool) : QState n →ₗ[ℂ] (C → ℂ) :=
  let D := dephasingInputDetectors B anchor j M i
  if insert then D.comp (pauliBasisMatrix B (sourceDephasingAxis i) (coordinateMask j)).mulVecLin else D

/-- The dephasing bound follows from the native IND-CPA guarantee at
the sizes of the six explicit acceptance experiments. Each detector's
realization certifies its complete acceptance probability before encryption. -/
theorem sourceSignedDephasing_of_indcpa {n m : ℕ} {C : Type*} [Fintype C]
    (S : QFHEScheme) (κ L bits K N : ℕ) (first B : RoundStep n) (prep : Layered n)
    (decode : RSPFirstDecoder) (ε η σ ηDet : ℝ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hChsh : CliffordChshHiding S κ L first B (runLayered prep (zeroState n)) η)
    (hScore : (22 + Real.sqrt 2) / 24 - ε ≤
      sampledCliffordScore S κ L (bits + 120) first B (runLayered prep (zeroState n)) decode)
    (hHide : SourceDifferenceHiding S κ L first prep (mixedRigidityGateBudget B) η)
    (hComb : SourceCombinationHiding S κ L first prep 3 (conjugationGateBudget B) η)
    (wire : Fin n) (hOut : 9 ≤ B.outW.length) (q : Question 9) (hFit : q.jointSize ≤ 3)
    (anchor j : Fin 9) (M : (ExtendedPauli.MinusBasis 9 (Qubits n) → ℂ) →ₗ[ℂ] (C → ℂ))
    (hM : ∀ u, bornWeight (M u) ≤ bornWeight u)
    (e : Fin n ↪ Fin m) (c : Fin 3 → Bool → Layered m) (answer : Fin 3 → Bool → Fin m)
    (hRun : ∀ i b (ψ : QState n), bornWeight (dephasingPacketDetector B anchor j M i b ψ) =
      ∑ x : Qubits m, if x (answer i b) then
        ‖runLayered (c i b) (Steane.onRegister e ψ) x‖ ^ 2 else 0)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9)))
      (s : Str), s.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 s (List.ofFn e)).length ≤ N)
    (hSize : ∀ i b (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      (((nativeEventPacketTest first prep e (c i b) (answer i b)).cpaProver K N
        (true :: q.fixedCode (Question.frameWidth 9) ++ p.fixedCode (Question.frameWidth 9))).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ ηDet) :
    let D := dephasingInputDetectors B anchor j M
    |sourceDetectorValue S κ L first prep (D 0) q - sourceDetectorValue S κ L first prep (D 2) q| ≤
      3 * (4 * Real.sqrt (sourceLocalLoss bits ε η) + 2 * ηDet +
        2 * Real.sqrt (10 * parityWordLoss bits ε η 1)) := by
  have hPrivacy (i : Fin 3) (b : Bool) :
      SourceDetectorHiding S κ L first prep (dephasingPacketDetector B anchor j M i b) ηDet :=
    sourceDetectorHiding_of_indcpa S κ L K N first prep _ _
      (nativeEventPacketTest_realizes first prep e (c i b) (answer i b) _ (hRun i b))
      σ ηDet hCap (hSize i b) hSecure
  exact sourceSignedDephasing_of_score S κ L bits first B prep decode ε η ηDet hε hη hChsh hScore hHide hComb
    wire hOut q hFit anchor j M hM (fun i => ⟨hPrivacy i false, hPrivacy i true⟩)

end QSampVerif.HNTest
