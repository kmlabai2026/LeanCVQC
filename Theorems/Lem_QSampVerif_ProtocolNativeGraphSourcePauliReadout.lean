import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceOriginalEntry
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceConjugatedEntry
import Theorems.Lem_QSampVerif_ProtocolNativePristinePauliSectors

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 14800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

noncomputable section

attribute [local irreducible] protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × Workspace n r

/-- The original source coefficient after moving the sampled minority
Pauli onto the ciphertext. The same Pauli tape acts on both signed
arms and the physical prover follows the recorded majority. -/
def protocolNativeGraphSourcePhysicalPauliReadout {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {κ L r t : ℕ} [NeZero r] {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (stop bits : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (X : NativeSourceOrientationHistory S κ L P.n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
    (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
    (hSmall : tagMinority marks (X.orientation marks) ≤ t) (ψ₀ : QState P.n)
    (conjugate : Bool) (q : Fin t → Fin 4) : ℂ :=
  let x := commonInput lam C
  let m := mbqcPlanVertices plans
  let R := GraphRef P.n r m
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let E := nativeSourceMajorityOperatorBasis P.n r
  let F := mbqcOriginalRosterInputEquiv plans R
  let addr := nativeSourceGraphPrefixAddresses hSize
  let s := match conjugate with
    | false => X.orientation marks
    | true => X.graphBankOrientation marks true
  let U := nativeSourceMinoritySites r marks s
  let hU : U.card ≤ t := by
    change (nativeSourceMinoritySites r marks s).card ≤ t
    cases conjugate
    · exact (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
    · exact (nativeSourceMinoritySites_card r marks (X.graphBankOrientation marks true)).trans_le
        ((X.graphBankOrientation_minority marks true).trans_le hSmall)
  let qOf := (minorityOrientationTape U hU q).1
  let Q : RSPTagVertex r → Fin 4 := fun v => if h : v ∈ U then qOf ⟨v,h⟩ else 0
  let cipher op z := (nativeSourceOrientationPathOperator X.calls D I op X.copied trailing z).submatrix id E
  let arm op z :=
    let A := ((Real.sqrt ((2 : ℝ)^U.card / (2 : ℝ)^t) : ℂ)) •
      (cipher op z * (orientationPauliProduct Q ⊗ₖ (1 : Matrix (Workspace P.n r) (Workspace P.n r) ℂ)))
    let chart := mbqcOriginalSourcePrefixBasis plans hSize (Workspace P.n r)
    match conjugate with
    | false => A.submatrix id chart
    | true => (A.map star).submatrix id chart
  let labels := X.graphLabels marks a
  let ψ (w : Qubits m) := ∏ i : Fin m,
    (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
  let η := nativeSourceGraphSpectatorKet hSize marks s labels ψ₀
  let log := X.log.withCheckedTags r marks a
  let seed := originalRSPGraphSeed plans log tape bits
  let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
  match conjugate with
  | true =>
    protocolNativeGraphSourceBellReadout front prior V P.conjugated lam C tape stop r history log decode o plans next seed
      F ψ ψ (Matrix.replicateCol Unit (star η)) (1 : Matrix R R ℂ) (arm X.defect) (arm right)
  | false =>
    protocolNativeGraphSourceBellReadout front prior V P lam C tape stop r history log decode o plans next seed
      F ψ ψ (Matrix.replicateCol Unit η) (1 : Matrix R R ℂ) (arm X.defect) (arm right)

/-- One realized original source branch contributes the scored signed
sum of its physical Pauli readouts, with either majority convention. -/
theorem protocolNativeTargetCutOutput_sourcePauliReadout {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (decode : Str → Option O) (o : O) (t : ℕ) (plans : List MBQCCopyPlan)
    (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length tape) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    ∀ (side : NeZero r),
    let _ : NeZero r := side
    ∀ {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
      (X : NativeSourceOrientationHistory S p.security p.depth P.n r I) (marks : Finset (RSPTagVertex r))
      (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
      (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
      (hSize : mbqcPlanVertices plans ≤ r*r) (hSmall : tagMinority marks (X.orientation marks) ≤ t)
      (ψ₀ : QState P.n), X.input = amplitudeDensity ψ₀ → bornWeight ψ₀ = 1 →
    let log := X.log.withCheckedTags r marks a
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    let b := nativeSourceMajority r marks (X.orientation marks)
    let U := nativeSourceMinoritySites r marks (X.orientation marks)
    let Y := ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ∑ q : Fin t → Fin 4, nativeSourceMinorityPauliSign U q *
      protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape stop bits history decode o plans hSize
        X marks a right trailing hSmall ψ₀ b q
    protocolNativeTargetCutOutput front prior V P lam C tape stop history decode (X.signedCoreDensity marks a right trailing) o =
      if rspAttemptChecks p.calibration p.defect p.modes.length log then (if b then star Y else Y) else 0 := by
  subst plans
  intro x p r N stop bits side _ I _ X marks a right trailing hSize hSmall ψ₀ hInput hNorm log
    hReal hTime hClock hPrior majority U Y
  let plans := protocolRosterPlansFromTape lam C (offset x).length tape
  cases hScore : rspAttemptChecks p.calibration p.defect p.modes.length log
  · simp only [if_false,Bool.false_eq_true]
    exact protocolNativeTargetCutOutput_zero_of_sourceScore hFront hSuffix hCap hAcceptFront P lam C tape later history
      log decode (X.signedCoreDensity marks a right trailing) o hReal hScore hTime hClock hPrior
  · simp only [if_true]
    have hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks (X.orientation marks)).trans_le hSmall
    have hSites : nativeSourceMinoritySites r marks (X.graphBankOrientation marks true) = U :=
      NativeSourceOrientationHistory.graphBankOrientation_minoritySites X marks true
    have hU' : (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)).card ≤ t := by
      rw [hSites]
      exact hU
    let sign (A : Finset (RSPTagVertex r)) (h : A.card ≤ t) (q : Fin t → Fin 4) :=
      ∏ i : A, orientationPauliSign ((minorityOrientationTape A h q).1 i)
    have hSign (q : Fin t → Fin 4) : nativeSourceMinorityPauliSign U q = sign U hU q := dif_pos hU
    have hSign' (q : Fin t → Fin 4) : nativeSourceMinorityPauliSign U q =
        sign (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)) hU' q := by
      calc
        _ = nativeSourceMinorityPauliSign (nativeSourceMinoritySites r marks (X.graphBankOrientation marks true)) q :=
          congrArg (fun A => nativeSourceMinorityPauliSign A q) hSites.symm
        _ = _ := dif_pos hU'
    let read (b : Bool) (q : Fin t → Fin 4) := protocolNativeGraphSourcePhysicalPauliReadout front prior V P lam C tape
      stop bits history decode o plans hSize X marks a right trailing hSmall ψ₀ b q
    let value (b : Bool) := ((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ∑ q, nativeSourceMinorityPauliSign U q * read b q
    have hValue : value majority = Y := rfl
    cases hb : majority
    · change _ = Y
      have h := protocolNativeTargetCutOutput_originalSourceGraph hFront hCap hAcceptFront hNext P lam C tape later
        history decode o t side X marks a right trailing hSize hSmall hb ψ₀ hInput hNorm hReal hScore hTime hClock hPrior
      refine h.trans ((?_ : _ = value false).trans ((congrArg value hb).symm.trans hValue))
      apply congrArg (((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ·)
      refine Finset.sum_congr rfl fun q _ => ?_
      exact congrArg (fun c => c * read false q) (hSign q).symm
    · change _ = star Y
      have h := protocolNativeTargetCutOutput_conjugatedSourceGraph hFront hCap hAcceptFront hNext P lam C tape later
        history decode o t side X marks a right trailing hSize hSmall hb ψ₀ hInput hNorm hReal hScore hTime hClock hPrior
      refine h.trans (congrArg star ((?_ : _ = value true).trans ((congrArg value hb).symm.trans hValue)))
      apply congrArg (((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ·)
      refine Finset.sum_congr rfl fun q _ => ?_
      exact congrArg (fun c => c * read true q) (hSign' q).symm

end

end QSampVerif.HNTest.NativeMeasurement
