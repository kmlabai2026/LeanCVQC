import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceSignedReplay
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReference
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedAfterBell
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceConjugatedEntry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorKet

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 13900

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical

noncomputable section

attribute [local irreducible] protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × Workspace n r

/-- The conjugated-majority original source branch conjugates the
whole prover and its carried reference. The original Bell and graph
replay still uses the same verifier, tapes, and physical histories. -/
theorem protocolNativeTargetCutOutput_conjugatedSourceGraph {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hAcceptFront : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (sourceHistory : Transcript)
    (decode : Str → Option O) (o : O) (t : ℕ) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let r := p.side
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    ∀ (side : NeZero r),
    let _ : NeZero r := side
    ∀ {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]
      (X : NativeSourceOrientationHistory S p.security p.depth P.n r I) (marks : Finset (RSPTagVertex r))
      (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
      (trailing : Matrix (Qubits (nativeSourceWidth P.n (r*r))) (Qubits (nativeSourceWidth P.n (r*r))) ℂ)
      (hSize : m ≤ r*r) (hSmall : tagMinority marks (X.orientation marks) ≤ t),
    nativeSourceMajority r marks (X.orientation marks) = true →
    ∀ (ψ₀ : QState P.n), X.input = amplitudeDensity ψ₀ → bornWeight ψ₀ = 1 →
    let log := X.log.withCheckedTags r marks a
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,sourceHistory) →
    rspAttemptChecks p.calibration p.defect p.modes.length log = true →
    front.rounds x ≤ prior.rounds x → V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) →
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let E := nativeSourceMajorityOperatorBasis P.n r
    let F := mbqcOriginalSourcePrefixBasis plans hSize (Workspace P.n r)
    let C₁ := mbqcOriginalRosterInputEquiv plans (GraphRef P.n r m)
    let addr := nativeSourceGraphPrefixAddresses hSize
    let s := X.graphBankOrientation marks true
    let labels := X.graphLabels marks a
    let U := nativeSourceMinoritySites r marks s
    let hU : U.card ≤ t := (nativeSourceMinoritySites_card r marks s).trans_le
      ((X.graphBankOrientation_minority marks true).trans_le hSmall)
    let qOf (q : Fin t → Fin 4) := (minorityOrientationTape U hU q).1
    let Q (q : Fin t → Fin 4) := fun v => if h : v ∈ U then qOf q ⟨v,h⟩ else 0
    let cipher (ops : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1)))
        (Qubits (nativeSourceWidth P.n i.val)) ℂ) :=
      fun z => (nativeSourceOrientationPathOperator X.calls D I ops X.copied trailing z).submatrix id E
    let c := (Real.sqrt ((2 : ℝ)^U.card / (2 : ℝ)^t) : ℂ)
    let arm (op : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth P.n (i.val+1)))
        (Qubits (nativeSourceWidth P.n i.val)) ℂ) (q : Fin t → Fin 4) :=
      fun z => (c • (cipher op z * (orientationPauliProduct (Q q) ⊗ₖ (1 : Matrix (Workspace P.n r) (Workspace P.n r) ℂ)))).map star |>.submatrix id F
    let ψ (w : Qubits m) := ∏ i : Fin m,
      (computationSiteLabel (labels (addr (.inl i)) 0).1 (labels (addr (.inl i)) 0).2).unpadded (w i)
    let η := star (nativeSourceGraphSpectatorKet hSize marks s labels ψ₀)
    let next := retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape tape bits m)) (mbqcMaskTape tape bits m) front x
    let seed := originalRSPGraphSeed plans log tape bits
    protocolNativeTargetCutOutput front prior V P lam C tape stop sourceHistory decode
      (X.signedCoreDensity marks a right trailing) o =
      star (((2 : ℂ)^t * ((4 : ℂ)^t)⁻¹) * ∑ q : Fin t → Fin 4,
        (∏ i : U, orientationPauliSign (qOf q i)) * protocolNativeGraphSourceBellReadout
          front prior V P.conjugated lam C tape stop r sourceHistory log decode o plans next seed C₁ ψ ψ
          (Matrix.replicateCol Unit η) (1 : Matrix (GraphRef P.n r m) (GraphRef P.n r m) ℂ) (arm X.defect q) (arm right q)) := by
  intro x plans p r N stop bits m side _ I _ X marks a right trailing hSize hSmall hMajority ψ₀ hInput hNorm
    log hReal hScore hTime hClock hPrior D E F C₁ addr s labels U hU qOf Q cipher c arm ψ η next seed
  let start := stop+1
  let step := P.conjugated.steps[stop]?
  let cap := V.msgBound x
  let msg := (rspVerifierTagMessage r log).take cap
  let R := GraphRef P.n r m
  let aux : Matrix R R ℂ := 1
  let spectator := Matrix.replicateCol Unit η
  let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
  let scale := (2 : ℂ)^t * ((4 : ℂ)^t)⁻¹
  let sign (q : Fin t → Fin 4) := ∏ i : U, orientationPauliSign (qOf q i)
  let pad := mbqcOriginalRosterPadBank book aux
  let clear := (Matrix.vecMulVec ψ (star ψ) ⊗ₖ (spectator * spectatorᴴ)).submatrix C₁ C₁
  have hSpec := (nativeSourceGraphSpectatorKet_density_norm hSize marks s labels ψ₀ hNorm).1
  have hConjSpec := congrArg (fun M : Matrix R R ℂ => M.map star) hSpec
  have hDensityStar : (amplitudeDensity (nativeSourceGraphSpectatorKet hSize marks s labels ψ₀)).map star = amplitudeDensity η := by
    ext u v
    simp only [amplitudeDensity,Matrix.map_apply,Matrix.vecMulVec_apply,star_mul,star_star,η,Pi.star_apply]
    exact mul_comm _ _
  have hColumns : spectator * spectatorᴴ = amplitudeDensity η := by
    simp only [spectator,amplitudeDensity,Matrix.vecMulVec_eq Unit,Matrix.conjTranspose_replicateCol]
  have hClear : clear = (Matrix.vecMulVec ψ (star ψ) ⊗ₖ amplitudeDensity η).submatrix C₁ C₁ := by
    unfold clear
    rw [hColumns]
  have hBook := originalRSPGraphSeed_book plans log tape bits front x sourceHistory
  have hDensity : (X.signedCoreDensity marks a right trailing).map star =
      scale • ∑ q, sign q • nativeSourceCrossLinear (arm X.defect q) (arm right q) (pad * clear * padᴴ) := by
    have h := X.signedCoreDensity_conjugatedGraphPrefix marks a hMajority right trailing t hSmall plans hSize
      (mbqcKeyTape tape bits m) (mbqcMaskTape tape bits m) front x sourceHistory
    dsimp only at h hBook hConjSpec
    rw [nativeMatrix_mapStar_kronecker,hDensityStar] at hConjSpec
    rw [hInput,hConjSpec,hBook] at h
    rw [hClear]
    exact h
  have hFrontStop : stop ≤ front.rounds x := by
    have h := (hFront lam C tape).2.2.2.2.2.2.1
    change front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at h
    omega
  have hReadConj := protocolNativeTargetCutOutput_conjugated front prior V P lam C tape stop sourceHistory decode
    (X.signedCoreDensity marks a right trailing) o hReal.1 hFrontStop hTime hClock (hAcceptFront lam C tape) hPrior
  have hReplay := protocolNativeTargetCutOutput_signedGraphSource (O := O) (R := R) (B := Qubits m)
    (J := Fin t → Fin 4) (T := Unit) (prior := prior) hFront hCap hAcceptFront hNext P.conjugated lam C tape later
    sourceHistory log decode o side hReal hScore hTime hClock hPrior C₁ ψ ψ spectator aux (arm X.defect) (arm right) scale sign
  let read (answer : Outcome step) (q : Fin t → Fin 4) := protocolNativeGraphSourceCrossReadout
    front prior V P.conjugated lam C tape start (sourceHistory++[(msg,reply step answer)]) decode o plans next seed C₁ ψ ψ spectator aux
    (fun z => responseKraus step msg answer * arm X.defect q z)
    (fun z => responseKraus step msg answer * arm right q z)
  rw [hDensity] at hReadConj
  rw [hReplay] at hReadConj
  rw [nativeSourceBell_sum_pauli (fun answer => rspTagReplyAccepted r log ((reply step answer).take cap)) scale sign read] at hReadConj
  exact (star_star _).symm.trans (congrArg star hReadConj).symm

end

end QSampVerif.HNTest.NativeMeasurement
