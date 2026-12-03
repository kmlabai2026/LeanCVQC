import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedLayout
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceCCZBank

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- One accepted Section 10 layout suffices for both original views:
its typed state replays the same clipped reports, and the actual
retained state and serialized bank agree on the second view. -/
theorem targetPairedAcceptedLayout {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : List (Str × Str)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := beforeCCZ.rounds x
    let cut := prior.rounds x
    let ambient := (Pprep lam C).n
    let viewL := V.view x leftTape left
    let viewR := V.view x rightTape right
    cut = front.rounds x+1+protocolThroughCCZRounds lam C → cut ≤ left.length → left.length = right.length →
    (prior.output (prior.view x leftTape (left.take cut))).isSome = true →
    bank viewL = bank viewR → retained viewL = retained viewR →
    (∀ j, first ≤ j → (left.getD j ([],[])).2.take (V.msgBound x) = (right.getD j ([],[])).2.take (V.msgBound x)) →
    ∃ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient) (s : NativeCCZKeyState v),
      B.perm = flatTrapPermutation R.π ∧ R.roster = B.roster ∧ R.jobs = protocolPreparationJobs lam C ∧ 0 < depth ∧
      R.stateAt split tracks first (V.msgBound x) left = some s ∧ R.stateAt split tracks first (V.msgBound x) right = some s ∧
      retained viewL = encOpt (some s.verifierState.code) ∧ retained viewR = encOpt (some s.verifierState.code) ∧
      bank viewL = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
      bank viewR = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧ offset x = unary (offset x).length := by
  intro x μ v depth first cut ambient viewL viewR hCut hClock hLen hAccept hBank hState hRaw
  obtain ⟨hPrep,R,s,hJobs,hReplay⟩ := targetAcceptedPrior_fixed hRun hMsg lam C leftTape left hCut hClock hAccept
  have hAt := hReplay left.length hClock le_rfl
  dsimp only at hAt
  rw [List.take_length] at hAt
  obtain ⟨hLeft,hRetained,hRecorded⟩ := hAt
  have hRight : R.stateAt split tracks first (V.msgBound x) right = some s :=
    (R.stateAt_congr_report_suffix split tracks first (V.msgBound x) left right hLen hRaw).symm.trans hLeft
  have hFrontLe : front.rounds x ≤ left.length := by omega
  obtain ⟨B,hPerm,hRoster,hOffset⟩ := targetAcceptedLayout_fromFront hFront hAuth hLayout hFrontMsg lam C leftTape left R
    hFrontLe hPrep hRecorded
  have hDepth : 0 < depth := by
    have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
    apply Nat.clog_pos (by decide)
    have : 0 < μ^3 := pow_pos hμ _
    omega
  exact ⟨B,R,s,hPerm,hRoster.symm,hJobs,hDepth,hLeft,hRight,hRetained,hState.symm.trans hRetained,
    hRecorded,hBank.symm.trans hRecorded,hOffset⟩

end QSampVerif.HNTest.NativeMeasurement
