import Theorems.Lem_QSampVerif_ProtocolTargetAcceptedPrior

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- A completed Section 10 record fixes the same typed run, retained
mask store and authenticated bank on every future target transcript. -/
theorem targetAcceptedPrior_extension {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : List (Str × Str)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := beforeCCZ.rounds x
    let cut := prior.rounds x
    cut = front.rounds x+1+protocolThroughCCZRounds lam C →
    past.length = cut → (prior.output (prior.view x tape past)).isSome = true →
    (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true ∧
    ∃ (R : NativeCCZRun v depth (Pprep lam C).n) (s : NativeCCZKeyState v),
      R.jobs = protocolPreparationJobs lam C ∧
      R.orders = protocolDistillationOrderTable lam C (front.coinLen x-(protocolPreparationCoinWidths lam C).sum) tape ∧
      ∀ tr : List (Str × Str), past <+: tr →
        let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take cut))).isSome = true ∧
        R.stateAt split tracks first (V.msgBound x) tr = some s ∧
        retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
  intro x μ v depth first cut hCut hLen hPass
  have hFrontLe : front.rounds x ≤ cut := by rw [hCut]; omega
  let frontPast := past.take (front.rounds x)
  have hFrontPast : frontPast.length = front.rounds x := by
    change (past.take (front.rounds x)).length = _
    rw [List.length_take,hLen,Nat.min_eq_left hFrontLe]
  have hFrontPass : (front.output (front.view x tape frontPast)).isSome = true := by
    cases hFront : front.output (front.view x tape frontPast) with
    | some a => rfl
    | none =>
      have hBad := hRun.1 lam C tape past hFront
      rw [hBad] at hPass
      contradiction
  obtain ⟨R,hJobs,hHorizon,hOrder,hRunAt⟩ := hRun.2.1 lam C tape frontPast hFrontPast hFrontPass
  have hReached : first+R.horizon = cut := by
    change beforeCCZ.rounds x+R.horizon = _
    have hBefore := hRun.2.2.2.1 lam C
    rw [hBefore,hHorizon,hCut,protocolThroughCCZRounds,Nat.add_assoc]
  have hAt := hRunAt past rfl
  have hRState : (R.stateAt split tracks first (prior.msgBound x) past).isSome = true := by
    rw [hAt.2.2.1] at hPass
    split at hPass
    · simpa only [Option.isSome_map] using hPass
    · contradiction
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hRState
  refine ⟨hFrontPass,R,s,hJobs,hOrder,?_⟩
  intro tr hPrefix view
  have hTrim : tr.take cut = past := by
    rw [← hLen]
    exact (List.prefix_iff_eq_take.mp hPrefix).symm
  have hFrontTrim : tr.take (front.rounds x) = frontPast := by
    change tr.take (front.rounds x) = past.take (front.rounds x)
    rw [← hTrim,List.take_take,Nat.min_eq_left hFrontLe]
  have hFull : R.stateAt split tracks first (prior.msgBound x) tr = some s := by
    rw [← R.stateAt_take_completed split tracks first (prior.msgBound x) cut tr hReached.le
      (hLen ▸ hPrefix.length_le),hTrim]
    exact hs
  have hView : view = prior.view x tape tr := by
    change ClassicalVerifier.view V x tape tr = ClassicalVerifier.view prior x tape tr
    unfold ClassicalVerifier.view
    rw [hMsg]
  obtain ⟨hBank,hRetained,_⟩ := hRunAt tr hFrontTrim
  refine ⟨by rw [hTrim]; exact hPass,by rwa [hMsg],?_,hView.symm ▸ hBank⟩
  rw [hView,hRetained,hFull]
  rfl

end QSampVerif.HNTest.NativeMeasurement
