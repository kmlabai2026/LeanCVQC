import Theorems.Lem_QSampVerif_ProtocolCCZNativePair
import Theorems.Lem_QSampVerif_ProtocolTargetPrefixStable

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- Passing the literal Section 10 verdict fixes the typed root state and
accepted preparation bank on every subsequent prefix of the same transcript. -/
theorem targetAcceptedPrior_fixed {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (tr : List (Str × Str)) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let first := beforeCCZ.rounds x
    let cut := prior.rounds x
    cut = front.rounds x+1+protocolThroughCCZRounds lam C →
    cut ≤ tr.length → (prior.output (prior.view x tape (tr.take cut))).isSome = true →
    (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true ∧
    ∃ (R : NativeCCZRun v depth (Pprep lam C).n) (s : NativeCCZKeyState v),
      R.jobs = protocolPreparationJobs lam C ∧
      ∀ k, cut ≤ k → k ≤ tr.length →
        let history := tr.take k
        let view := V.view x tape history
        R.stateAt split tracks first (V.msgBound x) history = some s ∧
        retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] := by
  intro x μ v depth first cut hCut hTr hPass
  have hFrontLe : front.rounds x ≤ cut := by rw [hCut]; omega
  have hClip (k : ℕ) (hk : cut ≤ k) : (tr.take k).take (front.rounds x) = tr.take (front.rounds x) := by
    rw [List.take_take,Nat.min_eq_left (hFrontLe.trans hk)]
  have hPassFront : (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true := by
    cases hFront : front.output (front.view x tape (tr.take (front.rounds x))) with
    | some a => rfl
    | none =>
      have hBad := hRun.1 lam C tape (tr.take cut)
      change front.output (front.view x tape ((tr.take cut).take (front.rounds x))) = none →
        prior.output (prior.view x tape (tr.take cut)) = none at hBad
      rw [hClip cut le_rfl,hFront] at hBad
      have h := hBad rfl
      rw [h] at hPass
      contradiction
  let past := tr.take (front.rounds x)
  have hPast : past.length = front.rounds x := by
    dsimp only [past]
    rw [List.length_take,Nat.min_eq_left (hFrontLe.trans hTr)]
  obtain ⟨R,hJobs,hHorizon,_,hAt⟩ := hRun.2.1 lam C tape past hPast hPassFront
  have hReached : first+R.horizon = cut := by
    change beforeCCZ.rounds x+R.horizon = _
    have hBefore : beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C := hRun.2.2.2.1 lam C
    simp only [hBefore,hHorizon,hCut,protocolThroughCCZRounds,Nat.add_assoc]
  have hAtCut := hAt (tr.take cut) (hClip cut le_rfl)
  let c := R.stateAt split tracks first (prior.msgBound x) (tr.take cut)
  have hState : c.isSome = true := by
    change (prior.output (prior.view x tape (tr.take cut))).isSome = true at hPass
    rw [hAtCut.2.2.1] at hPass
    split at hPass
    · simpa only [Option.isSome_map] using hPass
    · contradiction
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hState
  have hFull : R.stateAt split tracks first (prior.msgBound x) tr = some s :=
    (R.stateAt_take_completed split tracks first (prior.msgBound x) cut tr hReached.le hTr).symm.trans hs
  refine ⟨hPassFront,R,s,hJobs,?_⟩
  intro k hk hfit history view
  have hSk : R.stateAt split tracks first (prior.msgBound x) history = some s :=
    (R.stateAt_take_completed split tracks first (prior.msgBound x) k tr (hReached.le.trans hk) hfit).trans hFull
  have hPrior := hAt history (hClip k hk)
  have hView : view = prior.view x tape history := by
    change ClassicalVerifier.view V x tape history = ClassicalVerifier.view prior x tape history
    unfold ClassicalVerifier.view
    rw [hMsg]
  refine ⟨?_,?_,?_⟩
  · rwa [hMsg]
  · rw [hView,hPrior.2.1,hSk]
    rfl
  · rw [hView]
    exact hPrior.1

end QSampVerif.HNTest.NativeMeasurement
