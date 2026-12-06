import Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryRealization
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourEffect
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourSeed

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam past : ℕ} {C : TargetCircuit}

private abbrev Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (V lam C) (D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks

/-- Original Section 10 admission and the protected target view along
all extensions of the actual admitted boundary. -/
structure ProtocolOriginalForestTargetView
    (prior : ClassicalVerifier) (bank retained : Str → Str)
    (A : Boundary Vfy beforeCCZ Pprep split tracks lam C past) : Prop where
  perm : A.layout.perm = flatTrapPermutation A.run.π
  complete : beforeCCZ.rounds (commonInput lam C)+A.run.horizon ≤ prior.rounds (commonInput lam C)
  read : ∀ tr : Transcript, A.prior <+: tr →
    let x := commonInput lam C
    let view := Vfy.view x A.tape tr
    let state := A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) tr
    bank view = tup [wireList (List.ofFn (flatTrapPermutation A.run.π)),tup A.run.roster] ∧
    retained view = encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
    prior.output (prior.view x A.tape tr) = state.map (fun _ => [])

/-- The same original verifier tape and an extended admitted prefix
retain the original callbacks across the next CCZ boundary. -/
theorem ProtocolOriginalForestTargetView.extend
    {later : ℕ} {A : Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    {B : Boundary Vfy beforeCCZ Pprep split tracks lam C later}
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hRun : B.run = A.run) (hLayout : B.layout = A.layout)
    (hTape : B.tape = A.tape) (hPrefix : A.prior <+: B.prior) :
    ProtocolOriginalForestTargetView prior bank retained B := by
  refine ⟨?_,?_,?_⟩
  · rw [hRun,hLayout]
    exact h.perm
  · rw [hRun]
    exact h.complete
  · intro tr hTr view state
    have hr := h.read tr (hPrefix.trans hTr)
    change bank (Vfy.view (commonInput lam C) B.tape tr) =
      tup [wireList (List.ofFn (flatTrapPermutation B.run.π)),tup B.run.roster] ∧
      retained (Vfy.view (commonInput lam C) B.tape tr) =
        encOpt ((B.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) tr).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
      prior.output (prior.view (commonInput lam C) B.tape tr) =
        (B.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) tr).map (fun _ => [])
    rw [hRun,hTape]
    exact hr

/-- An admitted completed Section 10 state gives the actual target
seed and all original runtime inputs, including the decoded zero pads. -/
theorem ProtocolOriginalForestTargetView.initial
    {A : Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (τ : Transcript) (hPrefix : A.prior <+: τ) (hLength : τ.length = prior.rounds (commonInput lam C))
    (s : NativeCCZKeyState (V lam C))
    (hState : A.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) τ = some s) :
    let x := commonInput lam C
    let start := prior.rounds x
    let B := A.layout
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    ∃ initial : RegisterKeys (V lam C) (Width lam C),
      (∀ q : Fin (Width lam C), ∃ L : PreparationLeafPlacement .zero (V lam C) B.base (Pprep lam C).n B.sourceRounds plans,
        B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
          (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) ∧
      ∀ tr : Transcript, τ <+: tr → let view := Vfy.view x A.tape tr
        (prior.output (prior.view x A.tape (tr.take start))).isSome = true ∧
        A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) tr = some s ∧
        retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation A.run.π)),tup A.run.roster] ∧
        seed view = tup ((targetInitialLiveGeometry (V lam C) (D lam C) lam C).rows B.place initial) := by
  intro x start B plans
  obtain ⟨initial,hSeeds,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed (V lam C) (D lam C) B.bits B.base
    (Pprep lam C).n B.sourceRounds lam C Vfy start B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  have hPass : (prior.output (prior.view x A.tape τ)).isSome = true := by
    rw [(h.read τ hPrefix).2.2,hState]
    rfl
  refine ⟨initial,fun q => ?_,?_⟩
  · obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  intro tr hTr view
  have hsLength : τ.length = start := hLength
  have ht : tr.take start = τ := hsLength ▸ (List.prefix_iff_eq_take.mp hTr).symm
  have hS : A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) tr = some s := by
    rw [← A.run.stateAt_take_completed split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) start tr h.complete
      (hsLength ▸ hTr.length_le),ht]
    exact hState
  have hAt := h.read tr (hPrefix.trans hTr)
  have hBank : bank view = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [h.perm,A.roster]
    exact hAt.1
  refine ⟨by rwa [ht],hS,?_,hAt.1,hSeeds A.tape tr (hContext Vfy lam C A.tape tr _ _ hBank)⟩
  rw [hAt.2.1,hS]
  rfl

/-- A failed original Section 10 state contributes no accepted
target output along any continuation of its completed raw prefix. -/
theorem ProtocolOriginalForestTargetView.reject
    {A : Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hPrior : ∀ tr : Transcript,
      let x := commonInput lam C
      (Vfy.output (Vfy.view x A.tape tr)).isSome = true →
      (prior.output (prior.view x A.tape (tr.take (prior.rounds x)))).isSome = true)
    (τ : Transcript) (hPrefix : A.prior <+: τ)
    (hLength : τ.length = prior.rounds (commonInput lam C))
    (hState : A.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) τ = none) :
    ∀ tr : Transcript, τ <+: tr → Vfy.output (Vfy.view (commonInput lam C) A.tape tr) = none := by
  intro tr hTr
  have ht : tr.take (prior.rounds (commonInput lam C)) = τ :=
    hLength ▸ (List.prefix_iff_eq_take.mp hTr).symm
  have hMissing := (h.read τ hPrefix).2.2.trans (congrArg (Option.map fun _ => []) hState)
  cases ha : Vfy.output (Vfy.view (commonInput lam C) A.tape tr) with
  | none => rfl
  | some z =>
    have hPass := hPrior tr (by rw [ha]; rfl)
    rw [ht,hMissing] at hPass
    cases hPass

end

end QSampVerif.HNTest.NativeMeasurement
