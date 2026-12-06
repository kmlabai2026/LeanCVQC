import Theorems.Lem_QSampVerif_ProtocolFourOriginalRosterRejection
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutFourOutput

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript NativeProgramEncoding CCZInjection
open FourOriginalClearFrontier _root_.QSampVerif.NativeEvalProgram
open scoped Classical Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The original front-boundary output equals the sum of the actual
disclosure paths and the public Four paths on the selected geometry.
The final linear continuation reads the original accepted history. -/
theorem originalRosterTargetOutput_eq_public {O : Type*} [Fintype O] [DecidableEq O]
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
    {front beforeCCZ prior V : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck : Str → Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R' : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript) (P : Prover) (hAmbient : P.n = ambient)
    (decode : Str → Option O) (ψ : QState P.n)
    (css : ∀ j : FourJobs jobs, AddSubgroup (Word (originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : FourJobs jobs) (y : Fin 3 → Word (originalRosterWidth jobs v j)),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y)
    (hSelection : ∀ r : Fin (rounds jobs d), (R.leaves r).selected = (R'.leaves r).selected)
    (hClock : rounds jobs d = protocolFourDistillationRounds lam C) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let N := Cuts jobs d
    let endFour := start+N
    let endDecoration := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    let fixedNext := R'.originalRosterPublicNext start
    let readout := nativeAcceptedOutput P next output endFour (V.rounds x-endFour)
    history.length = cut →
    (front.output (front.view x tape history)).isSome = true →
    cut ≤ prior.rounds x → endFour ≤ V.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    endDecoration = start+protocolFourAndGadgetRounds lam C →
    beforeCCZ.msgBound x = V.msgBound x →
    (∀ tr, tr.length < endDecoration → V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr)) →
    (∀ tr, tr.take cut = history →
      context (beforeCCZ.view x tape tr) = contextWord v d bits base sourceRounds π jobs tapes keys) →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    sharedEvalInputSize ambient gates reports ≤ beforeCCZ.msgBound x →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (beforeCCZ.output (beforeCCZ.view x tape (τ.take endDecoration))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape cut history decode (amplitudeDensity ψ) =
      ∑ a : Path P cut 1, ∑ b : Path P start N,
        let past := adaptiveResourceHistory P next cut 1 a history
        let A := adaptivePathKraus P next cut 1 a history
        let tr := adaptiveResourceHistory P fixedNext start N b past
        let Q := originalRosterReadPath P fixedNext start (beforeCCZ.msgBound x) past b css
        readout tr (nativePacketPhysicalSuffix (fun k => 3*fourOriginalRosterWidth d (originalRosterWidth jobs v) k)
          Q.step Q.msg Q.raw Q.select Q.accept 0 N
          (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2)
          (amplitudeDensity (A *ᵥ ψ))) := by
  subst ambient
  intro x cut start N endFour endDecoration next output fixedNext readout
    hHistory hFront hPrior hFour hFinal hDecoration hCap hNext hContext hBounds hSize hFrontPass hDecorationPass hPriorPass
  have hCount : rounds jobs d = N := originalRosterCount jobs d
  let pass (tr : Transcript) := ∀ r : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := V) x tr r.val = true
  let admit (tr : Transcript) := decide (pass tr)
  have hTake (tr : Transcript) (h : history <+: tr) : tr.take cut = history := by
    obtain ⟨tail,rfl⟩ := h
    exact (congrArg (fun n => (history++tail).take n) hHistory.symm).trans List.take_append_length
  have hFullPrefix (a : Path P cut 1) (b : Path P start N) :
      history <+: adaptiveResourceHistory P next start N b (adaptiveResourceHistory P next cut 1 a history) := by
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hReject (a : Path P cut 1) (b : Path P start N) :
      let past := adaptiveResourceHistory P next cut 1 a history
      let tr := adaptiveResourceHistory P next start N b past
      admit tr = false → ∀ τ, tr <+: τ → output τ = none := by
    intro past tr hFail τ hPrefix
    have hPost : past.length = start := by rw [adaptiveResourceHistory_length,hHistory]
    have hLen : tr.length = cut+1+rounds jobs d := by
      rw [adaptiveResourceHistory_length,hPost,hCount]
    have hFirst := hTake tr (hFullPrefix a b)
    exact R.literalFourReject_noExtension hCB hState hRoute lam C tape tr decode hClock
      hDecoration hLen (by rwa [hFirst]) hCap
      (fun u hu => hContext u (hTake u ((hFullPrefix a b).trans hu))) hDecorationPass
      (of_decide_eq_false hFail) τ hPrefix
  rw [protocolNativeTargetCutOutput_fourSplit front prior V P lam C tape history N decode (amplitudeDensity ψ)
    admit hHistory hPrior hFour hFinal hFrontPass hPriorPass hReject]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  let past := adaptiveResourceHistory P next cut 1 a history
  let A := adaptivePathKraus P next cut 1 a history
  let tr := adaptiveResourceHistory P next start N b past
  let B := adaptivePathKraus P next start N b past
  let Q := originalRosterReadPath P fixedNext start (beforeCCZ.msgBound x) past b css
  have hLenPast : past.length = start := by rw [adaptiveResourceHistory_length,hHistory]
  have hPast : past.take cut = history := hTake _ (List.prefix_append _ _)
  have hContext' (u : Transcript) (hu : u.take start = past) :
      context (beforeCCZ.view x tape u) = contextWord v d bits base sourceRounds π jobs tapes keys := by
    apply hContext
    have he : (u.take start).take cut = u.take cut := by rw [List.take_take,Nat.min_eq_left (Nat.le_succ cut)]
    rw [← he,hu,hPast]
  have hCommands (u : Transcript) (_ : start ≤ u.length) (hu : u.length < start+N) :
      next u = (beforeCCZ.next (beforeCCZ.view x tape u)).take (beforeCCZ.msgBound x) := by
    have hLe : start+N ≤ endDecoration := by
      rw [hDecoration,← hCount,hClock]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    unfold next
    rw [hNext u (hu.trans_le hLe),hCap]
  have hAccept : (∀ i : Fin N, R.literalVerdicts (front := front) (V := beforeCCZ) x tr i.val = true) ↔ pass tr := by
    constructor
    · intro h r
      have he := h ⟨r.val,hCount ▸ r.isLt⟩
      simpa only [literalVerdicts,hCap] using he
    · intro h i
      have he := h ⟨i.val,hCount.symm ▸ i.isLt⟩
      simpa only [literalVerdicts,hCap] using he
  have hDyad (K : Matrix (Qubits P.n) (Qubits P.n) ℂ) (w : QState P.n) :
      K * amplitudeDensity w * Kᴴ = amplitudeDensity (K *ᵥ w) := physicalConjugation_dyad K w w
  change readout tr (if admit tr then B * (A * amplitudeDensity ψ * Aᴴ) * Bᴴ else 0) = _
  rw [hDyad A,hDyad B]
  have hPath := R.originalRosterReadPath_apply_public R' hCB hState hRoute lam C tape past P rfl b css hCSS
    hSelection hClock (A *ᵥ ψ) next readout hLenPast (by rwa [hPast]) hContext' hCommands hBounds hSize
  change readout (adaptiveResourceHistory P fixedNext start N b past)
    (nativePacketPhysicalSuffix _ Q.step Q.msg Q.raw Q.select Q.accept 0 N
      (fourOriginalRosterMeasuredEquiv (originalRosterWidth jobs v) R.originalRosterKeyTape.2) (amplitudeDensity (A *ᵥ ψ))) =
    readout tr (if ∀ i : Fin N, R.literalVerdicts (front := front) (V := beforeCCZ) x tr i.val = true
      then amplitudeDensity (B *ᵥ (A *ᵥ ψ)) else 0) at hPath
  rw [if_congr hAccept rfl rfl] at hPath
  simpa only [admit,decide_eq_true_eq] using hPath.symm

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
