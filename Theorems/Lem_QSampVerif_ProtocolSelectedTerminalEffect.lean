import Theorems.Lem_QSampVerif_ProtocolSelectedTerminalSuffix
import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- A complete comparison of original accepting suffixes gives the
same guarded linear readout on every signed prepared state. -/
theorem protocolNativeTargetCutOutput_congr_accepting_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (leftTape rightTape : Str) (left right : Transcript) (start : ℕ) (decode : Str → Option O) :
    let x := commonInput lam C
    let after := V.rounds x-start
    left.length = start → right.length = start →
    start ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape ∈ [leftTape,rightTape], ∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ tape ∈ [leftTape,rightTape], ∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) →
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) →
    protocolNativeTargetCutOutput front prior V P lam C leftTape start left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape start right decode := by
  intro x after hLeft hRight hStart hFront hTime hAcceptFront hAcceptPrior hOut hNext
  classical
  apply LinearMap.ext
  intro ρ
  funext o
  let weight (i : O) : ℝ := if i = o then 1 else 0
  have hEffect (tape : Str) (tr : Transcript) (ht : tape ∈ [leftTape,rightTape]) (hr : tr.length = start) :=
    protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape start tr decode weight
      hr hStart hFront hTime (hAcceptFront tape ht) (hAcceptPrior tape ht)
  let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
  have hCommon : nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) start after left weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) start after right weight := by
    apply nativeAcceptedWeightedEffect_congr_accepting_suffix
    · intro tail hLen hCan
      obtain ⟨extra,hExtra,hPass⟩ := hCan
      have hRawPass : (V.output (V.view x leftTape (left++tail++extra))).isSome = true := by
        unfold out at hPass
        cases he : V.output (V.view x leftTape (left++tail++extra)) with
        | none =>
          rw [he,Option.bind_none,Option.isSome_none] at hPass
          exact hPass
        | some _ => rfl
      exact congrArg (List.take (V.msgBound x)) (hNext tail hLen ⟨extra,hExtra,hRawPass⟩)
    · intro tail hLen
      exact congrArg (fun word : Option Str => word.bind decode) (hOut tail hLen)
  change (protocolNativeWeightedTargetCuts front prior V P lam C leftTape start left decode weight * ρ).trace =
    (protocolNativeWeightedTargetCuts front prior V P lam C rightTape start right decode weight * ρ).trace
  rw [← hEffect leftTape left (by simp) hLeft,← hEffect rightTape right (by simp) hRight]
  exact congrArg (fun M : Matrix (Qubits P.n) (Qubits P.n) ℂ => (M * ρ).trace) hCommon

/-- Keeping just the original selected terminal pads and later private
controls fixes the original guarded continuation on arbitrary density. -/
theorem protocolNativeTargetCutOutput_of_selectedTerminalKeys {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (decode : Str → Option O)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    left.length = prep → right.length = prep →
    (front.output (front.view x leftTape left)).isSome = true →
    (front.output (front.view x rightTape right)).isSome = true →
    leftTape.drop boundary = rightTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    protocolNativeTargetCutOutput front prior V P lam C leftTape prep left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape prep right decode := by
  intro x prep boundary plans p copies jobs reveals v hLeft hRight hPassL hPassR hTape hPads
  have hClock := hClocks lam C
  change prior.rounds x = prep+1+protocolThroughCCZRounds lam C ∧
    V.rounds x = prep+1+protocolThroughTargetRounds lam C at hClock
  have hPrior : prep ≤ prior.rounds x := by rw [hClock.1]; omega
  have hTime : V.rounds x = prior.rounds x+(targetReadRounds lam C).length := by
    simp only [hClock.1,hClock.2,protocolThroughTargetRounds,Nat.add_assoc]
  have hAcceptFront (tape : Str) (τ : Transcript)
      (hAccept : (V.output (V.view x tape τ)).isSome = true) :
      (front.output (front.view x tape (τ.take prep))).isSome = true := by
    cases hOut : front.output (front.view x tape (τ.take prep)) with
    | some _ => rfl
    | none =>
      have hReject := hRun.1 lam C tape (τ.take (prior.rounds x))
      change front.output (front.view x tape ((τ.take (prior.rounds x)).take prep)) = none →
        prior.output (prior.view x tape (τ.take (prior.rounds x))) = none at hReject
      rw [List.take_take,Nat.min_eq_left hPrior] at hReject
      have hPass := hAcceptPrior lam C tape τ hAccept
      change (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true at hPass
      rw [hReject hOut] at hPass
      cases hPass
  obtain ⟨hOut,hNext⟩ := protocolSelectedTerminal_suffix_callbacks hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hFrontMsg hClocks hNextPrior hAcceptPrior lam C leftTape rightTape left right
    hLeft hRight hPassL hPassR hTape hPads
  exact protocolNativeTargetCutOutput_congr_accepting_suffix front prior V P lam C leftTape rightTape left right prep decode
    hLeft hRight le_rfl hPrior hTime (fun tape _ => hAcceptFront tape) (fun tape _ => hAcceptPrior lam C tape) hOut hNext

end QSampVerif.HNTest.NativeMeasurement
