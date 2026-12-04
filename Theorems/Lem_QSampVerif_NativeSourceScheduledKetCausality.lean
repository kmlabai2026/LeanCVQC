import Theorems.Lem_QSampVerif_NativeSourceScheduledChronology
import Theorems.Lem_QSampVerif_NativeSourceScheduledCausality

set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript

/-- The original public packet prepared by the actual source message
machine, as a function of its protected input bits. -/
def scheduledHistoryMessage {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9)
    (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (seed : Qubits (width original rounds modes.length bits))
    (i : Fin rounds) (b : Bool) : Str :=
  independentMarkedStaticMessage S κ L bits C₀ d (2*i.val+b.toNat) modes
    (List.ofFn (seed ∘ originalCoins original rounds modes.length bits)) reference
    ((tapeLayout original rounds modes.length bits).read seed) (seed ∘ diagnosisCoins original rounds modes.length bits i)

/-- A logical prefix amplitude is insensitive to original coin blocks
and mark slots the execution has yet to reach. This conclusion applies
after tracing the deterministic machine spectators. -/
theorem scheduledHistoryKet_prefix_congr {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ) (anchor : Fin rounds → Fin 9)
    (x y : Qubits (width original rounds modes.length bits)) (t : ℕ) :
    let K := modes.length
    let coins₀ := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ originalCoins original rounds K bits))
    let coins₁ := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (y ∘ originalCoins original rounds K bits))
    let aux₀ := (tapeLayout original rounds K bits).read x
    let aux₁ := (tapeLayout original rounds K bits).read y
    (∀ j < t, coins₀ j = coins₁ j) →
    (∀ i : Fin rounds, i.val < t → x ∘ diagnosisCoins original rounds K bits i = y ∘ diagnosisCoins original rounds K bits i ∧
      x ∘ twirlCoins original rounds K bits i = y ∘ twirlCoins original rounds K bits i ∧
      x (phaseCoin original rounds K bits i) = y (phaseCoin original rounds K bits i)) →
    (∀ i : Fin rounds, i.val < t → rspIndexedChoice C₀ K d coins₀ i.val = true →
      let rank := rspIndexedMarkedKept C₀ K d coins₀ i.val
      (∀ j : Fin K, j.val ≤ rank → aux₀.marks j = aux₁.marks j) ∧
      (∀ j : Fin K, j.val = rank → aux₀.families j = aux₁.families j)) →
    let step₀ := scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code clip anchor
      (scheduledHistoryMessage S reference bits C₀ d κ L modes x) x
    let step₁ := scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code clip anchor
      (scheduledHistoryMessage S reference bits C₀ d κ L modes y) y
    nativeArenaHistoryKet step₀ (zeroState P.n) t = nativeArenaHistoryKet step₁ (zeroState P.n) t := by
  intro K coins₀ coins₁ aux₀ aux₁ hCoins hAux hTape step₀ step₁
  have hStep (j : ℕ) (hj : j < t) : step₀ j = step₁ j := by
    funext report φ
    by_cases h : j < rounds
    · let i : Fin rounds := ⟨j,h⟩
      let s₀ := List.ofFn (x ∘ originalCoins original rounds K bits)
      let s₁ := List.ofFn (y ∘ originalCoins original rounds K bits)
      let dx := x ∘ diagnosisCoins original rounds K bits i
      let tx := x ∘ twirlCoins original rounds K bits i
      let px := x (phaseCoin original rounds K bits i)
      obtain ⟨hDiag,hTwirl,hPhase⟩ := hAux i hj
      obtain ⟨hm,hd,hc,hp⟩ := independentMarkedStatic_controls_congr S κ L bits C₀ d j modes s₀ s₁ aux₀ aux₁ dx tx px reference code
        (fun u hu => hCoins u (hu.trans_lt hj)) (hTape i hj)
      have hMessage (b : Bool) : scheduledHistoryMessage S reference bits C₀ d κ L modes x i b =
          scheduledHistoryMessage S reference bits C₀ d κ L modes y i b :=
        (hm b).trans (congrArg (independentMarkedStaticMessage S κ L bits C₀ d (2*j+b.toNat) modes s₁ reference aux₁) hDiag)
      have hDiagnosis : readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip x report.1 =
          readDiagnosis (original := original) S reference bits C₀ d κ L modes i code clip y report.1 := by
        let raw := (List.ofFn report.1).take clip
        exact (hd raw).trans (congrArg (fun fresh => independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes
          s₁ aux₁ fresh reference code raw) hDiag)
      have hContinuation : readContinuation (original := original) S bits C₀ d κ L modes i x =
          readContinuation (original := original) S bits C₀ d κ L modes i y :=
        hc.trans (congrArg₂ (independentMarkedStaticContinuationSetting C₀ d j modes coins₁ aux₁) hTwirl hPhase)
      have hPolicy : readPolicy (original := original) S bits C₀ d κ L modes i x = readPolicy (original := original) S bits C₀ d κ L modes i y := hp
      let parameters (seed : Qubits (width original rounds K bits)) :=
        (readDiagnosis S reference bits C₀ d κ L modes i code clip seed report.1,
          readContinuation S bits C₀ d κ L modes i seed,readPolicy S bits C₀ d κ L modes i seed,
          scheduledHistoryMessage S reference bits C₀ d κ L modes seed i false,
          scheduledHistoryMessage S reference bits C₀ d κ L modes seed i true)
      let core := nativeSourceLiveCore P.n j
      let first := markedOriginalStep P (2*j)
      let second := markedOriginalStep P (2*j+1)
      let output (params : DefectSetting × MarkedContinuationSetting × SourceSubstitution SourceDefectFamily × Str × Str) :=
        nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) params.1 (markedPolicyRecord right params.2.2.1 0)
          report.2.1.1 params.2.1 params.2.2.2.2 report.2.1.2 (report.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
          (nativeChartResponse core first params.2.2.2.1 φ report.1)
      have h0 : step₀ j report φ = output (parameters x) := dif_pos h
      have h1 : step₁ j report φ = output (parameters y) := dif_pos h
      have he : parameters x = parameters y := Prod.ext hDiagnosis
        (Prod.ext hContinuation (Prod.ext hPolicy (Prod.ext (hMessage false) (hMessage true))))
      exact h0.trans ((congrArg output he).trans h1.symm)
    · have h0 : step₀ j report φ = 0 := dif_neg h
      have h1 : step₁ j report φ = 0 := dif_neg h
      exact h0.trans h1.symm
  exact nativeArenaHistoryKet_congr step₀ step₁ (zeroState P.n) t hStep

/-- A real call has exactly the original two-response trajectory,
with a unique blank sign and label and a clean new chart. -/
theorem scheduledHistoryKetStep_of_real {original rounds : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (bits C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (message : Fin rounds → Bool → Str) (seed : Qubits (width original rounds modes.length bits))
    (i : Fin rounds) (report : ScheduledHistoryReport P i.val) (φ : QState (nativeSourceWidth P.n i.val))
    (hReal : readPolicy (original := original) S bits C₀ d κ L modes i seed = .real) :
    let core := nativeSourceLiveCore P.n i.val
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    scheduledHistoryKetStep (original := original) S reference right P bits C₀ d κ L modes code clip anchor message seed i.val report φ =
      if report.2.1.1 = false ∧ report.2.1.2 = (fun _ => false) then
        Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n i.val))
          (nativeChartResponse core second (message i true) (nativeChartResponse core first (message i false) φ report.1) report.2.2)
      else 0 := by
  intro core first second
  have hContinuation : (readContinuation (original := original) S bits C₀ d κ L modes i seed).policy = .real := hReal
  have hActive : markedPolicyRecord right (readPolicy (original := original) S bits C₀ d κ L modes i seed) 0 = false := by
    rw [hReal]
    rfl
  simp only [scheduledHistoryKetStep,dif_pos i.isLt]
  rw [hActive,nativeMarkedRoundBranch_of_real _ _ _ _ hContinuation]
  exact if_congr Iff.rfl (congrArg (Steane.onRegister (regularTagInputWire (nativeSourceWidth P.n i.val)))
    (nativeChartResponse_eq_placedResponse core (nativeSourceLiveCore_strictMono P.n i.val) second (message i true)
      (nativeChartResponse core first (message i false) φ report.1) report.2.2).symm) rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
