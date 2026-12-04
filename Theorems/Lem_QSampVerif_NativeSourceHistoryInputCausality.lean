import Theorems.Lem_QSampVerif_NativeSourceProtectedCoinBlocks

set_option autoImplicit false
set_option maxRecDepth 9600
set_option maxHeartbeats 2600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript

def NativeSourceHistoryInputs.coins {rounds K bits : ℕ} (x : NativeSourceHistoryInputs rounds K bits)
    (S : QFHEScheme) (κ L j : ℕ) : RSPAttemptCoins S κ L bits := rspAttemptCoinsAt S κ L bits j x.original

theorem rspIndexedMarkedKept_mono {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (coin : ℕ → RSPAttemptCoins S κ L bits) : Monotone (rspIndexedMarkedKept C₀ K d coin) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold rspIndexedMarkedKept
  rw [rspKeptIndices_succ]
  split <;> simp

theorem rspIndexedMarkedKept_lt_future {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (coin : ℕ → RSPAttemptCoins S κ L bits) {j t : ℕ} (h : j < t)
    (hKeep : rspIndexedChoice C₀ K d coin j = true) (hFit : rspIndexedMarkedKept C₀ K d coin t < K) :
    rspIndexedMarkedKept C₀ K d coin j < rspIndexedMarkedKept C₀ K d coin t := by
  have hMono := rspIndexedMarkedKept_mono C₀ K d coin
  have hj := (hMono h.le).trans_lt hFit
  have hNext : rspIndexedMarkedKept C₀ K d coin (j+1) = rspIndexedMarkedKept C₀ K d coin j + 1 := by
    unfold rspIndexedMarkedKept at hj ⊢
    rw [rspKeptIndices_succ]
    simp [hKeep,hj]
  have hBound := hMono (Nat.succ_le_of_lt h)
  rw [hNext] at hBound
  omega

/-- Every earlier live amplitude and counter is determined by its consumed
original and auxiliary coin blocks and the reached retained tape entries. -/
theorem NativeSourceHistoryInputs.prefix_congr {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (code : Str) (clip : ℕ)
    (anchor : Fin rounds → Fin 9) (t : ℕ) (ht : t ≤ rounds)
    (x y : NativeSourceHistoryInputs rounds modes.length bits) :
    let rank := rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) t
    (∀ j < t, x.coins S κ L j = y.coins S κ L j) →
    (∀ i : Fin rounds, i.val < t → x.diagnostic i = y.diagnostic i ∧ x.twirl i = y.twirl i ∧ x.phase i = y.phase i) →
    (∀ i : Fin rounds, i.val < t → rspIndexedChoice C₀ modes.length d (x.coins S κ L) i.val = true →
      let r := rspIndexedMarkedKept C₀ modes.length d (x.coins S κ L) i.val
      (∀ k : Fin modes.length, k.val ≤ r → x.tape.marks k = y.tape.marks k) ∧
      (∀ k : Fin modes.length, k.val = r → x.tape.families k = y.tape.families k)) →
    (∀ k : Fin modes.length, k.val < rank → x.tape.marks k = y.tape.marks k ∧ x.tape.families k = y.tape.families k) →
    nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t =
      nativeArenaHistoryKet (y.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) t ∧
    (∀ p : NativeArenaHistory (ScheduledHistoryReport P) t,
      x.counters S right decode C₀ d κ L clip modes p =
        y.counters S right decode C₀ d κ L clip modes p) := by
  intro rank hCoins hAux hControl hTape
  have hParameters (i : Fin rounds) (hi : i.val < t) := independentMarkedStatic_controls_congr S κ L bits C₀ d i.val modes
    x.original y.original x.tape y.tape (x.diagnostic i) (x.twirl i) (x.phase i) reference code
      (fun k hk => hCoins k (hk.trans_lt hi)) (hControl i hi)
  have hEqPolicy (j : ℕ) (hj : j < t) : x.expected S right C₀ d κ L modes j = y.expected S right C₀ d κ L modes j := by
    have hRound : j < rounds := hj.trans_le ht
    let i : Fin rounds := ⟨j,hRound⟩
    simp only [NativeSourceHistoryInputs.expected,dif_pos hRound]
    exact congrArg (fun p => markedPolicyRecord right p 2) (hParameters i hj).2.2.2
  have hStep (j : ℕ) (hj : j < t) : x.step S reference right P C₀ d κ L modes code clip anchor j =
      y.step S reference right P C₀ d κ L modes code clip anchor j := by
    funext p φ
    have hRound : j < rounds := hj.trans_le ht
    let i : Fin rounds := ⟨j,hRound⟩
    obtain ⟨hm,hd,hc,hp⟩ := hParameters i hj
    obtain ⟨hDiag,hTwirl,hPhase⟩ := hAux i hj
    let raw := (List.ofFn p.1).take clip
    have hMessage (b : Bool) : x.message S reference C₀ d κ L modes i b = y.message S reference C₀ d κ L modes i b :=
      (hm b).trans (congrArg (independentMarkedStaticMessage S κ L bits C₀ d (2*j+b.toNat) modes y.original reference y.tape) hDiag)
    have hDiagnosis : independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes x.original x.tape (x.diagnostic i) reference code raw =
        independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes y.original y.tape (y.diagnostic i) reference code raw :=
      (hd raw).trans (congrArg (fun fresh => independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes y.original y.tape fresh reference code raw) hDiag)
    have hContinuation : independentMarkedStaticContinuationSetting C₀ d j modes (x.coins S κ L) x.tape (x.twirl i) (x.phase i) =
        independentMarkedStaticContinuationSetting C₀ d j modes (y.coins S κ L) y.tape (y.twirl i) (y.phase i) :=
      hc.trans (congrArg₂ (independentMarkedStaticContinuationSetting C₀ d j modes (y.coins S κ L) y.tape) hTwirl hPhase)
    let parameters (z : NativeSourceHistoryInputs rounds modes.length bits) :=
      (independentMarkedStaticDiagnosisSetting S κ L bits C₀ d j modes z.original z.tape (z.diagnostic i) reference code raw,
        independentMarkedStaticContinuationSetting C₀ d j modes (z.coins S κ L) z.tape (z.twirl i) (z.phase i),
        rspIndexedMarkedPolicy C₀ d modes (z.coins S κ L) z.tape j,
        z.message S reference C₀ d κ L modes i false,z.message S reference C₀ d κ L modes i true)
    let core := nativeSourceLiveCore P.n j
    let first := markedOriginalStep P (2*j)
    let second := markedOriginalStep P (2*j+1)
    let output (a : DefectSetting × MarkedContinuationSetting × SourceSubstitution SourceDefectFamily × Str × Str) :=
      nativeMarkedRoundBranch (placeSourceRound core second) (anchor i) a.1 (markedPolicyRecord right a.2.2.1 0)
        p.2.1.1 a.2.1 a.2.2.2.2 p.2.1.2 (p.2.2 ∘ Fin.cast (placeSourceRound_report_length core second))
        (nativeChartResponse core first a.2.2.2.1 φ p.1)
    have hX : x.step S reference right P C₀ d κ L modes code clip anchor j p φ = output (parameters x) := dif_pos hRound
    have hY : y.step S reference right P C₀ d κ L modes code clip anchor j p φ = output (parameters y) := dif_pos hRound
    have he : parameters x = parameters y := Prod.ext hDiagnosis (Prod.ext hContinuation (Prod.ext hp (Prod.ext (hMessage false) (hMessage true))))
    exact hX.trans ((congrArg output he).trans hY.symm)
  refine ⟨nativeArenaHistoryKet_congr _ _ (zeroState P.n) t hStep,fun p => ?_⟩
  have hOrig := rspIndexedMarkedCounters_prefix_congr decode C₀ d t modes (x.coins S κ L) (y.coins S κ L)
    (scheduledHistoryReplies clip p) (scheduledHistoryReplies clip p) x.tape (scheduledHistoryBad p) (scheduledHistoryBad p)
    (x.expected S right C₀ d κ L modes) (y.expected S right C₀ d κ L modes) hCoins (fun _ _ => rfl) (fun _ _ => rfl) hEqPolicy
  have hMarks := rspIndexedMarkedCounters_unreached_slots decode C₀ d modes (y.coins S κ L)
    (scheduledHistoryReplies clip p) x.tape y.tape (scheduledHistoryBad p) (y.expected S right C₀ d κ L modes) rank t
    (fun k hk => (hTape k hk).1) (fun k hk => (hTape k hk).2)
    (rspIndexedMarkedKept_prefix_congr C₀ modes.length d t (x.coins S κ L) (y.coins S κ L) hCoins).ge
  exact hOrig.trans hMarks

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
