import Theorems.Lem_QSampVerif_NativeSourceLiteralAttemptReplay
import Theorems.Lem_QSampVerif_RSPHonestTagSelection
import Theorems.Lem_QSampVerif_RSPMarkedClippedReplay
import Theorems.Lem_QSampVerif_HNSourceCompiledCompleteness
import Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel HonestSourceEval NativeMeasurement
open scoped Classical

/-- Reconstruct each parsed source coin row from its independent setup
and ciphertext seed arrays, with zero padding beyond the source bank. -/
def rspSourceSectionCoins {S : QFHEScheme} {κ L bits N : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) (i : ℕ) :
    RSPAttemptCoins S κ L bits :=
  rspAttemptCoinsFromSections (if h : i < N then setup ⟨i,h⟩ else default)
    (if h : i < N then cipher ⟨i,h⟩ else default)

theorem rspSourceSectionCoins_fin {S : QFHEScheme} {κ L bits N : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L) (i : Fin N) :
    rspSourceSectionCoins setup cipher i.val = rspAttemptCoinsFromSections (setup i) (cipher i) := by
  simp [rspSourceSectionCoins,i.isLt]

/-- The keep decision ignores cryptographic randomness, including in
surplus attempts beyond the required bank. -/
theorem rspIndexedChoice_sections {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ K d : ℕ) (setup : Fin N → RSPAttemptSetupCoins bits) (cipher other : Fin N → RSPAttemptCipherCoins S κ L) :
    rspIndexedChoice C₀ K d (rspSourceSectionCoins setup cipher) =
      rspIndexedChoice C₀ K d (rspSourceSectionCoins setup other) := rfl

/-- Both branches of the actual request are determined by its setup,
including the count of retained preparations and the sampled test. -/
theorem rspIndexedRequest_sections {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher other : Fin N → RSPAttemptCipherCoins S κ L) :
    rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup cipher) =
      rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup other) := by
  funext i
  unfold rspIndexedRequest
  rw [rspIndexedChoice_sections C₀ modes.length d setup cipher other]
  rfl

/-- The actual original tape with any later coins parses exactly into
these setup and ciphertext seeds at each source attempt. -/
theorem rspSourceSectionCoins_parse {S : QFHEScheme} {κ L bits N : ℕ}
    (setup : Fin N → RSPAttemptSetupCoins bits) (cipher : Fin N → RSPAttemptCipherCoins S κ L)
    (suffix : Str) (i : Fin N) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher))
    rspAttemptCoinsAt S κ L bits i.val (tape++suffix) = rspSourceSectionCoins setup cipher i.val := by
  intro tape
  rw [rspAttemptCoinsAt_append S κ L bits N i.val tape suffix List.length_ofFn i.isLt]
  rw [rspSourceSectionCoins_fin]
  have h := rspCoinTapeSections_parse S κ L bits N ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) i
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The original indexed messages as a function of the split tape. -/
def rspSourceSectionMessages {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (round : ℕ) : Str :=
  let coins := rspSourceSectionCoins setup cipher
  let req := rspIndexedRequest C₀ d modes coins (round/2)
  if round % 2 = 0 then rspAttemptFirstPacket req (coins (round/2)) else req.secondMessage

/-- The split-tape program agrees with the original source messages,
independently of any suffix bits on the retained verifier tape. -/
theorem rspSourceSectionMessages_parse {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (suffix : Str) (round : ℕ) (hRound : round < 2*N) :
    let tape := List.ofFn ((rspCoinTapeSections S κ L bits N).symm (setup,cipher)) ++ suffix
    rspIndexedMessage S κ L bits C₀ d modes tape round = rspSourceSectionMessages C₀ d modes setup cipher round := by
  intro tape
  let coins j := rspAttemptCoinsAt S κ L bits j tape
  let other := rspSourceSectionCoins setup cipher
  have hCoins (j : ℕ) (hj : j < N) : coins j = other j := rspSourceSectionCoins_parse setup cipher suffix ⟨j,hj⟩
  have hi : round/2 < N := by omega
  have hKeep := rspKeptIndices_congr (rspIndexedChoice C₀ modes.length d coins) (rspIndexedChoice C₀ modes.length d other)
    modes.length (round/2) (fun j hj => by unfold rspIndexedChoice; rw [hCoins j (hj.trans hi)])
  have hReq : rspIndexedRequest C₀ d modes coins (round/2) = rspIndexedRequest C₀ d modes other (round/2) := by
    unfold rspIndexedRequest
    rw [hKeep,hCoins _ hi]
  change (if round % 2 = 0 then rspAttemptFirstPacket (rspIndexedRequest C₀ d modes coins (round/2)) (coins (round/2))
    else (rspIndexedRequest C₀ d modes coins (round/2)).secondMessage) = _
  rw [hReq,hCoins _ hi]
  rfl

/-- If an attempt appears in the retained prefix, the request is its
literal preparation question. Membership uses the full source horizon. -/
theorem rspIndexedRequest_of_retained {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (i : ℕ) (h : i ∈ rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length N) :
    ∃ axes, rspIndexedRequest C₀ d modes coins i = .prepare axes := by
  have hKeep : rspIndexedChoice C₀ modes.length d coins i = true :=
    (List.mem_filter.mp (List.mem_of_mem_take h)).2
  simp only [rspIndexedRequest,rspAttemptRequestAtCount,show rspChoosePreparation C₀ modes.length d (coins i).keep = true from hKeep,if_true]
  exact ⟨_,rfl⟩

/-- Membership in the fixed retained window is decided when this
attempt is reached. Later setup coins cannot change that membership. -/
theorem rspKeptIndices_mem_at {i N : ℕ} (choose : ℕ → Bool) (K : ℕ) (hi : i < N) :
    i ∈ rspKeptIndices choose K N ↔ choose i = true ∧ (rspKeptIndices choose K i).length < K := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [rspKeptIndices_succ]
    by_cases h : i = N
    · subst i
      have hOld : N ∉ rspKeptIndices choose K N := by
        intro hN
        have := List.mem_range.mp ((List.mem_filter.mp (List.mem_of_mem_take hN)).1)
        omega
      by_cases hTake : (choose N && decide ((rspKeptIndices choose K N).length < K)) = true
      · rw [if_pos hTake]
        have hBoth := Bool.and_eq_true_iff.mp hTake
        have hCount := of_decide_eq_true hBoth.2
        simp [hBoth.1,hCount]
      · have hNo : ¬(choose N = true ∧ (rspKeptIndices choose K N).length < K) := by
          simpa only [Bool.and_eq_true_iff,decide_eq_true_eq] using hTake
        rw [if_neg hTake]
        simp [hOld,hNo]
    · have hj : i < N := by omega
      split
      · simpa [h] using ih hj
      · exact ih hj

/-- `SourcePacketsFit` bounds the exact decryption prefix consumed by
an arbitrary prover's first raw response. The second question consumes
at most nine bits. -/
theorem rspIndexedRequest_report_fit {S : QFHEScheme} {κ L bits packetSize data gates reports cap : ℕ}
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) :
    let req := rspIndexedRequest C₀ d modes coins i
    let pkt := rspAttemptFirstPacket req (coins i)
    (S.eval (packetEvaluationKey pkt) sourceCircuit.code (packetCiphertext pkt)).outW.length ≤ cap ∧
      (match req with | .test trial => trial.second.answerBits ≤ cap | .prepare _ => True) := by
  intro req pkt
  have hFrame : (req.first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9 := by
    dsimp only [req,rspIndexedRequest,rspAttemptRequestAtCount]
    split
    · exact sourcePrepare_code_length _
    · exact sourceTest_first_code_length _
  constructor
  · let x := req.first.fixedCode (Question.frameWidth 9)
    let seed := coins i
    let key := S.gen κ L (List.ofFn seed.keygen)
    let coin : Qubits (S.encCoins κ x.length) := seed.encrypt ∘ Fin.cast (congrArg (S.encCoins κ) hFrame)
    have hCoin : List.ofFn coin = List.ofFn seed.encrypt := List.ofFn_congr (congrArg (S.encCoins κ) hFrame) _
    change (S.eval (packetEvaluationKey (tup [key.2,S.enc κ key.1 x (List.ofFn seed.encrypt)])) sourceCircuit.code
      (packetCiphertext (tup [key.2,S.enc κ key.1 x (List.ofFn seed.encrypt)]))).outW.length ≤ cap
    rw [packetEvaluationKey_tup,packetCiphertext_tup,← hCoin]
    exact (hPackets x hFrame seed.keygen coin).2.2.2.trans hCap
  · dsimp only [req,rspIndexedRequest,rspAttemptRequestAtCount]
    by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
    · rw [if_pos h]
      trivial
    · rw [if_neg h]
      exact (sourceSecondQuestion_fits _).1.trans hNine

/-- A fixed request sequence decodes the same grouped log after clipping
original raw replies when the two consumed answer widths fit the cap. -/
theorem rspIndexedLog_clip {S : QFHEScheme} {κ L bits : ℕ}
    (code : Str) (C₀ d cap N : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (raw : ℕ → Str × Str)
    (hFirst : ∀ i < N, let pkt := rspAttemptFirstPacket (rspIndexedRequest C₀ d modes coins i) (coins i)
      (S.eval (packetEvaluationKey pkt) code (packetCiphertext pkt)).outW.length ≤ cap)
    (hSecond : ∀ i < N, match rspIndexedRequest C₀ d modes coins i with
      | .test trial => trial.second.answerBits ≤ cap
      | .prepare _ => True) :
    rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins (fun i => ((raw i).1.take cap,(raw i).2.take cap)) N =
      rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins raw N := by
  induction N with
  | zero => simp [rspIndexedLog,rspKeptIndices]
  | succ N ih =>
    rw [rspIndexedLog_succ, rspIndexedLog_succ, ih (fun i hi => hFirst i (by omega)) (fun i hi => hSecond i (by omega))]
    let log := rspIndexedLog (sourceFirstDecoder code) C₀ d modes coins raw N
    let req := rspIndexedRequest C₀ d modes coins N
    have hReq : rspAttemptRequest C₀ d modes log (coins N) = req := by
      unfold log req rspAttemptRequest rspIndexedRequest
      congr 1
      simp [rspIndexedLog]
    unfold rspReplayAttempt
    rw [hReq]
    have h₁ : rspAttemptDecode (sourceFirstDecoder code) req (coins N) ((raw N).1.take cap) =
        rspAttemptDecode (sourceFirstDecoder code) req (coins N) (raw N).1 :=
      sourceFirstDecoder_take cap _ _ [] _ _ (hFirst N (by omega))
    dsimp only
    rw [h₁]
    cases h : req with
    | test trial =>
      have h₂ := hSecond N (Nat.lt_succ_self N)
      rw [show rspIndexedRequest C₀ d modes coins N = .test trial from h] at h₂
      simp only [rspRecordAttempt, Trial.acceptsReport_second_take trial cap _ _ h₂]
    | prepare axes => rfl

end QSampVerif.HNTest
