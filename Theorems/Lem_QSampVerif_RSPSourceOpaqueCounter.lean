import Theorems.Lem_QSampVerif_RSPSourceOpaqueKeeps
import Theorems.Lem_QSampVerif_RSPAttemptCoinPacking
import Theorems.Lem_QSampVerif_RSPCounterDecision
import Theorems.Lem_QSampVerif_RSPNativeMarkedCausality

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement NativeFixedTranscript

/-- Replace the secret-generating and encryption coins only in retained
attempts. The score controller can use independent public dummy coins
at these slots, including the selected external challenge. -/
def rspOpaquePreparationCoins {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (coins dummy : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) : RSPAttemptCoins S κ L bits :=
  if rspIndexedChoice C₀ K d coins i then
    {coins i with keygen := (dummy i).keygen, encrypt := (dummy i).encrypt}
  else coins i

theorem rspOpaquePreparationCoins_choice {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d : ℕ)
    (coins dummy : ℕ → RSPAttemptCoins S κ L bits) :
    rspIndexedChoice C₀ K d (rspOpaquePreparationCoins C₀ K d coins dummy) = rspIndexedChoice C₀ K d coins := by
  funext i
  have hKeep : (rspOpaquePreparationCoins C₀ K d coins dummy i).keep = (coins i).keep := by
    unfold rspOpaquePreparationCoins
    split <;> rfl
  exact congrArg (rspChoosePreparation C₀ K d) hKeep

theorem rspOpaquePreparationCoins_request {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ)
    (modes : List RSPComputationMode) (coins dummy : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ) :
    rspIndexedRequest C₀ d modes (rspOpaquePreparationCoins C₀ modes.length d coins dummy) i =
      rspIndexedRequest C₀ d modes coins i := by
  unfold rspIndexedRequest
  rw [rspOpaquePreparationCoins_choice]
  simp only [rspOpaquePreparationCoins]
  split <;> rfl

private theorem rspOpaquePreparationCoins_test {S : QFHEScheme} {κ L bits : ℕ} (C₀ d : ℕ)
    (modes : List RSPComputationMode) (coins dummy : ℕ → RSPAttemptCoins S κ L bits) (i : ℕ)
    (h : ∃ trial, rspIndexedRequest C₀ d modes coins i = .test trial) :
    rspOpaquePreparationCoins C₀ modes.length d coins dummy i = coins i := by
  obtain ⟨trial, hTrial⟩ := h
  unfold rspOpaquePreparationCoins
  by_cases hk : rspIndexedChoice C₀ modes.length d coins i = true
  · unfold rspIndexedRequest rspAttemptRequestAtCount at hTrial
    change rspChoosePreparation C₀ modes.length d (coins i).keep = true at hk
    rw [hk,if_pos rfl] at hTrial
    cases hTrial
  · exact if_neg hk

/-- The complete source guard and the Bell indices are exactly the
original ones when ciphertext challenges from retained attempts have
unknown secret keys. The original raw transcript may be retained. -/
theorem rspIndexedLog_opaquePreparationCoins {S : QFHEScheme} {κ L bits : ℕ} (C₀ d N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins dummy : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) :
    let safe := rspOpaquePreparationCoins C₀ modes.length d coins dummy
    (rspIndexedLog decode C₀ d modes safe raw N).controlView =
      (rspIndexedLog decode C₀ d modes coins raw N).controlView := by
  intro safe
  apply (rspIndexedLog_controlView_of_opaque_keeps decode C₀ d N modes coins safe raw raw
    (fun i _ => congrFun (rspOpaquePreparationCoins_choice C₀ modes.length d coins dummy).symm i)
    (fun i _ => (rspOpaquePreparationCoins_request C₀ d modes coins dummy i).symm) ?_).symm
  intro i _ trial hi
  have hTest := rspOpaquePreparationCoins_test C₀ d modes coins dummy i ⟨trial,hi⟩
  change safe i = coins i at hTest
  rw [hTest]
  exact ⟨rfl,rfl⟩

/-- Serialize the independent replacement coins into the original tape
format. The later queue of private verifier coins stays bit-for-bit. -/
def rspOpaquePreparationTape (S : QFHEScheme) (κ L bits C₀ K d N : ℕ) (tape : Str)
    (dummy : ℕ → RSPAttemptCoins S κ L bits) : Str :=
  (List.ofFn (fun i : Fin N => rspOpaquePreparationCoins C₀ K d
    (fun j => rspAttemptCoinsAt S κ L bits j tape) dummy i.val)).flatMap RSPAttemptCoins.rawWord++
      tape.drop (N*rspAttemptCoinWidth S κ L bits)

theorem rspOpaquePreparationTape_drop (S : QFHEScheme) (κ L bits C₀ K d N : ℕ) (tape : Str)
    (dummy : ℕ → RSPAttemptCoins S κ L bits) :
    (rspOpaquePreparationTape S κ L bits C₀ K d N tape dummy).drop (N*rspAttemptCoinWidth S κ L bits) =
      tape.drop (N*rspAttemptCoinWidth S κ L bits) := by
  let pre := (List.ofFn (fun i : Fin N => rspOpaquePreparationCoins C₀ K d
    (fun j => rspAttemptCoinsAt S κ L bits j tape) dummy i.val)).flatMap RSPAttemptCoins.rawWord
  let later := tape.drop (N*rspAttemptCoinWidth S κ L bits)
  have hPre : pre.length = N*rspAttemptCoinWidth S κ L bits := by
    simp only [pre,rspAttemptCoins_rawWords_length,List.length_ofFn]
  change (pre++later).drop (N*rspAttemptCoinWidth S κ L bits) = later
  calc
    _ = (pre++later).drop pre.length := congrArg (fun n => (pre++later).drop n) hPre.symm
    _ = _ := List.drop_left

/-- Replaying the same literal measured source reports with an opaque
private tape exactly preserves the source guard and Bell routing. -/
theorem rspOpaquePreparationTape_controlView (S : QFHEScheme) (κ L bits C₀ d N : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (replies : List Str)
    (dummy : ℕ → RSPAttemptCoins S κ L bits) (hLen : replies.length/2 = N) :
    let safe := rspOpaquePreparationTape S κ L bits C₀ modes.length d N tape dummy
    (rspVerifierPrefixLog S κ L bits C₀ d modes decode safe replies).controlView =
      (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape replies).controlView := by
  intro safe
  let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
  let replacement := rspOpaquePreparationCoins C₀ modes.length d coins dummy
  let parsed := fun j => rspAttemptCoinsAt S κ L bits j safe
  let atReply := fun i => (rspCompletedReplies replies).getD i ([],[])
  have hAt (i : ℕ) (hi : i < N) : parsed i = replacement i := by
    let rows := List.ofFn (fun (j : Fin N) => replacement j.val)
    let j : Fin rows.length := ⟨i,by simpa only [rows,List.length_ofFn] using hi⟩
    exact (rspAttemptCoinsAt_rawWords rows (tape.drop (N*rspAttemptCoinWidth S κ L bits)) j).trans (List.getElem_ofFn ..)
  rw [rspVerifierPrefixLog_eq_indexed,rspVerifierPrefixLog_eq_indexed,hLen]
  change (rspIndexedLog decode C₀ d modes parsed atReply N).controlView =
    (rspIndexedLog decode C₀ d modes coins atReply N).controlView
  refine (rspIndexedLog_controlView_of_opaque_keeps decode C₀ d N modes parsed replacement atReply atReply
    (fun i hi => congrArg (rspChoosePreparation C₀ modes.length d) (congrArg RSPAttemptCoins.keep (hAt i hi)))
    (fun i hi => rspIndexedRequest_prefix_congr C₀ d i modes parsed replacement (fun j hj => hAt j (hj.trans_lt hi)))
    (fun i hi trial _ => by rw [hAt i hi]; exact ⟨rfl,rfl⟩)).trans ?_
  exact rspIndexedLog_opaquePreparationCoins C₀ d N modes decode coins dummy atReply

/-- Native score compilation can use the original counter machine and
measured raw replies with independently chosen coins at every keep.
The secret keys for externally challenged keep packets are unnecessary. -/
theorem rspOpaquePreparationCounter_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x : Str) (tr : Transcript) (C₀ d κ L bits : ℕ) (modes : List RSPComputationMode)
        (tape code : Str) (dummy : ℕ → RSPAttemptCoins S κ L bits),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let N := tr.length/2
        let safe := rspOpaquePreparationTape S κ L bits C₀ modes.length d N tape dummy
        let replies := tr.map (fun row => row.2.take (V.msgBound x))
        let original := rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder code) tape replies
        f (rspVerifierCounterInput C₀ d κ L bits N modes safe code (V.view x safe tr)) =
          unary (rspAttemptChecks C₀ d modes.length original).toNat := by
  obtain ⟨f,hF,hAt⟩ := rspVerifierCounterChecks_polytime hS
  refine ⟨f,hF,?_⟩
  intro V x tr C₀ d κ L bits modes tape code dummy hC hd hK N safe replies original
  have hLen : replies.length/2 = N := by simp only [replies,List.length_map,N]
  have hControl := rspOpaquePreparationTape_controlView S κ L bits C₀ d N modes
    (sourceFirstDecoder code) tape replies dummy hLen
  rw [hAt V x tr C₀ d κ L bits modes safe code hC hd hK]
  rw [RSPAttemptLog.attemptChecks_eq_of_controlView C₀ d modes.length hControl]

end QSampVerif.HNTest
