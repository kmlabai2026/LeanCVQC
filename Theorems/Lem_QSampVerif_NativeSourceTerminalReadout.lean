import Theorems.Lem_QSampVerif_NativeSourceLoggedCall
import Theorems.Lem_QSampVerif_NativeSourceProtectedLog
import Theorems.Lem_QSampVerif_ProtocolFixedBellRequest
import Theorems.Lem_QSampVerif_RSPSourceSetupSeparation
import Theorems.Lem_QSampVerif_RSPSourceOpaqueCounter

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Classical

/-- The terminal sees exactly the original labelled slot at every
index, and its list has the complete attempt length. -/
theorem nativeSourceTapeHistoryPrefix_label {tape N : ℕ} {width : Fin N → ℕ}
    (dst : ∀ i, Fin (width i) ↪ Fin tape) (entry : ∀ i, Qubits (width i) → Qubits 9)
    (a : Qubits tape) :
    let labels := nativeSourceTapeHistoryPrefix dst entry N a
    labels.length = N ∧ ∀ j, labels.getD j (fun _ => false) =
      if h : j < N then entry ⟨j,h⟩ (a ∘ dst ⟨j,h⟩) else fun _ => false := by
  intro labels
  have hList : labels = (List.finRange N).map (fun i => entry i (a ∘ dst i)) := by
    change nativeSourceTapeHistoryPrefix dst entry N a = _
    rw [nativeSourceTapeHistoryPrefix,List.take_of_length_le (by simp)]
  have hLength : labels.length = N := by rw [hList,List.length_map,List.length_finRange]
  refine ⟨hLength,fun j => ?_⟩
  by_cases hj : j < N
  · have hFit : j < labels.length := hLength ▸ hj
    rw [dif_pos hj,List.getD_eq_getElem _ _ hFit]
    have q := nativeSourceTapeHistoryPrefix_get dst entry a ⟨j,hj⟩
    rw [List.getElem?_eq_getElem hFit,Option.getD_some] at q
    exact q
  · rw [dif_neg hj,List.getD_eq_default _ _ (by rw [hLength]; omega)]

/-- Reading the protected tape rows and reading their chronological
label list give the same source score and retained labels. -/
theorem nativeSourceTapeHistoryPrefix_protectedLog {tape N : ℕ} {width : Fin N → ℕ}
    (K : ℕ) (request : ℕ → RSPAttemptRequest)
    (dst : ∀ i, Fin (width i) ↪ Fin tape) (entry : ∀ i, Qubits (width i) → Qubits 9) (a : Qubits tape) :
    let labels := nativeSourceTapeHistoryPrefix dst entry N a
    nativeSourceProtectedLog K labels.length request (fun j => labels.getD j (fun _ => false)) =
      nativeSourceProtectedLog K N request
        (fun j => if h : j < N then entry ⟨j,h⟩ (a ∘ dst ⟨j,h⟩) else fun _ => false) := by
  intro labels
  obtain ⟨hLength,hEntry⟩ := nativeSourceTapeHistoryPrefix_label dst entry a
  rw [hLength,show (fun j => labels.getD j (fun _ => false)) =
    (fun j => if h : j < N then entry ⟨j,h⟩ (a ∘ dst ⟨j,h⟩) else fun _ => false) from funext hEntry]

/-- The protected log only reads ports belonging to actual attempt
positions. A fixed fallback port may totalize the physical addresses. -/
theorem nativeSourceTapeHistoryPrefix_placedLog {tape N : ℕ} {width : Fin N → ℕ}
    (K : ℕ) (request : ℕ → RSPAttemptRequest) (slot : ∀ i, Fin (width i) ↪ Fin tape)
    (ports : ∀ i, Fin 9 → Fin (width i)) (label : ℕ → Fin 9 → Fin tape)
    (hLabel : ∀ i : Fin N, ∀ j, label i.val j = slot i (ports i j)) (record : Qubits tape) :
    let entry (i : Fin N) (a : Qubits (width i)) := a ∘ ports i
    let labels := nativeSourceTapeHistoryPrefix slot entry N record
    nativeSourceProtectedLog K labels.length request (fun j => labels.getD j (fun _ => false)) =
      nativeSourceProtectedLog K N request (fun i j => record (label i j)) := by
  intro entry labels
  refine (nativeSourceTapeHistoryPrefix_protectedLog K request slot entry record).trans ?_
  apply nativeSourceProtectedLog_congr
  intro i hi
  rw [dif_pos hi]
  funext j
  exact congrArg record (hLabel ⟨i,hi⟩ j).symm

/-- The original Bell message is fixed by the original setup before
the selected key and ciphertext are chosen. -/
theorem rspFixedBellRequest_sections {S : QFHEScheme} {κ L bits N : ℕ} (C₀ K d side : ℕ)
    (setup : Fin N → RSPAttemptSetupCoins bits) (left right : Fin N → RSPAttemptCipherCoins S κ L) :
    rspFixedBellRequest C₀ K d side N (rspSourceSectionCoins setup left) =
      rspFixedBellRequest C₀ K d side N (rspSourceSectionCoins setup right) := by
  unfold rspFixedBellRequest
  rw [rspIndexedChoice_sections C₀ K d setup left right]

/-- Replacing retained preparation labels in a realizable log keeps
the fixed original Bell question. -/
theorem rspFixedBellRequest_opaque {S : QFHEScheme} {κ L bits : ℕ} (C₀ K d side N : ℕ)
    (coins dummy : ℕ → RSPAttemptCoins S κ L bits) :
    rspFixedBellRequest C₀ K d side N (rspOpaquePreparationCoins C₀ K d coins dummy) =
      rspFixedBellRequest C₀ K d side N coins := by
  unfold rspFixedBellRequest
  rw [rspOpaquePreparationCoins_choice C₀ K d coins dummy]

/-- The protected log gives the same Bell question as the independent
source setup, for every raw reply and every replacement label. -/
theorem nativeSourceProtectedLog_fixedBell {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d side N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9) :
    rspVerifierTagMessage side
      (nativeSourceProtectedLog modes.length N (rspIndexedRequest C₀ d modes coins) label) =
      rspFixedBellRequest C₀ modes.length d side N coins := by
  have hChoice : sourceRequestPrepares (rspIndexedRequest C₀ d modes coins) =
      rspIndexedChoice C₀ modes.length d coins := by
    funext i
    unfold sourceRequestPrepares rspIndexedRequest rspAttemptRequestAtCount rspIndexedChoice
    by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
    · rw [if_pos h]
      exact h.symm
    · rw [if_neg h]
      exact Bool.eq_false_of_not_eq_true h |>.symm
  simp only [rspVerifierTagMessage,nativeSourceProtectedLog,List.reverse_reverse,List.map_map,rspFixedBellRequest,hChoice]
  rfl

/-- The physical test vote on the original two raw replies equals
the vote in the verifier's clipped source log. -/
theorem nativeSourceIndexedWin_clip {S : QFHEScheme} {κ L bits packetSize data gates reports cap : ℕ}
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str)
    (i : ℕ) :
    rspIndexedWin (sourceFirstDecoder sourceCircuit.code) C₀ d modes coins
      (fun j => ((raw j).1.take cap,(raw j).2.take cap)) i =
      rspIndexedWin (sourceFirstDecoder sourceCircuit.code) C₀ d modes coins raw i := by
  have hFit := rspIndexedRequest_report_fit hPackets hCap hNine C₀ d modes coins i
  dsimp only at hFit
  cases hReq : rspIndexedRequest C₀ d modes coins i with
  | prepare axes => simp only [rspIndexedWin,hReq]
  | test trial =>
    simp only [rspIndexedWin,hReq]
    let q := RSPAttemptRequest.test trial
    have hFirstFit := hFit.1
    rw [hReq] at hFirstFit
    have hSecondFit := hFit.2
    rw [hReq] at hSecondFit
    have hFirst : rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) q (coins i) ((raw i).1.take cap) =
        rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) q (coins i) (raw i).1 :=
      sourceFirstDecoder_take cap (S.gen κ L (List.ofFn (coins i).keygen)).1 sourceCircuit.code
        (q.first.fixedCode (Question.frameWidth 9)) (rspAttemptFirstPacket q (coins i)) _ hFirstFit
    rw [hFirst,Trial.acceptsReport_second_take trial cap _ _ hSecondFit]

end QSampVerif.HNTest.NativeLabel
