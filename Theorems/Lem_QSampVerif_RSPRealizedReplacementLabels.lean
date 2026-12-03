import Theorems.Lem_QSampVerif_RSPSourceOpaqueCounter
import Theorems.Lem_QSampVerif_RSPPreparedSourceAdvice
import Theorems.Lem_QSampVerif_ProtocolGroupedSourceEffect

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeMeasurement
open scoped Classical

/-- The continuation admits a realized history with arbitrary physically
reconstructed labels, while keeping the actual positions, axes, score,
and all later private randomness. -/
def rspRestoredLabels (log : RSPAttemptLog) (label : ℕ → Qubits 9) : RSPAttemptLog :=
  {log with retained := log.retained.map (fun r => {r with label := label r.attempt})}

private def chosenCoins {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (request : ℕ → RSPAttemptRequest)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9) (i : ℕ) : RSPAttemptCoins S κ L bits :=
  match request i with
  | .test _ => coins i
  | .prepare axes => {coins i with keygen := A.keygen axes (label i), encrypt := A.encrypt axes (label i)}

private def chosenReply {S : QFHEScheme} {κ L cap : ℕ} (A : RSPPreparedSourceAdvice S κ L cap)
    (request : ℕ → RSPAttemptRequest) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) (i : ℕ) : Str × Str :=
  match request i with
  | .test _ => raw i
  | .prepare axes => (A.report axes (label i),(raw i).2)

private theorem chosenCoins_eq_opaque {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9) :
    let new := chosenCoins A (rspIndexedRequest C₀ d modes coins) coins label
    new = rspOpaquePreparationCoins C₀ modes.length d coins new := by
  intro new
  funext i
  unfold rspOpaquePreparationCoins
  change new i = if rspChoosePreparation C₀ modes.length d (coins i).keep then
      {coins i with keygen := (new i).keygen, encrypt := (new i).encrypt} else coins i
  unfold new chosenCoins rspIndexedRequest rspAttemptRequestAtCount
  by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem rspIndexedLog_realized_reconstruction {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) :
    let decode := sourceFirstDecoder sourceCircuit.code
    let request := rspIndexedRequest C₀ d modes coins
    let new := chosenCoins A request coins label
    let fresh := chosenReply A request raw label
    rspIndexedLog decode C₀ d modes new fresh N = rspRestoredLabels (rspIndexedLog decode C₀ d modes coins raw N) label := by
  intro decode request new fresh
  have hOpaque : new = rspOpaquePreparationCoins C₀ modes.length d coins new := chosenCoins_eq_opaque A C₀ d modes coins label
  have hC : rspIndexedChoice C₀ modes.length d new = rspIndexedChoice C₀ modes.length d coins :=
    (congrArg (rspIndexedChoice C₀ modes.length d) hOpaque).trans (rspOpaquePreparationCoins_choice C₀ modes.length d coins new)
  have hR (i : ℕ) : rspIndexedRequest C₀ d modes new i = request i :=
    (congrArg (fun qs => rspIndexedRequest C₀ d modes qs i) hOpaque).trans (rspOpaquePreparationCoins_request C₀ d modes coins new i)
  have hWin (i : ℕ) : rspIndexedWin decode C₀ d modes new fresh i = rspIndexedWin decode C₀ d modes coins raw i := by
    unfold rspIndexedWin
    rw [hR]
    cases hi : request i with
    | test trial =>
      have hc : new i = coins i := by unfold new chosenCoins; rw [hi]
      have hr : fresh i = raw i := by unfold fresh chosenReply; rw [hi]
      rw [hc,hr,show rspIndexedRequest C₀ d modes coins i = .test trial from hi]
    | prepare a => rw [show rspIndexedRequest C₀ d modes coins i = .prepare a from hi]
  let kept := rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length N
  have hRet (i : ℕ) (hi : i ∈ kept) :
      rspIndexedRetained decode C₀ d modes new fresh i =
        {rspIndexedRetained decode C₀ d modes coins raw i with label := label i} := by
    have hk := (List.mem_filter.mp (List.mem_of_mem_take hi)).2
    have hPrep : ∃ axes, request i = .prepare axes := by
      unfold request rspIndexedRequest rspAttemptRequestAtCount
      change rspChoosePreparation C₀ modes.length d (coins i).keep = true at hk
      rw [hk,if_pos rfl]
      exact ⟨_,rfl⟩
    obtain ⟨axes,hPrep⟩ := hPrep
    have hc : new i = {coins i with keygen := A.keygen axes (label i), encrypt := A.encrypt axes (label i)} := by
      unfold new chosenCoins
      rw [hPrep]
    have hr : fresh i = (A.report axes (label i),(raw i).2) := by unfold fresh chosenReply; rw [hPrep]
    have hDec : rspAttemptDecode decode (.prepare axes) (new i) (fresh i).1 = List.ofFn (label i) := by
      rw [hc,hr]
      exact A.decoded axes (label i)
    unfold rspIndexedRetained
    rw [hR,hPrep,show rspIndexedRequest C₀ d modes coins i = .prepare axes from hPrep]
    dsimp only
    rw [hDec]
    congr 1
    funext j
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  unfold rspRestoredLabels rspIndexedLog
  dsimp only
  rw [hC,show rspIndexedWin decode C₀ d modes new fresh = rspIndexedWin decode C₀ d modes coins raw from funext hWin,
    List.map_reverse,List.map_map]
  congr 1
  apply congrArg List.reverse
  apply List.map_congr_left
  intro i hi
  exact hRet i hi

private theorem rspIndexedLog_congr_prefix {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins chosen : ℕ → RSPAttemptCoins S κ L bits) (raw fresh : ℕ → Str × Str)
    (hc : ∀ i < N, coins i = chosen i) (hr : ∀ i < N, raw i = fresh i) :
    rspIndexedLog decode C₀ d modes coins raw N = rspIndexedLog decode C₀ d modes chosen fresh N := by
  induction N with
  | zero => simp [rspIndexedLog,rspKeptIndices]
  | succ N ih =>
    rw [rspIndexedLog_succ,rspIndexedLog_succ,ih (fun i hi => hc i (by omega)) (fun i hi => hr i (by omega)),
      hc N (by omega),hr N (by omega)]

private theorem rawReplyPairs {I : Type} (rows : List I) (raw : I → Str × Str) :
    rspCompletedReplies (rows.flatMap (fun i => [(raw i).1,(raw i).2])) = rows.map raw := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,rspCompletedReplies,ih,List.map_cons]

/-- Every reconstructed label history is realized in the original
verifier's raw transcript format. Its test reports and secret keys are
retained, while independent table entries realize the kept labels. -/
theorem rspReconstructedLog_realized {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) (later : Str)
    (hCap : ∀ i < N, (raw i).1.length ≤ cap ∧ (raw i).2.length ≤ cap) :
    ∃ tape : Str, ∃ tr : Transcript,
      tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ tr.length = 2*N ∧
      rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape
          (tr.map (fun row => row.2.take cap)) =
        rspRestoredLabels (rspIndexedLog (sourceFirstDecoder sourceCircuit.code) C₀ d modes coins raw N) label := by
  let request := rspIndexedRequest C₀ d modes coins
  let replacement := chosenCoins A request coins label
  let new := chosenReply A request raw label
  let rows := List.finRange N
  let pre := (List.ofFn (fun i : Fin N => replacement i.val)).flatMap RSPAttemptCoins.rawWord
  let tape := pre++later
  let tr := rows.flatMap (fun i => [(([] : Str),(new i.val).1),([],(new i.val).2)])
  have hPre : pre.length = N*rspAttemptCoinWidth S κ L bits := by simp only [pre,rspAttemptCoins_rawWords_length,List.length_ofFn]
  have hRead (i : ℕ) (hi : i < N) : rspAttemptCoinsAt S κ L bits i tape = replacement i := by
    let cs := List.ofFn (fun j : Fin N => replacement j.val)
    let j : Fin cs.length := ⟨i,by simpa only [cs,List.length_ofFn] using hi⟩
    exact (rspAttemptCoinsAt_rawWords cs later j).trans (List.getElem_ofFn ..)
  have hLenRow (rs : List (Fin N)) : (rs.flatMap (fun i => [(([] : Str),(new i.val).1),([],(new i.val).2)])).length = 2*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  have hLen : tr.length = 2*N := (hLenRow rows).trans (congrArg (2*·) (List.length_finRange (n := N)))
  have hNew (i : Fin N) : (new i.val).1.length ≤ cap ∧ (new i.val).2.length ≤ cap := by
    have hi := hCap i.val i.isLt
    unfold new chosenReply
    cases h : request i.val with
    | test _ => exact hi
    | prepare axes => exact ⟨A.bounded axes (label i.val),hi.2⟩
  have hRaw : tr.map (fun row => row.2.take cap) = rows.flatMap (fun i => [(new i.val).1,(new i.val).2]) := by
    simp only [tr,List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    simp only [List.map_cons,List.map_nil,List.take_of_length_le (hNew i).1,List.take_of_length_le (hNew i).2]
  have hDecode := rspIndexedLog_realized_reconstruction A C₀ d N modes coins raw label
  refine ⟨tape,tr,?_,hLen,?_⟩
  · change (pre++later).drop (N*rspAttemptCoinWidth S κ L bits) = later
    calc
      _ = (pre++later).drop pre.length := congrArg (fun n => (pre++later).drop n) hPre.symm
      _ = _ := List.drop_left
  rw [rspVerifierPrefixLog_eq_indexed,show (tr.map (fun row => row.2.take cap)).length/2 = N by simp only [List.length_map,hLen]; omega]
  rw [hRaw,rawReplyPairs rows (fun i => new i.val)]
  refine (rspIndexedLog_congr_prefix C₀ d N modes (sourceFirstDecoder sourceCircuit.code)
    (fun j => rspAttemptCoinsAt S κ L bits j tape) replacement _ new hRead ?_).trans hDecode
  intro i hi
  change (rows.map (fun j => new j.val)).getD i ([],[]) = new i
  have hi' : i < (rows.map (fun j => new j.val)).length := by simpa only [rows,List.length_map,List.length_finRange] using hi
  rw [List.getD_eq_getElem _ _ hi',List.getElem_map]
  change new (getElem (List.finRange N) i (by simpa only [List.length_finRange] using hi)).val = new i
  rw [List.getElem_finRange]
  rfl

/-- The exact grouped continuation recognises every reconstructed
label branch in the original verifier's clock and tape format. -/
theorem protocolReconstructedSourceLog_realized {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let original := rspIndexedLog (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins raw N
    (∀ i < N, (raw i).1.length ≤ cap ∧ (raw i).2.length ≤ cap) →
    ∃ w, ProtocolSourceLogRealized S p cap later (rspRestoredLabels original label) w := by
  intro N original hCap
  obtain ⟨tape,tr,hTape,hTr,hLog⟩ := rspReconstructedLog_realized A p.calibration p.defect N p.modes
    coins raw label later hCap
  refine ⟨(tape,tr),hTr,hTape,?_⟩
  change rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
    tape (tr.map (fun row => row.2.take cap)) = rspRestoredLabels
      (rspIndexedLog (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins raw N) label
  rw [hCode]
  exact hLog

/-- Appending the actual Bell reply to a realizing source history tests
exactly the score and reconstructed-label parities of its grouped log. -/
theorem rspVerifierAccepted_append_completedBell (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (bell : Str) :
    let N := rspAttemptCount C₀ modes.length d
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    raw.length = 2*N →
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw++[bell]) =
      (rspAttemptChecks C₀ d modes.length log && rspTagReplyAccepted r log bell) := by
  intro N log hLen
  have hTake : (raw++[bell]).take (2*N) = raw := by rw [← hLen,List.take_append_length]
  have hBell : (raw++[bell]).getD (2*N) [] = bell := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hRows : (raw++[bell]).length = 2*N+1 := by simp only [List.length_append,hLen,List.length_singleton]
  unfold rspVerifierAccepted
  change (decide ((raw++[bell]).length = 2*N+1) &&
    rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N))) &&
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N)))
      ((raw++[bell]).getD (2*N) [])) = _
  simp only [hRows,decide_true,Bool.true_and,hTake,hBell]
  rfl

end QSampVerif.HNTest
