import Theorems.Lem_QSampVerif_RSPMarkedContinuationRecord
import Theorems.Lem_QSampVerif_RSPMarkedDefectPayload

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFiniteChoice

/-- A marked retained request exports either its own clipped decoded label
or the fresh reconstruction kept by the native reentry circuit. -/
def rspMarkedFinalLabelCode (policy : SourceSubstitution SourceDefectFamily) (oldLabel : Str) (newLabel : Qubits 9) : Str :=
  if markedReconstructsLabel policy then List.ofFn newLabel else markedDefectLabelCode oldLabel

theorem rspMarkedFinalLabelCode_read (policy : SourceSubstitution SourceDefectFamily) (oldLabel : Str)
    (newLabel : Qubits 9) (i : Fin 9) :
    (rspMarkedFinalLabelCode policy oldLabel newLabel).getD i.val false =
      if markedReconstructsLabel policy then newLabel i else markedDefectLabels oldLabel i := by
  unfold rspMarkedFinalLabelCode
  split
  · have hi : i.val < (List.ofFn newLabel).length := by simpa only [List.length_ofFn] using i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    simp only [List.getElem_ofFn, Fin.eta]
  · exact markedDefectLabelCode_read oldLabel i

structure RSPMarkedAttemptRecord (S : QFHEScheme) (κ L bits : ℕ) where
  coins : RSPAttemptCoins S κ L bits
  raw : Str × Str
  policy : SourceSubstitution SourceDefectFamily
  reconstructed : Qubits 9

def rspReplayMarkedAttempt {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) : RSPAttemptLog :=
  let request := rspAttemptRequest C₀ d modes log row.coins
  let decoded := match request with
    | .test _ => rspAttemptDecode decode request row.coins row.raw.1
    | .prepare _ => rspMarkedFinalLabelCode row.policy
        (rspMarkedFirstLabel decode request reference row.policy row.coins row.raw.1) row.reconstructed
  rspRecordAttempt modes.length log request decoded row.raw.2

def rspReplayMarkedAttempts {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (rows : List (RSPMarkedAttemptRecord S κ L bits)) : RSPAttemptLog :=
  rows.foldl (rspReplayMarkedAttempt decode C₀ d modes reference) log

theorem rspReplayMarkedAttempt_prepared {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits) (axes : Fin 9 → Axis)
    (hRequest : rspAttemptRequest C₀ d modes log row.coins = .prepare axes) (hRetained : log.retained.length < modes.length) :
    let old := rspMarkedFirstLabel decode (.prepare axes) reference row.policy row.coins row.raw.1
    let label := if markedReconstructsLabel row.policy then row.reconstructed else markedDefectLabels old
    (rspReplayMarkedAttempt decode C₀ d modes reference log row).retained =
      ⟨log.attempts, axes, label⟩ :: log.retained := by
  simp only [rspReplayMarkedAttempt, hRequest, rspRecordAttempt, hRetained, if_true]
  congr 2
  funext i
  have hRead := rspMarkedFinalLabelCode_read row.policy
    (rspMarkedFirstLabel decode (.prepare axes) reference row.policy row.coins row.raw.1) row.reconstructed i
  cases h : markedReconstructsLabel row.policy <;> simpa only [h, Bool.false_eq_true, if_false, if_true] using hRead

/-- The marked substitutions can change labels while preserving the
schedule, the test counters, and the requested axes of all retained slots. -/
def RSPAttemptLog.controlView (log : RSPAttemptLog) : ℕ × ℕ × ℕ × List (ℕ × (Fin 9 → Axis)) :=
  (log.attempts, log.tests, log.wins, log.retained.map (fun p => (p.attempt, p.axes)))

theorem rspReplayMarkedAttempt_controlView {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (marked plain : RSPAttemptLog) (hView : marked.controlView = plain.controlView)
    (row : RSPMarkedAttemptRecord S κ L bits) :
    (rspReplayMarkedAttempt decode C₀ d modes reference marked row).controlView =
      (rspReplayAttempt decode C₀ d modes plain row.coins row.raw).controlView := by
  have hAttempts : marked.attempts = plain.attempts := congrArg Prod.fst hView
  have hTests : marked.tests = plain.tests := congrArg (fun q => q.2.1) hView
  have hWins : marked.wins = plain.wins := congrArg (fun q => q.2.2.1) hView
  have hRetained : marked.retained.map (fun p => (p.attempt, p.axes)) = plain.retained.map (fun p => (p.attempt, p.axes)) :=
    congrArg (fun q => q.2.2.2) hView
  have hLength : marked.retained.length = plain.retained.length := by simpa only [List.length_map] using congrArg List.length hRetained
  have hRequest : rspAttemptRequest C₀ d modes marked row.coins = rspAttemptRequest C₀ d modes plain row.coins := by
    simp only [rspAttemptRequest, hLength]
  simp only [rspReplayMarkedAttempt, rspReplayAttempt, hRequest]
  cases h : rspAttemptRequest C₀ d modes plain row.coins with
  | test trial => simp only [rspRecordAttempt, RSPAttemptLog.controlView, hAttempts, hTests, hWins, hRetained]
  | prepare axes =>
    simp only [rspRecordAttempt, RSPAttemptLog.controlView, hAttempts, hTests, hWins, hLength]
    congr 1
    split <;> simp only [List.map_cons, hRetained]

theorem rspReplayMarkedAttempts_controlView {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (rows : List (RSPMarkedAttemptRecord S κ L bits)) (marked plain : RSPAttemptLog) (hView : marked.controlView = plain.controlView) :
    (rspReplayMarkedAttempts decode C₀ d modes reference marked rows).controlView =
      (rspReplayAttempts decode C₀ d modes plain (rows.map (fun row => (row.coins, row.raw)))).controlView := by
  induction rows generalizing marked plain with
  | nil => exact hView
  | cons row rows ih =>
    exact ih _ _ (rspReplayMarkedAttempt_controlView decode C₀ d modes reference marked plain hView row)

theorem rspReplayMarkedAttempts_checks {S : QFHEScheme} {κ L bits : ℕ}
    (decode : RSPFirstDecoder) (C₀ d : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (rows : List (RSPMarkedAttemptRecord S κ L bits)) :
    rspAttemptChecks C₀ d modes.length (rspReplayMarkedAttempts decode C₀ d modes reference .empty rows) =
      rspAttemptChecks C₀ d modes.length (rspReplayAttempts decode C₀ d modes .empty (rows.map (fun row => (row.coins, row.raw)))) := by
  have h := rspReplayMarkedAttempts_controlView decode C₀ d modes reference rows .empty .empty rfl
  have ht := congrArg (fun q => q.2.1) h
  have hw := congrArg (fun q => q.2.2.1) h
  have hk := congrArg (fun q => q.2.2.2.length) h
  simp only [RSPAttemptLog.controlView, List.length_map] at ht hw hk
  simp only [rspAttemptChecks, ht, hw, hk]

/-- The final label formatter reads the real private policy, the old
already-decrypted label, and the answer copied into protected history. -/
theorem rspMarkedFinalLabelCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily) (oldLabel : Str) (newLabel : Qubits 9),
        f (tup [rspMarkedPolicyWord prior d marked family, oldLabel, List.ofFn newLabel]) =
          rspMarkedFinalLabelCode (sourceSubstitution prior d marked family) oldLabel newLabel := by
  obtain ⟨policy, hPolicy, hp⟩ := rspMarkedPolicyFunction_polytime (fun p => unary (markedReconstructsLabel p).toNat)
  choose take hTake hRead using (fun j : Fin 2 => tupField_polytime j)
  let fOld := markedDefectLabelCode ∘ take 0
  let choices : Fin 2 → Str → Str := ![fOld, take 1]
  obtain ⟨choose, hChoose, hc⟩ := finiteProgramChoice_polytime choices (by
    intro i
    fin_cases i
    · exact markedDefectLabelCode_polytime.comp (hTake 0)
    · exact hTake 1)
  choose field hField hf using (fun j : Fin 3 => tupField_polytime j)
  let term (w : Str) := tup [policy (field 0 w), tup [field 1 w, field 2 w]]
  have hTerm : PolyTimeComputable term := (hPolicy.comp (hField 0)).tup2 ((hField 1).tup2 (hField 2))
  refine ⟨choose ∘ term, hChoose.comp hTerm, ?_⟩
  intro prior d marked family oldLabel newLabel
  let control := rspMarkedPolicyWord prior d marked family
  let w := tup [control, oldLabel, List.ofFn newLabel]
  have hFieldRead (i : Fin 3) : field i w = (![control, oldLabel, List.ofFn newLabel] : Fin 3 → Str) i := hf i ![control, oldLabel, List.ofFn newLabel]
  change choose (term w) = _
  simp only [term, hFieldRead]
  change choose (tup [policy control, tup [oldLabel, List.ofFn newLabel]]) = _
  rw [hp prior d marked family]
  cases h : markedReconstructsLabel (sourceSubstitution prior d marked family)
  · rw [show unary false.toNat = unary (0 : Fin 2).val from rfl, hc]
    simp only [rspMarkedFinalLabelCode, h, Bool.false_eq_true, if_false]
    exact congrArg markedDefectLabelCode (hRead 0 ![oldLabel, List.ofFn newLabel])
  · rw [show unary true.toNat = unary (1 : Fin 2).val from rfl, hc]
    simp only [rspMarkedFinalLabelCode, h, if_true]
    exact hRead 1 ![oldLabel, List.ofFn newLabel]

private theorem rspMarkedFinalLabelWithDecoder_polytime (old : Str → Str) (hOld : PolyTimeComputable old) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (prior d : ℕ) (marked : Bool) (family : Option SourceDefectFamily) (input : Str) (replacement : Qubits 9),
        f (tup [rspMarkedPolicyWord prior d marked family, input, List.ofFn replacement]) =
          rspMarkedFinalLabelCode (sourceSubstitution prior d marked family) (old input) replacement := by
  obtain ⟨finish, hFinish, hh⟩ := rspMarkedFinalLabelCode_polytime
  choose field hField hf using (fun j : Fin 3 => tupField_polytime j)
  let components : List (Str → Str) := [field 0, old ∘ field 1, field 2]
  let unpack (w : Str) := tup (components.map fun g => g w)
  have hUnpack : PolyTimeComputable unpack := by
    apply UnaryTupleArithmetic.tuple_polytime
    intro g h
    simp only [components, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hField 0
    · exact hOld.comp (hField 1)
    · exact hField 2
  refine ⟨finish ∘ unpack, hFinish.comp hUnpack, ?_⟩
  intro prior d marked family input replacement
  let control := rspMarkedPolicyWord prior d marked family
  let w := tup [control, input, List.ofFn replacement]
  have hRead (j : Fin 3) : field j w = (![control, input, List.ofFn replacement] : Fin 3 → Str) j :=
    hf j ![control, input, List.ofFn replacement]
  have hPack : unpack w = tup [control, old input, List.ofFn replacement] := by
    simp only [unpack, components, List.map_cons, List.map_nil, Function.comp_apply, hRead]
    rfl
  change finish (unpack w) = _
  rw [hPack]
  exact hh prior d marked family (old input) replacement

/-- Decode the original protected old report using the key and ciphertext
actually sent, then read either that label or the reconstructed label. -/
theorem rspMarkedIndexedFinalLabel_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (replacement : Qubits 9),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let policy := sourceSubstitution prior d marked family
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let request := rspIndexedRequest C₀ d modes coins i
        let input := tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]
        let old := rspMarkedFirstLabel (sourceFirstDecoder code) request reference policy (coins i) raw
        f (tup [rspMarkedPolicyWord prior d marked family, input, List.ofFn replacement]) =
          rspMarkedFinalLabelCode policy old replacement := by
  obtain ⟨old, hOld, ho⟩ := rspMarkedIndexedFirstLabel_polytime hS reference
  obtain ⟨finish, hFinish, hf⟩ := rspMarkedFinalLabelWithDecoder_polytime old hOld
  refine ⟨finish, hFinish, ?_⟩
  intro C₀ d κ L bits i prior modes tape code raw marked family replacement hC hd hK policy coins request input oldLabel
  have hOldLabel : old input = oldLabel := ho C₀ d κ L bits i modes tape code raw policy hC hd hK
  exact (hf prior d marked family input replacement).trans
    (congrArg (fun label => rspMarkedFinalLabelCode policy label replacement) hOldLabel)

end QSampVerif.HNTest
