import Theorems.Lem_QSampVerif_ProtocolTargetViewCallbacks
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledReplay

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1850000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

/-- The logical replay completes an instruction only after all of its
native reads. All terminal commands see the same final live table. -/
def targetCompletedLogicalGates (lam : ℕ) (C : TargetCircuit) (relative : ℕ) : ℕ :=
  match (targetReadRounds lam C)[relative]? with
  | some (.hadamard i) | some (.ccz i _) => i
  | _ => (compiledTargetWord lam C).length

theorem targetCompletedLogicalGates_le (lam : ℕ) (C : TargetCircuit) (relative : ℕ) :
    targetCompletedLogicalGates lam C relative ≤ (compiledTargetWord lam C).length := by
  unfold targetCompletedLogicalGates
  cases h : (targetReadRounds lam C)[relative]? with
  | none => exact le_rfl
  | some t =>
    have ht : t ∈ targetReadRounds lam C := List.mem_of_getElem? h
    have hGate := targetReadRounds_gateIndex_lt lam C t ht
    cases t with
    | hadamard i => exact hGate.le
    | ccz i j => exact hGate.le
    | terminalZ j => exact le_rfl

private theorem constantWord_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Recover the exact completed logical gate count from the same
chronological target descriptor used by public command dispatch. -/
theorem targetCompletedLogicalGates_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C rel, f (tup [commonInput lam C,unary rel]) = unary (targetCompletedLogicalGates lam C rel) := by
  obtain ⟨round,hRound,hr⟩ := targetReadRoundAt_polytime
  obtain ⟨count,hCount,hc⟩ := targetReadRoundCount_polytime
  obtain ⟨compile,hCompile,hw⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨under,hUnder,hu⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose code hCode hG using (fun j : Fin 3 => tupField_polytime j)
  let total (w : Str) := unary (tags (compile (pair 0 w))).length
  have hTotal : PolyTimeComputable total := unaryLength_polytime.comp (hTags.comp (hCompile.comp (hPair 0)))
  let outerIndex (w : Str) := under (tup [pair 1 w,count (pair 0 w)])
  have hOuterIndex : PolyTimeComputable outerIndex := hUnder.comp ((hPair 1).tup2 (hCount.comp (hPair 0)))
  obtain ⟨beforeZ,hBeforeZ,hbz⟩ := ifLt (argument (0 : Fin 1)) (constant 2) (constant 1) (constant 0)
  let nonterminal := beforeZ ∘ selfDelim ∘ code 0 ∘ round
  have hNonterminal : PolyTimeComputable nonterminal := hBeforeZ.comp
    (StringTransducers.selfDelim_polytime.comp ((hCode 0).comp hRound))
  let ordinal := code 1 ∘ round
  have hOrdinal : PolyTimeComputable ordinal := (hCode 1).comp hRound
  let relative (w : Str) := lookup (tup [nonterminal w,tup [total w,ordinal w]])
  have hRelative : PolyTimeComputable relative := hLookup.comp (hNonterminal.tup2 (hTotal.tup2 hOrdinal))
  refine ⟨fun w => lookup (tup [outerIndex w,tup [total w,relative w]]),
    hLookup.comp (hOuterIndex.tup2 (hTotal.tup2 hRelative)),?_⟩
  intro lam C rel
  let x := commonInput lam C
  let w := tup [x,unary rel]
  let rounds := targetReadRounds lam C
  let n := (compiledTargetWord lam C).length
  have hX : pair 0 w = x := hP 0 ![x,unary rel]
  have hR : pair 1 w = unary rel := hP 1 ![x,unary rel]
  have hTotal' : total w = unary n := by
    change unary (tags (compile (pair 0 w))).length = _
    rw [hX,show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hw lam C,ht,List.length_map]
  have hIndex : outerIndex w = unary (if rel < rounds.length then 1 else 0) := by
    change under (tup [pair 1 w,count (pair 0 w)]) = _
    rw [hX,hR,show count x = unary rounds.length from hc lam C]
    exact hu ![rel,rounds.length]
  change lookup (tup [outerIndex w,tup [total w,relative w]]) = _
  rw [hIndex,hTotal']
  by_cases h : rel < rounds.length
  · rw [if_pos h,hl _ 1 (by simp)]
    have hSelected : round w = rounds[rel].code := hr lam C ⟨rel,h⟩
    have hOne (tag num stage : ℕ) (hEq : round w = tup [unary tag,unary num,unary stage]) :
        relative w = if tag < 2 then unary num else unary n := by
      have hn : nonterminal w = unary (if tag < 2 then 1 else 0) := by
        change beforeZ (selfDelim (code 0 (round w))) = _
        rw [hEq,show code 0 (tup [unary tag,unary num,unary stage]) = unary tag from hG 0 ![unary tag,unary num,unary stage]]
        by_cases hp : tag < 2 <;> simpa [UnaryTupleArithmetic.input,tup,hp] using hbz ![tag]
      have ho : ordinal w = unary num := (congrArg (code 1) hEq).trans (hG 1 ![unary tag,unary num,unary stage])
      change lookup (tup [nonterminal w,tup [total w,ordinal w]]) = _
      rw [hn,hTotal',ho]
      by_cases hp : tag < 2
      · rw [if_pos hp,if_pos hp,hl _ 1 (by simp)]
        rfl
      · rw [if_neg hp,if_neg hp,hl _ 0 (by simp)]
        rfl
    unfold targetCompletedLogicalGates
    change relative w = unary (match rounds[rel]? with
      | some (.hadamard i) | some (.ccz i _) => i
      | _ => n)
    rw [List.getElem?_eq_getElem h]
    cases hRoundAt : rounds[rel] with
    | hadamard i =>
      rw [hRoundAt] at hSelected
      exact hOne 0 i 0 hSelected
    | ccz i s =>
      rw [hRoundAt] at hSelected
      exact hOne 1 i s.val hSelected
    | terminalZ i =>
      rw [hRoundAt] at hSelected
      exact hOne 2 i 0 hSelected
  · rw [if_neg h,hl _ 0 (by simp)]
    unfold targetCompletedLogicalGates
    change unary n = unary (match rounds[rel]? with
      | some (.hadamard i) | some (.ccz i _) => i
      | _ => n)
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Replay complete logical gate feedback directly from the original
view and its actual accepted-prefix clock. Callbacks see the same
provided replay context, with the literal gate index recorded. -/
theorem targetLiveReplayFromView_polytime {start capacity : Str → ℕ} {initial context : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x))) (hCapacity : PolyTimeComputable (fun w => unary (capacity w)))
    (hInitial : PolyTimeComputable initial) (hContext : PolyTimeComputable context)
    {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let completed := targetCompletedLogicalGates lam C (tr.length-start x)
        let instructions := targetLiveCompiledInstructions lam C completed (context view)
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (initial view)))).length ≤ capacity view) →
        f view = encOpt (instructions.foldl (targetLiveAdvance advance) (some (initial view))) := by
  obtain ⟨complete,hComplete,hc⟩ := targetCompletedLogicalGates_polytime
  obtain ⟨replay,hReplay,hr⟩ := targetLiveReplayFromCompiled_polytime hStep
  obtain ⟨rawCount,hRawCount,hl⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨common,hCommon,hCommonAt⟩ := tupField_polytime (0 : Fin 3)
  let rel (w : Str) := subtract (tup [rawCount w,unary (start (common w))])
  have hRel : PolyTimeComputable rel := hSubtract.comp (hRawCount.tup2 (hStart.comp hCommon))
  let done (w : Str) := complete (tup [common w,rel w])
  have hDone : PolyTimeComputable done := hComplete.comp (hCommon.tup2 hRel)
  let fields := [common,done,(fun w => unary (capacity w)),initial,context]
  refine ⟨fun w => replay (tup (fields.map fun f => f w)),hReplay.comp (tuple_polytime fields ?_),?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hCommon
    · exact hDone
    · exact hCapacity
    · exact hInitial
    · exact hContext
  intro V lam C tape tr x view completed instructions hCap
  let clipped := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hX : common view = x := hCommonAt ![x,tape,clipped]
  have hRel' : rel view = unary (tr.length-start x) := by
    change subtract (tup [rawCount view,unary (start (common view))]) = _
    rw [hX,show rawCount view = unary tr.length from hl V x tape tr]
    exact hs ![tr.length,start x]
  have hDone' : done view = unary completed := by
    change complete (tup [common view,rel view]) = _
    rw [hX,hRel']
    exact hc lam C _
  change replay (tup [common view,done view,unary (capacity view),initial view,context view]) = _
  rw [hX,hDone']
  exact hr lam C completed (capacity view) (initial view) (context view)
    (targetCompletedLogicalGates_le lam C (tr.length-start x)) hCap

/-- Every logical instruction counted as complete has finished all of
its original native reads by the given relative transcript position. -/
theorem targetCompletedLogicalGates_window (lam : ℕ) (C : TargetCircuit) (relative : ℕ) :
    targetReadGateStart lam C (targetCompletedLogicalGates lam C relative) ≤ relative := by
  by_cases h : relative < (targetReadRounds lam C).length
  · let r : Fin (targetReadRounds lam C).length := ⟨relative,h⟩
    obtain ⟨i,q,hGate,hr,hDesc⟩ | ⟨i,a,b,c,s,hGate,hr,hDesc⟩ | ⟨out,hr,hDesc⟩ :=
      targetReadRound_cases_at lam C r
    · unfold targetCompletedLogicalGates
      rw [List.getElem?_eq_getElem h,show (targetReadRounds lam C)[relative] = .hadamard i.val from hDesc]
      exact hr.ge
    · unfold targetCompletedLogicalGates
      rw [List.getElem?_eq_getElem h,show (targetReadRounds lam C)[relative] = .ccz i.val s from hDesc]
      exact (Nat.le_add_right ..).trans hr.ge
    · unfold targetCompletedLogicalGates
      rw [List.getElem?_eq_getElem h,show (targetReadRounds lam C)[relative] = .terminalZ out.val from hDesc]
      exact (Nat.le_add_right ..).trans hr.ge
  · unfold targetCompletedLogicalGates
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    change targetReadGateStart lam C (compiledTargetWord lam C).length ≤ relative
    have hLength := targetReadRounds_length_eq lam C
    omega

theorem targetCompletedLogicalGates_after (lam : ℕ) (C : TargetCircuit) (relative : ℕ)
    (h : (targetReadRounds lam C).length ≤ relative) :
    targetCompletedLogicalGates lam C relative = (compiledTargetWord lam C).length := by
  unfold targetCompletedLogicalGates
  rw [List.getElem?_eq_none h]

theorem targetReadWindow_complete (lam : ℕ) (C : TargetCircuit) (relative : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (h : i.val < targetCompletedLogicalGates lam C relative) :
    targetReadGateStart lam C i.val+
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length ≤ relative := by
  rw [← targetReadGateStart_succ lam C i]
  exact (targetReadGateStart_mono lam C h).trans (targetCompletedLogicalGates_window lam C relative)

end QSampVerif
