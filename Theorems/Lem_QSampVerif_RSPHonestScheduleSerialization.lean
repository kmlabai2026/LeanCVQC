import Theorems.Lem_QSampVerif_RSPHonestSchedule

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer
open BoundedStackExecution UnaryTupleArithmetic Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Supply the source prover once, along with the public tag geometry and
unary attempt count. The serialization expands the two source rounds per bank. -/
def HonestRSPSchedule.serializationInput {r : ℕ} (d : HonestRSPSchedule r) : Str :=
  tup [d.tag.serializationInput, unary d.attempts, unary d.tag.stride, d.attempt.encode]

private def sourceHeader {r : ℕ} (d : HonestRSPSchedule r) : Str :=
  tup [unary (d.tag.pipeline.compilerWidth A), unary d.tag.stride, d.attempt.encode]

private theorem sourceRow_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ r (d : HonestRSPSchedule r) (i : Fin d.attempts),
      f (tup [sourceHeader A d, unary i.val]) = tup (d.attempt.steps.map fun s =>
        roundCode (relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) s)) := by
  obtain ⟨head, hHead, hh⟩ := HonestSourceEval.tupField_polytime (0 : Fin 2)
  obtain ⟨index, hIndex, hi⟩ := HonestSourceEval.tupField_polytime (1 : Fin 2)
  choose field hField hf using (fun j : Fin 3 => HonestSourceEval.tupField_polytime j)
  have hNumber : HasProgram (fun x : Fin 3 → ℕ => x 0 + x 1 * x 2) := add (argument 0) (mul (argument 1) (argument 2))
  obtain ⟨number, hNumber, hn⟩ := hNumber
  obtain ⟨share, hShare, hs⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨offset, hOffset, ho⟩ := offsetRoundCode_polytime
  obtain ⟨compile, hCompile, hc⟩ := StackMachineComposition.TupleMap.map_polytime
    (StringTransducers.selfDelim_polytime.comp hOffset)
  let digits := fun w => tup [field 0 (head w), field 1 (head w), index w]
  have hDigits : PolyTimeComputable digits := by
    apply tuple_polytime [field 0 ∘ head, field 1 ∘ head, index]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 0).comp hHead
    · exact (hField 1).comp hHead
    · exact hIndex
  let frames := fun w => selfDelim (number (digits w)) ++ index (field 2 (head w))
  have hFrames : PolyTimeComputable frames :=
    (StringTransducers.selfDelim_polytime.comp (hNumber.comp hDigits)).append (hIndex.comp ((hField 2).comp hHead))
  refine ⟨compile ∘ share ∘ frames, hCompile.comp (hShare.comp hFrames), ?_⟩
  intro r d i
  let w := tup [sourceHeader A d, unary i.val]
  let args : Fin 3 → ℕ := ![d.tag.pipeline.compilerWidth A, d.tag.stride, i.val]
  let context : Fin 2 → Str := ![sourceHeader A d, unary i.val]
  let header : Fin 3 → Str := ![unary (d.tag.pipeline.compilerWidth A), unary d.tag.stride, d.attempt.encode]
  let schedule : Fin 2 → Str := ![unary d.attempt.n, tup (d.attempt.steps.map roundCode)]
  have hHd : head w = sourceHeader A d := hh context
  have hI : index w = unary i.val := hi context
  have hFld (j : Fin 3) : field j (sourceHeader A d) = header j := hf j header
  have hSchedule : index d.attempt.encode = tup (d.attempt.steps.map roundCode) := hi schedule
  have hArg : digits w = input args := by
    unfold digits
    rw [hHd, hI, hFld, hFld]
    rfl
  have hRows : frames w = selfDelim (unary (d.attemptOffset A i.val)) ++ tup (d.attempt.steps.map roundCode) := by
    unfold frames
    rw [hArg, hn, hHd, hFld, show header 2 = d.attempt.encode from rfl, hSchedule]
    rfl
  change compile (share (frames w)) = _
  rw [hRows, hs, hc]
  simp only [List.flatMap_map, Function.comp_def, tup]
  apply congrArg (List.flatMap · d.attempt.steps)
  funext s
  exact congrArg selfDelim (ho d.attempt.n (d.tag.width A) _ (d.attemptAmbient A i) s)

private theorem sourceRows_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ r (d : HonestRSPSchedule r),
      f (tup [sourceHeader A d, unary d.attempts]) = tup ((d.sourceSteps A).map roundCode) := by
  obtain ⟨row, hRow, hr⟩ := sourceRow_polytime A
  obtain ⟨more, hMore, hm⟩ := NativeTemplateStream.indexedRows_polytime hRow
  refine ⟨more, hMore, fun r d => ?_⟩
  rw [hm, ← TicketRows.finRange_values, List.flatMap_map]
  unfold HonestRSPSchedule.sourceSteps
  simp only [List.map_flatMap, List.flatMap_map, tup, List.flatMap_assoc]
  apply congrArg (List.flatMap · (List.finRange d.attempts))
  funext i
  simpa only [tup, List.flatMap_map] using hr r d i

/-- Uniformly emit the published encoding of the entire scheduled prover,
including the fixed final interpreter and the relocated source attempts. -/
theorem honestRSPSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ r (d : HonestRSPSchedule r), f d.serializationInput = (d.prover A).encode := by
  choose field hField hf using (fun j : Fin 4 => HonestSourceEval.tupField_polytime j)
  obtain ⟨tagArg, hTagArg, hta⟩ := HonestSourceEval.tupField_polytime (0 : Fin 2)
  obtain ⟨tagRound, hTagRound, htr⟩ := tagRoundCode_polytime A
  obtain ⟨sources, hSources, hs⟩ := sourceRows_polytime A
  obtain ⟨localSize, hPrefix, hp⟩ := compilerWidth_hasProgram A (argument (k := 7) 0) (argument 1)
  obtain ⟨size, hSize, hz⟩ := add (compilerWidth_hasProgram A (argument (k := 7) 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))
  let bounds := tagArg ∘ field 0
  have hBounds : PolyTimeComputable bounds := hTagArg.comp (hField 0)
  let head := fun w => tup [localSize (bounds w), field 2 w, field 3 w]
  have hHead : PolyTimeComputable head := by
    apply tuple_polytime [localSize ∘ bounds, field 2, field 3]
    intro f hf
    simp at hf
    rcases hf with rfl | rfl | rfl
    · exact hPrefix.comp hBounds
    · exact hField 2
    · exact hField 3
  let rows := fun w => sources (tup [head w, field 1 w])
  have hRows : PolyTimeComputable rows := hSources.comp (hHead.tup2 (hField 1))
  let finish := fun w => selfDelim (tagRound (field 0 w))
  have hFinish : PolyTimeComputable finish := StringTransducers.selfDelim_polytime.comp (hTagRound.comp (hField 0))
  let full := fun w => tup [size (bounds w), rows w ++ finish w]
  refine ⟨full, (hSize.comp hBounds).tup2 (hRows.append hFinish), fun r d => ?_⟩
  let w := d.serializationInput
  let args : Fin 4 → Str := ![d.tag.serializationInput, unary d.attempts, unary d.tag.stride, d.attempt.encode]
  let tArgs : Fin 2 → Str := ![input d.tag.args, d.tag.header]
  have hFld (j : Fin 4) : field j w = args j := hf j args
  have hArg : bounds w = input d.tag.args := by
    unfold bounds
    rw [Function.comp_apply, hFld]
    exact hta tArgs
  have hH : head w = sourceHeader A d := by
    unfold head
    rw [hArg, hp, hFld, hFld]
    rfl
  have hR : rows w = tup ((d.sourceSteps A).map roundCode) := by
    unfold rows
    rw [hH, hFld]
    exact hs r d
  have hF : finish w = selfDelim (roundCode (d.tag.step A)) := by
    unfold finish
    rw [hFld, show args 0 = d.tag.serializationInput from rfl, htr]
  change tup [size (bounds w), rows w ++ finish w] = _
  rw [hArg, hz, hR, hF]
  change tup [unary (d.tag.width A), tup ((d.sourceSteps A).map roundCode) ++ selfDelim (roundCode (d.tag.step A))] =
    tup [unary (d.tag.width A), tup ((d.sourceSteps A ++ [d.tag.step A]).map roundCode)]
  rw [List.map_append]
  simp only [tup, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The scheduled honest prover is QPT whenever its public header, attempt
count and source family have one uniform generator. -/
theorem honestRSPSchedule_qpt (r : ℕ → TargetCircuit → ℕ)
    (d : (lam : ℕ) → (C : TargetCircuit) → HonestRSPSchedule (r lam C))
    (hValid : ∀ lam C, (d lam C).attempt.Valid)
    (hPublic : ∃ gen : Str → Str, PolyTimeComputable gen ∧ ∀ lam C,
      gen (commonInput lam C) = (d lam C).serializationInput) :
    IsQPTProver (fun lam C => (d lam C).prover A) := by
  obtain ⟨gen, hGen, hg⟩ := hPublic
  obtain ⟨run, hRun, hr⟩ := honestRSPSchedule_polytime A
  exact ⟨fun lam C => (d lam C).prover_valid A (hValid lam C),
    ⟨run ∘ gen, hRun.comp hGen, fun lam C => by
      change run (gen (commonInput lam C)) = _
      rw [hg, hr]⟩⟩

end

end QSampVerif.HNTest.NativeMeasurement
