import Theorems.Lem_QSampVerif_RSPHonestScheduleSerialization
import Theorems.Lem_QSampVerif_RSPRetainedRoutingRuntime
import Theorems.Lem_QSampVerif_MBQCPlacedEncoding

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeEvalProgram HonestSourceEval
open BoundedStackExecution UnaryTupleArithmetic Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Extend the source prover by a fresh scratch suffix, and append the
complete placed edge and terminal sweeps in the original copy order. -/
def appendPlacedMBQC (P : Prover) (data : ℕ) (copies : List MBQCDimensions)
    (fits : data + mbqcVertexCount copies ≤ P.n) : Prover :=
  let scratch := mbqcVertexCount copies * 7
  let n := P.n + scratch
  let embedded := P.steps.map (remapStep (Fin.castLEEmb (Nat.le_add_right P.n scratch)))
  let p := placedMBQCSteps (n := n) data P.n copies fits (Nat.le_refl n)
  ⟨n, embedded ++ (p.1 ++ p.2)⟩

theorem appendPlacedMBQC_valid (P : Prover) (data : ℕ) (copies : List MBQCDimensions)
    (fits : data + mbqcVertexCount copies ≤ P.n) (hP : P.Valid) :
    (appendPlacedMBQC P data copies fits).Valid := by
  let n := P.n + mbqcVertexCount copies * 7
  let e : Fin P.n ↪ Fin n := Fin.castLEEmb (Nat.le_add_right ..)
  let p := placedMBQCSteps (n := n) data P.n copies fits (Nat.le_refl n)
  intro s hs
  change s ∈ P.steps.map (remapStep e) ++ (p.1 ++ p.2) at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨step, ha, rfl⟩ := List.mem_map.mp h
    obtain ⟨hIn, hOut, _⟩ := hP step ha
    exact ⟨hIn.map e.injective, hOut.map e.injective, singletonLayers_layerOk _⟩
  · exact placedMBQCSteps_valid data P.n copies fits (Nat.le_refl n) s h

def placedMBQCInput (P : Prover) (data : ℕ) (copies : List MBQCDimensions) : Str :=
  tup [P.encode, unary data, tup (copies.map MBQCDimensions.code)]

/-- Transcribe the prefix to the enlarged core, keeping its exact wire order,
then append the edge and terminal steps from the same public dimensions. -/
theorem appendPlacedMBQC_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (P : Prover) (data : ℕ) (copies : List MBQCDimensions) (fits : data + mbqcVertexCount copies ≤ P.n),
      f (placedMBQCInput P data copies) = (appendPlacedMBQC P data copies fits).encode := by
  choose field hField hf using (fun i : Fin 3 => tupField_polytime i)
  choose pair hPair hp using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨bank, hBank, hb⟩ := bankWireList_polytime
  obtain ⟨remap, hRemap, hr⟩ := remapMBQCRounds_polytime
  obtain ⟨emit, hEmit, he⟩ := placedMBQCSteps_polytime
  obtain ⟨totals, hTotals, ht⟩ := mbqcCopyTotals_polytime
  obtain ⟨vertices, hVertices, hv⟩ := tupField_polytime (0 : Fin 4)
  let oldWidth := pair 0 ∘ field 0
  let oldSteps := pair 1 ∘ field 0
  have hWidth : PolyTimeComputable oldWidth := (hPair 0).comp (hField 0)
  have hSteps : PolyTimeComputable oldSteps := (hPair 1).comp (hField 0)
  let bankWord (w : Str) := bank (tup [[], oldWidth w])
  have hEmpty : PolyTimeComputable (fun _ : Str => ([] : Str)) := by
    have h : StringTransducers.rewriteBits [] [] (fun _ => []) = fun _ : Str => [] :=
      funext fun w => by simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  have hBankWord : PolyTimeComputable bankWord := hBank.comp (hEmpty.tup2 hWidth)
  let front (w : Str) := remap (tup [bankWord w, oldSteps w])
  have hFront : PolyTimeComputable front := hRemap.comp (hBankWord.tup2 hSteps)
  let tail (w : Str) := emit (tup [field 1 w, oldWidth w, field 2 w])
  have hTail : PolyTimeComputable tail := by
    apply hEmit.comp
    apply tuple_polytime [field 1, oldWidth, field 2]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hWidth
    · exact hField 2
  let seven := StringTransducers.rewriteBits [] [] (fun _ => unary 7)
  have hSeven : PolyTimeComputable seven := StringTransducers.rewriteBits_polytime ..
  let scratch := seven ∘ vertices ∘ totals ∘ field 2
  have hScratch : PolyTimeComputable scratch := hSeven.comp (hVertices.comp (hTotals.comp (hField 2)))
  let width (w : Str) := oldWidth w ++ scratch w
  let rows (w : Str) := front w ++ (pair 0 (tail w) ++ pair 1 (tail w))
  have hRows : PolyTimeComputable rows := hFront.append (((hPair 0).comp hTail).append ((hPair 1).comp hTail))
  refine ⟨fun w => tup [width w, rows w], (hWidth.append hScratch).tup2 hRows, ?_⟩
  intro P data copies fits
  let sizes := tup (copies.map MBQCDimensions.code)
  let code : Fin 3 → Str := ![P.encode, unary data, sizes]
  let old : Fin 2 → Str := ![unary P.n, tup (P.steps.map roundCode)]
  let w := placedMBQCInput P data copies
  let n := P.n + mbqcVertexCount copies * 7
  let e : Fin P.n ↪ Fin n := Fin.castLEEmb (Nat.le_add_right ..)
  let p := placedMBQCSteps (n := n) data P.n copies fits (Nat.le_refl n)
  have hFieldEq (i : Fin 3) : field i w = code i := hf i code
  have hOld (i : Fin 2) : pair i (field 0 w) = old i := by
    rw [hFieldEq 0]
    exact hp i old
  have hCore : oldWidth w = unary P.n := hOld 0
  have hRounds : oldSteps w = tup (P.steps.map roundCode) := hOld 1
  have hLift : bankWord w = wireList (List.ofFn e) := by
    unfold bankWord
    rw [hCore, show ([] : Str) = unary 0 from rfl, hb P.n n 0 (by omega)]
    have he' : wireOffset 0 (show 0 + P.n ≤ n by omega) = e := by
      apply Function.Embedding.ext
      intro i
      apply Fin.ext
      exact Nat.zero_add _
    rw [he', List.ofFn_eq_map]
  have hFrontEq : front w = tup ((P.steps.map (remapStep e)).map roundCode) := by
    unfold front
    rw [hLift, hRounds]
    exact hr e P.steps
  have hTailEq : tail w = tup (List.ofFn (![tup (p.1.map roundCode), tup (p.2.map roundCode)] : Fin 2 → Str)) := by
    unfold tail
    rw [hFieldEq 1, hFieldEq 2, hCore]
    exact he n data P.n copies fits (le_refl n)
  have hArea : vertices (totals (field 2 w)) = unary (mbqcVertexCount copies) := by
    rw [hFieldEq 2, show code 2 = sizes from rfl, show totals sizes = _ from ht copies]
    exact hv ![unary (mbqcVertexCount copies), unary ((copies.map MBQCDimensions.edgeRounds).sum),
      unary ((copies.map MBQCDimensions.terminalRounds).sum), unary ((copies.map MBQCDimensions.coreWidth).sum)]
  have hSevenEq (a : ℕ) : seven (unary a) = unary (a * 7) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      change unary 7 ++ seven (unary a) = unary ((a + 1) * 7)
      rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm (a * 7)]
      exact (List.replicate_add 7 (a * 7) true).symm
  have hWidthEq : width w = unary n := by
    change oldWidth w ++ seven (vertices (totals (field 2 w))) = unary n
    rw [hCore, hArea, hSevenEq]
    exact (List.replicate_add _ _ _).symm
  have hRowsEq : rows w = tup (((P.steps.map (remapStep e)) ++ (p.1 ++ p.2)).map roundCode) := by
    unfold rows
    rw [hFrontEq, hTailEq, hp 0, hp 1]
    simp only [List.map_append, tup, List.flatMap_append]
    rfl
  change tup [width w, rows w] = _
  rw [hWidthEq, hRowsEq]
  rfl

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The chronological computation bank starts at the first routed
destination, after the original attempt data. -/
def routedComputationBase {r : ℕ} (d : HonestRSPSchedule r) : ℕ :=
  d.tag.pipeline.compilerWidth A + d.attempts * d.tag.stride

theorem routedComputationBase_fits {r : ℕ} (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts * d.tag.stride + mbqcVertexCount copies ≤ d.tag.pipeline.data) :
    routedComputationBase A d + mbqcVertexCount copies ≤ d.tag.width A := by
  change d.tag.pipeline.compilerWidth A + d.attempts * d.tag.stride + mbqcVertexCount copies ≤ d.tag.width A
  have hCore : d.tag.pipeline.compilerWidth A + d.tag.pipeline.data ≤ d.tag.width A := by
    unfold TagRoundBounds.width PipelineBounds.width
    apply Nat.add_le_add_left
    unfold PipelineBounds.evalWidth NativeEvalProgram.width NativeProgramCode.width NativeProgramInterpreter.width
    omega
  omega

/-- The complete honest prover family with the actual compiled routed
source prefix followed by all placed MBQC edge and terminal rounds. -/
def routedSourceMBQCProver {r : ℕ} (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts * d.tag.stride + mbqcVertexCount copies ≤ d.tag.pipeline.data) : Prover :=
  appendPlacedMBQC (d.prover A) (routedComputationBase A d) copies (routedComputationBase_fits A d copies hData)

def routedSourceMBQCInput {r : ℕ} (d : HonestRSPSchedule r) (copies : List MBQCDimensions) : Str :=
  tup [d.serializationInput, unary (routedComputationBase A d), tup (copies.map MBQCDimensions.code)]

theorem routedSourceMBQCProver_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
      (hData : d.attempts * d.tag.stride + mbqcVertexCount copies ≤ d.tag.pipeline.data),
      f (routedSourceMBQCInput A d copies) = (routedSourceMBQCProver A d copies hData).encode := by
  obtain ⟨prepare, hPrepare, hP⟩ := honestRSPSchedule_polytime A
  obtain ⟨appendRounds, hAppend, hR⟩ := appendPlacedMBQC_polytime
  choose field hField hf using (fun i : Fin 3 => tupField_polytime i)
  let packet (w : Str) := tup [prepare (field 0 w), field 1 w, field 2 w]
  have hPacket : PolyTimeComputable packet := by
    apply tuple_polytime [prepare ∘ field 0, field 1, field 2]
    intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hPrepare.comp (hField 0)
    · exact hField 1
    · exact hField 2
  refine ⟨appendRounds ∘ packet, hAppend.comp hPacket, ?_⟩
  intro r d copies hData
  let code : Fin 3 → Str := ![d.serializationInput, unary (routedComputationBase A d),
    tup (copies.map MBQCDimensions.code)]
  have hFieldEq (i : Fin 3) : field i (routedSourceMBQCInput A d copies) = code i := hf i code
  have hEq : packet (routedSourceMBQCInput A d copies) =
      placedMBQCInput (d.prover A) (routedComputationBase A d) copies := by
    unfold packet
    rw [hFieldEq 0, hFieldEq 1, hFieldEq 2, show code 0 = d.serializationInput from rfl, hP]
    rfl
  change appendRounds (packet (routedSourceMBQCInput A d copies)) = _
  rw [hEq]
  exact hR (d.prover A) (routedComputationBase A d) copies (routedComputationBase_fits A d copies hData)

theorem routedSourceMBQCProver_qpt (r : ℕ → TargetCircuit → ℕ)
    (d : (lam : ℕ) → (C : TargetCircuit) → HonestRSPSchedule (r lam C))
    (copies : ℕ → TargetCircuit → List MBQCDimensions)
    (hData : ∀ lam C, (d lam C).attempts * (d lam C).tag.stride + mbqcVertexCount (copies lam C) ≤
      (d lam C).tag.pipeline.data)
    (hValid : ∀ lam C, (d lam C).attempt.Valid)
    (hPublic : ∃ gen : Str → Str, PolyTimeComputable gen ∧ ∀ lam C,
      gen (commonInput lam C) = routedSourceMBQCInput A (d lam C) (copies lam C)) :
    IsQPTProver (fun lam C => routedSourceMBQCProver A (d lam C) (copies lam C) (hData lam C)) := by
  obtain ⟨gen, hGen, hg⟩ := hPublic
  obtain ⟨compiler, hC, hc⟩ := routedSourceMBQCProver_polytime A
  refine ⟨fun lam C => appendPlacedMBQC_valid ((d lam C).prover A) _ _ _
    ((d lam C).prover_valid A (hValid lam C)), compiler ∘ gen, hC.comp hGen, ?_⟩
  intro lam C
  change compiler (gen (commonInput lam C)) = _
  rw [hg, hc]

end

end QSampVerif.HNTest.NativeMeasurement
