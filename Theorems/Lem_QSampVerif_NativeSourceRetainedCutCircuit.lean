import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord
import Theorems.Lem_QSampVerif_NativeSourceTapeSelectedReply
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint
import Theorems.Lem_QSampVerif_HNNativeResponsePlacement
import Theorems.Lem_QSampVerif_NativePublicResidualBudget

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private theorem nativeSourceEmbedCircuit_flatMap {n m : ℕ} {I : Type*} (e : Fin n ↪ Fin m)
    (f : I → Layered n) (l : List I) :
    Steane.embedCircuit e (l.flatMap f) = l.flatMap (fun i => Steane.embedCircuit e (f i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,native_embedCircuit_append,ih]

theorem nativeSourceWireGather_embed {n m inputs outputs : ℕ} (e : Fin n ↪ Fin m)
    (L : NativeWireGather.Layout n inputs outputs) (M : NativeWireGather.Layout m inputs outputs)
    (hInput : ∀ i, e (L.input i) = M.input i) (hOutput : ∀ j, e (L.output j) = M.output j)
    (hRoute : L.route = M.route) :
    Steane.embedCircuit e (NativeWireGather.circuit L) = NativeWireGather.circuit M := by
  rw [NativeWireGather.circuit_eq_templates,NativeWireGather.circuit_eq_templates,nativeSourceEmbedCircuit_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [← hRoute]
  cases hj : L.route j with
  | none => rfl
  | some i =>
    change Steane.embedCircuit e (Steane.embedCircuit
      (NativeWireGather.pairEmbedding (L.input i) (L.output j) (L.disjoint i j)) NativeWireGather.copyTemplate) =
      Steane.embedCircuit (NativeWireGather.pairEmbedding (M.input i) (M.output j) (M.disjoint i j)) NativeWireGather.copyTemplate
    rw [NativeWireGather.copyTemplate_embed,NativeWireGather.copyTemplate_embed]
    change [[Instr.cnot (e (L.input i)) (e (L.output j)) (fun h => L.disjoint i j (e.injective h))]] = _
    simp only [hInput,hOutput]

/-- The actual retained call factors at its original encrypted reply.
Only the genuine first prover response uses the selected ciphertext.
The recorded copy, native word, reconstructed label and reserved
second response form one common continuation. -/
theorem nativeSourceTapeFixedRetainedWord_cut {n tape : ℕ} (first next : RoundStep n) (msg : Str)
    (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    let m := regularTagWidth n
    let core := (regularTagInputWire n).trans (coreWire m tape)
    let dst := firstRaw.trans (packetWire m tape)
    let hDisjoint : ∀ i j, core i ≠ dst j := by
      intro i j h
      have hFit : (regularTagInputWire n i).val < m := (regularTagInputWire n i).isLt
      have hVal := congrArg Fin.val h
      change (regularTagInputWire n i).val = m+(firstRaw j).val at hVal
      omega
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hDisjoint)
    nativeSourceTapeFixedRetainedWord first next msg anchor word firstRaw answer secondRaw =
      Steane.embedCircuit core (first.nativeResponse msg) ++ copy ++
        nativeSourceTapeRetainedWord next anchor word answer secondRaw := by
  intro m core dst hDisjoint copy
  let e := sourceTapeChartPlacement (regularTagInputWire n) tape
  have hCore : (coreWire n tape).trans e = core := by
    apply Function.Embedding.ext
    exact sourceTapeChartPlacement_data (regularTagInputWire n)
  have hCopy : Steane.embedCircuit e (NativeWireGather.circuit (reportIntoTapeLayout first.outW firstRaw)) = copy :=
    nativeSourceWireGather_embed e (reportIntoTapeLayout first.outW firstRaw)
      (nativeSourceSelectedReplyLayout core first.outW dst hDisjoint)
      (sourceTapeChartPlacement_data (regularTagInputWire n))
      (fun j => sourceTapeChartPlacement_history (regularTagInputWire n) (firstRaw j)) rfl
  rw [nativeSourceTapeFixedRetainedWord,nativeSourceFixedReply]
  change Steane.embedCircuit e (Steane.embedCircuit (coreWire n tape) (first.nativeResponse msg) ++
    NativeWireGather.circuit (reportIntoTapeLayout first.outW firstRaw)) ++ _ = _
  rw [native_embedCircuit_append,native_embedCircuit_trans,hCore,hCopy]

private theorem nativeSourceWireGather_mixing {n inputs outputs : ℕ} (L : NativeWireGather.Layout n inputs outputs)
    (l : List (Instr n)) (hl : l ∈ NativeWireGather.circuit L) (g : Instr n) (hg : g ∈ l)
    (i : Fin n) (hMix : historyMixingWire g = some i) : i ∈ Set.range L.output := by
  rw [NativeWireGather.circuit_eq_templates] at hl
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hl
  cases hj : L.route j with
  | none => simp only [hj,List.not_mem_nil] at h
  | some k =>
    simp only [hj,NativeWireGather.copyTemplate_embed,List.mem_singleton] at h
    subst l
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨j,Option.some.inj hMix⟩

/-- The selected call's continuation keeps its copied first raw
reply. It can write only the live chart, the reconstructed label row,
and its own reserved second response row. -/
theorem nativeSourceTapeRetainedWord_preserves_tape {n tape : ℕ} (next : RoundStep n)
    (anchor : Fin 9) (word : Layered (regularTagWidth n)) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) (p : Fin tape)
    (hAnswer : p ∉ Set.range answer) (hSecond : p ∉ Set.range secondRaw) :
    ∀ l ∈ nativeSourceTapeRetainedWord next anchor word answer secondRaw,
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire (regularTagWidth n) tape p) := by
  intro l hl g hg hMix
  let m := regularTagWidth n
  let target := packetWire m tape p
  have hOff (j : Fin m) : coreWire m tape j ≠ target := by
    intro he
    have h := congrArg Fin.val he
    change j.val = m+p.val at h
    omega
  rw [nativeSourceTapeRetainedWord] at hl
  rcases List.mem_append.mp hl with hLive | hRest
  · obtain ⟨j,hj⟩ := embeddedSuffix_mixing_mem _ _ l hLive g hg _ hMix
    exact hOff j hj
  · rcases List.mem_append.mp hRest with hMove | hReply
    · rw [MarkedReentryLayout.moveLabel] at hMove
      rcases List.mem_append.mp hMove with hCopy | hClear
      · obtain ⟨j,hj⟩ := nativeSourceWireGather_mixing _ l hCopy g hg _ hMix
        exact hAnswer ⟨j,(packetWire m tape).injective hj⟩
      · obtain ⟨j,hj⟩ := nativeSourceWireGather_mixing _ l hClear g hg _ hMix
        exact hOff _ hj
    · exact nativeSourceFixedReply_preserves_tape (reentryResponseStep next anchor []) [] secondRaw p hSecond l hReply g hg hMix

/-- After growing to the final comparison chart, the full selected
retained stage still has the literal ciphertext response followed by
its original protected copy and the common physical word. -/
theorem nativeSourceTapeFixedRetainedWord_cut_placed {n m tape : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m)
    (first next : RoundStep n) (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    let live := (regularTagInputWire n).trans chart
    let core := live.trans (coreWire m tape)
    let before := sourceTapeChartPlacement live tape
    let after := sourceTapeChartPlacement chart tape
    let dst := firstRaw.trans (packetWire m tape)
    let hOff : ∀ i j, core i ≠ dst j := by
      intro i j h
      have hFit : (live i).val < m := (live i).isLt
      have hVal := congrArg Fin.val h
      change (live i).val = m+(firstRaw j).val at hVal
      omega
    let reply := placeSourceRound (coreWire n tape) first
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hOff)
    Steane.embedCircuit after (nativeSourceTapeFixedRetainedWord first next msg anchor word firstRaw answer secondRaw) =
      Steane.embedCircuit before (reply.nativeResponse msg) ++ copy ++
        Steane.embedCircuit after (nativeSourceTapeRetainedWord next anchor word answer secondRaw) := by
  intro live core before after dst hOff reply copy
  let current := (regularTagInputWire n).trans (coreWire (regularTagWidth n) tape)
  let raw := firstRaw.trans (packetWire (regularTagWidth n) tape)
  have hDisjoint : ∀ i j, current i ≠ raw j := by
    intro i j h
    have hFit := (regularTagInputWire n i).isLt
    have hVal := congrArg Fin.val h
    change (regularTagInputWire n i).val = regularTagWidth n+(firstRaw j).val at hVal
    omega
  have hCore : current.trans after = core := by
    apply Function.Embedding.ext
    intro i
    exact sourceTapeChartPlacement_data chart (regularTagInputWire n i)
  have hBefore : (coreWire n tape).trans before = core := by
    apply Function.Embedding.ext
    intro i
    exact sourceTapeChartPlacement_data live i
  have hCopy : Steane.embedCircuit after (NativeWireGather.circuit (nativeSourceSelectedReplyLayout current first.outW raw hDisjoint)) =
      copy := by
    apply nativeSourceWireGather_embed
    · intro i
      exact congrArg (fun f : Fin n ↪ Fin (m+tape) => f i) hCore
    · intro j
      exact sourceTapeChartPlacement_history chart (firstRaw j)
    · rfl
  have hMono : StrictMono (coreWire n tape) := fun _ _ h => h
  have hReply : reply.nativeResponse msg = Steane.embedCircuit (coreWire n tape) (first.nativeResponse msg) :=
    placeSourceRound_nativeResponse (coreWire n tape) hMono first msg
  rw [nativeSourceTapeFixedRetainedWord_cut,native_embedCircuit_append,native_embedCircuit_append,
    native_embedCircuit_trans,hReply,native_embedCircuit_trans,hBefore,hCore,hCopy]

/-- The native selected suffix uses one label copy and clear, the
original extractor and reserved reply, and a bounded residual word. -/
theorem nativeSourceTapeRetainedWord_size_le {n tape : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (word : PublicSourceResidualWord) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    let second := reentryResponseStep next anchor []
    numInstr (nativeSourceTapeRetainedWord next anchor (word.circuit n axes) answer secondRaw) ≤
      numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth n+numInstr second.circ+second.outW.length := by
  intro second
  have hAppend {k : ℕ} (U V : Layered k) : numInstr (U++V) = numInstr U+numInstr V := by simp [numInstr]
  have hMove : numInstr (nativeSourceTapeReentryLayout n tape answer).moveLabel ≤ 18 := by
    rw [MarkedReentryLayout.moveLabel,hAppend]
    exact Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _)
  have hReply := nativeSourceFixedReply_size (reentryResponseStep next anchor []) [] secondRaw
  change _ ≤ regularTagWidth n+numInstr second.circ+second.outW.length at hReply
  have hWord := word.circuit_size_le (n := n) axes
  rw [nativeSourceTapeRetainedWord,hAppend,NativeRoutedLookup.embedCircuit_numInstr,hAppend,hAppend]
  omega

end QSampVerif.HNTest.NativeLabel
