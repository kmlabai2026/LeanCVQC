import Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord
import Theorems.Lem_QSampVerif_NativeSourceTapeSelectedReply
import Theorems.Lem_QSampVerif_NativeCircuitAdjoint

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

private theorem nativeSourceWireGather_embed {n m inputs outputs : ℕ} (e : Fin n ↪ Fin m)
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

end QSampVerif.HNTest.NativeLabel
