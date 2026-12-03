import Theorems.Lem_QSampVerif_NativeSharedProtocolCore
import Theorems.Lem_QSampVerif_RSPFreshScratch

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement NativeRoundSerializer Steane
open scoped Classical

noncomputable section

/-- A physical command with a compact circuit on the allocated active wires. -/
def SharedEvalCommand.PlacedOn {n m gates : ℕ} (e : Fin n ↪ Fin m) (large : SharedEvalCommand m gates) : Prop :=
  ∃ small : SharedEvalCommand n gates,
    let place := (Fin.castLEEmb small.dataFits).trans e
    large.circuit = fullEval (embedCircuit place small.circuit.circ) (small.circuit.outW.map place)

/-- Match a physically placed command and its exact report to the command
on the active computation wires. The remaining core can be entangled. -/
def SharedEvalRecord.Placed {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : SharedEvalRecord n localGates reports) (large : SharedEvalRecord m gates reports) : Prop :=
  let localWires := Fin.castLEEmb small.dataFits
  let physicalWires := Fin.castLEEmb large.dataFits
  embedCircuit physicalWires large.circuit.circ = embedCircuit e (embedCircuit localWires small.circuit.circ) ∧
    large.circuit.outW.map physicalWires = (small.circuit.outW.map localWires).map e ∧ large.reply = small.reply

/-- Placing a local Eval circuit retains the complete padded report word. -/
theorem SharedEvalRecord.placed_of_embed {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : SharedEvalRecord n localGates reports) (large : SharedEvalRecord m gates reports)
    (hCircuit : large.circuit = fullEval (embedCircuit ((Fin.castLEEmb small.dataFits).trans e) small.circuit.circ)
      (small.circuit.outW.map ((Fin.castLEEmb small.dataFits).trans e)))
    (hReply : large.reply = small.reply) : small.Placed e large := by
  obtain ⟨E,hData,hGates,a⟩ := large
  dsimp only at hCircuit hReply
  subst E
  have hId : Fin.castLEEmb hData = Function.Embedding.refl (Fin m) := rfl
  unfold SharedEvalRecord.Placed
  dsimp only
  rw [hId]
  refine ⟨?_,?_,hReply⟩
  · simp only [embedCircuit,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro layer _
    apply List.map_congr_left
    intro instr _
    cases instr <;> rfl
  · rw [List.map_map,List.map_map]
    rfl

theorem SharedEvalRecord.placed_of_command {n m gates reports : ℕ} (e : Fin n ↪ Fin m)
    (large : SharedEvalRecord m gates reports) (h : large.toCommand.PlacedOn e) :
    ∃ small : SharedEvalRecord n gates reports, small.Placed e large := by
  obtain ⟨cmd,hCmd⟩ := h
  let small : SharedEvalRecord n gates reports := ⟨cmd.circuit,cmd.dataFits,cmd.gatesFit,large.reply⟩
  exact ⟨small,small.placed_of_embed e large hCmd rfl⟩

private theorem desiredReport_map {n m reports : ℕ} (w : List (Fin n)) (e : Fin n ↪ Fin m) (x : Qubits m) :
    desiredReport (reports := reports) (w.map e) x = desiredReport w (x ∘ e) := by
  funext i
  simp only [desiredReport,List.getElem?_map,Option.map_map]

/-- A physical report applies the same reduced operator to each untouched
spectator fiber, including on arbitrary entangled input. -/
theorem SharedEvalRecord.Placed.step_fiber {n m gates localGates reports : ℕ} {e : Fin n ↪ Fin m}
    {small : SharedEvalRecord n localGates reports} {large : SharedEvalRecord m gates reports}
    (hPlace : small.Placed e large) (ψ : QState m) (outside : {j : Fin m // j ∉ Set.range e} → Bool) :
    let chart := wireSubsetBasisEquiv e
    (fun x => sharedEvalCoreStep ψ large (chart.symm (x,outside))) =
      sharedEvalCoreStep (fun x => ψ (chart.symm (x,outside))) small := by
  intro chart
  obtain ⟨hCircuit,hOutput,hReply⟩ := hPlace
  let p := Fin.castLEEmb small.dataFits
  let q := Fin.castLEEmb large.dataFits
  funext x
  let y := chart.symm (x,outside)
  have hData : y ∘ e = x := congrArg Prod.fst (chart.apply_symm_apply (x,outside))
  have hWork (a : Qubits n) : replaceBits e y a = chart.symm (a,outside) := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    apply Prod.ext
    · funext j
      exact replaceBits_inside e y a j
    · funext j
      exact (replaceBits_outside e y a j.val j.property).trans
        (congrFun (congrArg Prod.snd (chart.apply_symm_apply (x,outside))) j)
  change (if desiredReport large.circuit.outW (y ∘ q) = large.reply then
    runLayered (embedCircuit q large.circuit.circ) ψ y else 0) =
    if desiredReport small.circuit.outW (x ∘ p) = small.reply then
      runLayered (embedCircuit p small.circuit.circ) (fun z => ψ (chart.symm (z,outside))) x else 0
  have hRaw : desiredReport (reports := reports) large.circuit.outW (y ∘ q) =
      desiredReport small.circuit.outW (x ∘ p) := by
    rw [← desiredReport_map large.circuit.outW q y,hOutput,desiredReport_map, hData,desiredReport_map]
  rw [hCircuit,hRaw,hReply,runEmbedded_apply,hData,show (fun a => ψ (replaceBits e y a)) = _ from funext (fun a => congrArg ψ (hWork a))]

/-- Summing over spectators recovers exactly the full path Born weight.
The same physical record order is used on every reduced fiber. -/
theorem sharedEvalCoreFold_placed_weight {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ : QState m) :
    let chart := wireSubsetBasisEquiv e
    bornWeight (large.foldl sharedEvalCoreStep ψ) =
      ∑ outside : {j : Fin m // j ∉ Set.range e} → Bool,
        bornWeight (small.foldl sharedEvalCoreStep (fun x => ψ (chart.symm (x,outside)))) := by
  intro chart
  have hFiber (outside : {j : Fin m // j ∉ Set.range e} → Bool) :
      (fun x => large.foldl sharedEvalCoreStep ψ (chart.symm (x,outside))) =
        small.foldl sharedEvalCoreStep (fun x => ψ (chart.symm (x,outside))) := by
    induction hPlaced generalizing ψ with
    | nil => rfl
    | cons h _ ih => rw [List.foldl_cons,List.foldl_cons,ih, h.step_fiber]
  let mass (p : Qubits n × ({j : Fin m // j ∉ Set.range e} → Bool)) :=
    ‖large.foldl sharedEvalCoreStep ψ (chart.symm p)‖ ^ 2
  calc
    _ = ∑ p, mass p := (chart.symm.sum_comp (fun x => ‖large.foldl sharedEvalCoreStep ψ x‖ ^ 2)).symm
    _ = ∑ s : {j : Fin m // j ∉ Set.range e} → Bool, ∑ x : Qubits n, mass (x,s) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      change bornWeight (fun x => large.foldl sharedEvalCoreStep ψ (chart.symm (x,s))) = _
      rw [hFiber s]

end

end QSampVerif.NativeEvalProgram
