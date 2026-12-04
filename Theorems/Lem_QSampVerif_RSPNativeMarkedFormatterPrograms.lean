import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatter
import Theorems.Lem_QSampVerif_RSPMarkedRecordPorts
import Theorems.Lem_QSampVerif_NativeTapeProgramFiber
import Theorems.Lem_QSampVerif_NativeTapeProgramTargets

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeTapeTemplate NativeMarkedKeepLayout
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace MarkedFormatterPorts

/-- Write the two private programs and install the resulting records on the
current attempt's native dispatchers. This is the format stage between its
literal raw first reply and the signed extraction circuit. -/
noncomputable def programCircuit {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) : Layered (arenaWidth n rounds extra) :=
  (NativeTapeTemplate.programCircuit D cap₀ time₀ P₀ w₀ ++ NativeTapeTemplate.programCircuit C cap₁ time₁ P₁ w₁) ++ S.circuit i

/-- Loading both private records leaves each extractor coordinate
unchanged, including the chart's fresh selector and scratch wires. -/
theorem programCircuit_chartTarget_free {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (j : Fin (regularTagWidth n))
    (h₀ : attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).data j) ∉ Set.range P₀.work)
    (h₁ : attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).data j) ∉ Set.range P₁.work) :
    ∀ l ∈ S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).data j)) := by
  intro l hl g hg he
  rcases List.mem_append.mp hl with hPrograms | hCopy
  · rcases List.mem_append.mp hPrograms with ha | hb
    · exact h₀ (programCircuit_target_mem D _ _ P₀ w₀ ha hg he)
    · exact h₁ (programCircuit_target_mem C _ _ P₁ w₁ hb hg he)
  · obtain ⟨k,hk⟩ := gather_target_mem (S.layout i) hCopy hg he
    exact S.output_off_chart i k ⟨j,hk.symm⟩

/-- All occupied output fibers of the actual program pair have the selected
defect and continuation code. The input may already be entangled with any
previously retained data and immutable raw history. -/
theorem programCircuit_records {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (word₀ word₁ : Str)
    (measured : DefectSetting) (selected : MarkedContinuationSetting)
    (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁)
    (hLength₀ : word₀.length = w₀.length) (hLength₁ : word₁.length = w₁.length)
    (hTime₀ : D.time.eval w₀.length ≤ time₀) (hTime₁ : C.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax D.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax C.tm.m ≤ cap₁)
    (hOutput₀ : f₀ word₀ = markedDefectPayload measured) (hOutput₁ : f₁ word₁ = List.ofFn selected.record)
    (hPort₀ : markedProgramRecordPorts D P₀ hFit₀ = S.defect.trans (arenaTail n rounds extra))
    (hPort₁ : markedProgramRecordPorts C P₁ hFit₁ = S.continuation.trans (arenaTail n rounds extra))
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (hDest₀ : ∀ j, (S.layout i).output j ∉ Set.range P₀.work) (hDest₁ : ∀ j, (S.layout i).output j ∉ Set.range P₁.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 →
      ((∀ j, x (P₀.work j) = false) ∧ instantiate (x ∘ P₀.source) w₀ = word₀) ∧
      ((∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁) ∧
      ∀ j, x ((S.layout i).output j) = false)
    (y : Qubits (arenaWidth n rounds extra))
    (hy : runLayered (S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) ψ y ≠ 0) :
    (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) = defectRecordBit measured (.inr q)) ∧
      (y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = selected.record) := by
  let first := NativeTapeTemplate.programCircuit D cap₀ time₀ P₀ w₀
  let second := NativeTapeTemplate.programCircuit C cap₁ time₁ P₁ w₁
  let ψ₀ := runLayered first ψ
  let ψ₁ := runLayered second ψ₀
  let before := NativeWireGather.gatherBasis (S.layout i) y
  have hSwap : NativeWireGather.gatherBasis (S.layout i) before = y := NativeWireGather.gatherBasis_involution _ _
  have hψ₁ : ψ₁ before ≠ 0 := by
    rw [programCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..] at hy
    rw [show runLayered (first ++ second) ψ = ψ₁ from List.foldl_append .., ← hSwap,
      S.circuit_apply i ψ₁ before] at hy
    exact hy
  have hExact₀ : f₀ word₀ = List.ofFn (markedDefectPayloadBits measured) := hOutput₀.trans (markedDefectPayload_eq_ofFn measured)
  have hView₀ (x : Qubits (arenaWidth n rounds extra)) (hx : ψ₀ x ≠ 0) :
      x ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits measured ∧
        ∃ a, ψ a ≠ 0 ∧ ∀ j, j ∉ Set.range P₀.work → x j = a j :=
    markedProgramRecord_support D P₀ hFit₀ w₀ word₀ _ hLength₀ hTime₀ hCap₀ hExact₀ ψ
      (fun a ha => (hReady a ha).1) x hx
  have hReady₁ (x : Qubits (arenaWidth n rounds extra)) (hx : ψ₀ x ≠ 0) :
      (∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁ := by
    obtain ⟨_, a, ha, hSame⟩ := hView₀ x hx
    have hPrev := (hReady a ha).2.1
    have hRead : x ∘ P₁.source = a ∘ P₁.source := funext (fun j => hSame _ (hSource j))
    exact ⟨fun j => (hSame _ (hWork j)).trans (hPrev.1 j), by rw [hRead, hPrev.2]⟩
  obtain ⟨hCont, a₀, ha₀, hSame₁⟩ := markedProgramRecord_support C P₁ hFit₁ w₁ word₁ _
    hLength₁ hTime₁ hCap₁ hOutput₁ ψ₀ hReady₁ before hψ₁
  obtain ⟨hDefect, a, ha, hSame₀⟩ := hView₀ a₀ ha₀
  have hReadDefect : before ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits measured := by
    rw [← hDefect]
    funext j
    apply hSame₁
    rintro ⟨v, hv⟩
    exact hWork v ⟨Padded.outputWire D.toTM2ComputableAux cap₀ time₀ (payloadWire cap₀ (Fin.castLE hFit₀ j)), hv.symm⟩
  have hZero (j : Fin 90) : before ((S.layout i).output j) = false :=
    (hSame₁ _ (hDest₁ j)).trans ((hSame₀ _ (hDest₀ j)).trans ((hReady a ha).2.2 j))
  rw [hPort₀] at hReadDefect
  rw [hPort₁] at hCont
  have hDone := S.gathered_records i before measured selected hZero hReadDefect hCont
  dsimp only at hDone
  rw [hSwap] at hDone
  exact hDone

/-- The diagnosis and continuation of each occupied source history
are formatted from that history's own protected seed and first reply. -/
theorem programCircuit_occupied_records {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁)
    (measured : Qubits (arenaWidth n rounds extra) → DefectSetting)
    (selected : Qubits (arenaWidth n rounds extra) → MarkedContinuationSetting)
    (hFit₀ : 36 ≤ cap₀) (hFit₁ : 54 ≤ cap₁)
    (hTime₀ : D.time.eval w₀.length ≤ time₀) (hTime₁ : C.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax D.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax C.tm.m ≤ cap₁)
    (hPort₀ : markedProgramRecordPorts D P₀ hFit₀ = S.defect.trans (arenaTail n rounds extra))
    (hPort₁ : markedProgramRecordPorts C P₁ hFit₁ = S.continuation.trans (arenaTail n rounds extra))
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (hDest₀ : ∀ j, (S.layout i).output j ∉ Set.range P₀.work) (hDest₁ : ∀ j, (S.layout i).output j ∉ Set.range P₁.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 → (∀ j, x (P₀.work j) = false) ∧ (∀ j, x (P₁.work j) = false) ∧
      ∀ j, x ((S.layout i).output j) = false)
    (hOutput₀ : ∀ x, ψ x ≠ 0 → f₀ (instantiate (x ∘ P₀.source) w₀) = markedDefectPayload (measured x))
    (hOutput₁ : ∀ x, ψ x ≠ 0 → f₁ (instantiate (x ∘ P₁.source) w₁) = List.ofFn (selected x).record)
    (y : Qubits (arenaWidth n rounds extra))
    (hy : runLayered (S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      (∀ j, j ∉ Set.range P₀.work → j ∉ Set.range P₁.work → j ∉ Set.range (S.layout i).output → y j = x j) ∧
      (∀ q : (Fin 9 × Fin 3) ⊕ Fin 9, y (attemptPlacement n rounds extra i ((NativeMarkedKeepLayout.defect n).record (.inr q))) =
        defectRecordBit (measured x) (.inr q)) ∧
      y ∘ attemptPlacement n rounds extra i ∘ (NativeMarkedKeepLayout.continuation n).record = (selected x).record := by
  let first := NativeTapeTemplate.programCircuit D cap₀ time₀ P₀ w₀
  let second := NativeTapeTemplate.programCircuit C cap₁ time₁ P₁ w₁
  let ψ₀ := runLayered first ψ
  let ψ₁ := runLayered second ψ₀
  let before := NativeWireGather.gatherBasis (S.layout i) y
  let previous (x : Qubits (arenaWidth n rounds extra)) := Steane.replaceBits P₀.work x (fun _ => false)
  have hSwap : NativeWireGather.gatherBasis (S.layout i) before = y := NativeWireGather.gatherBasis_involution _ _
  have hψ₁ : ψ₁ before ≠ 0 := by
    rw [programCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..] at hy
    rw [show runLayered (first ++ second) ψ = ψ₁ from List.foldl_append .., ← hSwap,
      S.circuit_apply i ψ₁ before] at hy
    exact hy
  have hView₀ (a : Qubits (arenaWidth n rounds extra)) (ha : ψ₀ a ≠ 0) :
      ψ (previous a) ≠ 0 ∧ (∀ j, j ∉ Set.range P₀.work → a j = previous a j) ∧
      a ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits (measured (previous a)) :=
    markedProgramRecord_occupied D P₀ hFit₀ w₀ (markedDefectPayloadBits ∘ measured) hTime₀ hCap₀ ψ
      (fun x hx => (hReady x hx).1) (fun x hx => (hOutput₀ x hx).trans (markedDefectPayload_eq_ofFn _)) a ha
  have hBlank₁ (a : Qubits (arenaWidth n rounds extra)) (ha : ψ₀ a ≠ 0) (j : _) : a (P₁.work j) = false := by
    obtain ⟨hx,hSame,_⟩ := hView₀ a ha
    exact (hSame _ (hWork j)).trans ((hReady (previous a) hx).2.1 j)
  have hValue₁ (a : Qubits (arenaWidth n rounds extra)) (ha : ψ₀ a ≠ 0) :
      f₁ (instantiate (a ∘ P₁.source) w₁) = List.ofFn (selected (previous a)).record := by
    obtain ⟨hx,hSame,_⟩ := hView₀ a ha
    rw [show a ∘ P₁.source = previous a ∘ P₁.source from funext fun j => hSame _ (hSource j)]
    exact hOutput₁ (previous a) hx
  let a := Steane.replaceBits P₁.work before (fun _ => false)
  obtain ⟨ha,hSame₁,hCont⟩ := markedProgramRecord_occupied C P₁ hFit₁ w₁ (fun a => (selected (previous a)).record)
    hTime₁ hCap₁ ψ₀ hBlank₁ hValue₁ before hψ₁
  obtain ⟨hx,hSame₀,hDefect⟩ := hView₀ a ha
  have hReadDefect : before ∘ markedProgramRecordPorts D P₀ hFit₀ = markedDefectPayloadBits (measured (previous a)) := by
    rw [← hDefect]
    funext j
    apply hSame₁
    rintro ⟨v,hv⟩
    exact hWork v ⟨Padded.outputWire D.toTM2ComputableAux cap₀ time₀ (payloadWire cap₀ (Fin.castLE hFit₀ j)),hv.symm⟩
  have hZero (j : Fin 90) : before ((S.layout i).output j) = false :=
    (hSame₁ _ (hDest₁ j)).trans ((hSame₀ _ (hDest₀ j)).trans ((hReady (previous a) hx).2.2 j))
  rw [hPort₀] at hReadDefect
  rw [hPort₁] at hCont
  have hDone := S.gathered_records i before (measured (previous a)) (selected (previous a)) hZero hReadDefect hCont
  dsimp only at hDone
  rw [hSwap] at hDone
  refine ⟨previous a,hx,?_,hDone⟩
  intro j hj₀ hj₁ hj
  exact (NativeWireGather.gatherBasis_outside (S.layout i) y j hj).symm.trans
    ((hSame₁ j hj₁).trans (hSame₀ j hj₀))

/-- The completed format stage gives a deterministic record extension on
any coherent input fiber, including the untouched prover amplitudes. -/
theorem programCircuit_amplitude {n rounds extra tape₀ tape₁ : ℕ} {f₀ f₁ : Str → Str}
    (S : MarkedFormatterPorts extra) (i : Fin rounds)
    (D : TM2ComputableInPolyTime (id : Str → Str) id f₀) [∀ j, Fintype (D.tm.Γ j)]
    (C : TM2ComputableInPolyTime (id : Str → Str) id f₁) [∀ j, Fintype (C.tm.Γ j)]
    (cap₀ time₀ cap₁ time₁ : ℕ)
    (P₀ : ProgramLayout (arenaWidth n rounds extra) tape₀ (Padded.width D.toTM2ComputableAux cap₀ time₀))
    (P₁ : ProgramLayout (arenaWidth n rounds extra) tape₁ (Padded.width C.toTM2ComputableAux cap₁ time₁))
    (w₀ : Template tape₀) (w₁ : Template tape₁) (word₀ word₁ : Str)
    (hLength₀ : word₀.length = w₀.length) (hLength₁ : word₁.length = w₁.length)
    (hTime₀ : D.time.eval w₀.length ≤ time₀) (hTime₁ : C.time.eval w₁.length ≤ time₁)
    (hCap₀ : w₀.length + time₀ * pushMax D.tm.m ≤ cap₀) (hCap₁ : w₁.length + time₁ * pushMax C.tm.m ≤ cap₁)
    (hWork : ∀ j, P₁.work j ∉ Set.range P₀.work) (hSource : ∀ j, P₁.source j ∉ Set.range P₀.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 →
      ((∀ j, x (P₀.work j) = false) ∧ instantiate (x ∘ P₀.source) w₀ = word₀) ∧
      ((∀ j, x (P₁.work j) = false) ∧ instantiate (x ∘ P₁.source) w₁ = word₁)) :
    ∃ s₀ s₁, s₀ ∘ Padded.outputWire D.toTM2ComputableAux cap₀ time₀ = paddedBank cap₀ (f₀ word₀) ∧
      s₁ ∘ Padded.outputWire C.toTM2ComputableAux cap₁ time₁ = paddedBank cap₁ (f₁ word₁) ∧
      ∀ y, let before := NativeWireGather.gatherBasis (S.layout i) y
      runLayered (S.programCircuit i D C cap₀ time₀ cap₁ time₁ P₀ P₁ w₀ w₁) ψ y =
        if before ∘ P₀.work = s₀ ∧ before ∘ P₁.work = s₁ then
          ψ (Steane.replaceBits P₀.work (Steane.replaceBits P₁.work before (fun _ => false)) (fun _ => false)) else 0 := by
  obtain ⟨s₀, s₁, hOut₀, hOut₁, hRun⟩ := programCircuit_pair_amplitudes D C P₀ P₁ w₀ w₁ word₀ word₁
    hLength₀ hLength₁ hTime₀ hTime₁ hCap₀ hCap₁ hWork hSource ψ hReady
  refine ⟨s₀, s₁, hOut₀, hOut₁, fun y => ?_⟩
  dsimp only
  rw [programCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
    circuit, NativeWireGather.run_circuit]
  exact hRun _

end MarkedFormatterPorts

end QSampVerif.HNTest.NativeLabel
