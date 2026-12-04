import Theorems.Lem_QSampVerif_RSPNativeScheduledFormatter
import Theorems.Lem_QSampVerif_RSPNativeMarkedAbortCarry
import Theorems.Lem_QSampVerif_SourceMarkedExpectedSide

set_option autoImplicit false
set_option maxRecDepth 4600
set_option maxHeartbeats 500000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity SourceMarkNativeTicket NativeMarkedKeepLayout
open NativeTapeTemplate Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The active and missing controls and the required G/B side, in their
physical order. A test or surplus call uses the inactive record. -/
def markedPolicyRecord (right : Bool) (policy : SourceSubstitution SourceDefectFamily) : Qubits 3 :=
  match policy with
  | .abort => ![false,true,false]
  | .paired family => ![true,false,expectedBadSide right (some family)]
  | .real | .ideal => ![false,false,false]

/-- The three controls come from the exact stopped substitution policy.
The original mark is read before the current attempt is counted. -/
theorem markedPolicyRecord_polytime (right : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ prior budget marked family, f (rspMarkedPolicyWord prior budget marked family) =
        List.ofFn (markedPolicyRecord right (sourceSubstitution prior budget marked family)) :=
  rspMarkedPolicyFunction_polytime (List.ofFn ∘ markedPolicyRecord right)

private def markedPolicyWire : Fin 3 ↪ NativeMarkedOutcome.Wire :=
  ⟨![.active,.missing,.expectedBad], by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | cases h⟩

/-- The machine outputs feed the exact private controls of the current
physical extraction, failure and conditional abort. -/
def markedPolicyTarget (n rounds extra : ℕ) (i : Fin rounds) :
    Fin 3 ↪ Fin (arenaWidth n rounds extra) :=
  markedPolicyWire.trans ((outcome n).trans (attemptPlacement n rounds extra i))

theorem markedPolicyTarget_active (n rounds extra : ℕ) (i : Fin rounds) :
    markedPolicyTarget n rounds extra i 0 = attemptPlacement n rounds extra i ((defect n).record (.inl 0)) := rfl

theorem markedPolicyTarget_missing (n rounds extra : ℕ) (i : Fin rounds) :
    markedPolicyTarget n rounds extra i 1 = attemptPlacement n rounds extra i (outcome n .missing) := rfl

theorem markedPolicyTarget_expectedBad (n rounds extra : ℕ) (i : Fin rounds) :
    markedPolicyTarget n rounds extra i 2 = attemptPlacement n rounds extra i (outcome n .expectedBad) := rfl

theorem markedPolicyTarget_cases {n rounds extra : ℕ} (i : Fin rounds) (j : Fin 3) :
    ∃ w : NativeMarkedOutcome.Wire, (w = .active ∨ w = .missing ∨ w = .expectedBad) ∧
      markedPolicyTarget n rounds extra i j = attemptPlacement n rounds extra i (outcome n w) := by
  fin_cases j
  · exact ⟨.active,Or.inl rfl,rfl⟩
  · exact ⟨.missing,Or.inr (Or.inl rfl),rfl⟩
  · exact ⟨.expectedBad,Or.inr (Or.inr rfl),rfl⟩

def markedPolicyGather {n rounds extra : ℕ} (i : Fin rounds) (port : Fin 3 ↪ Fin extra) :
    NativeWireGather.Layout (arenaWidth n rounds extra) 3 3 where
  input := port.trans (arenaTail n rounds extra)
  output := markedPolicyTarget n rounds extra i
  disjoint j k h := arenaTail_off_attempt n rounds extra i (port j)
    ⟨outcome n (markedPolicyWire k),h.symm⟩
  route := some

noncomputable def markedPolicyProgramCircuit {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) : Layered (arenaWidth n rounds extra) :=
  programCircuit M cap time P w ++ NativeWireGather.circuit (markedPolicyGather i port)

theorem markedPolicyProgramCircuit_target_record {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) {l : List (Instr (arenaWidth n rounds extra))}
    (hl : l ∈ markedPolicyProgramCircuit i port M P w) {g : Instr (arenaWidth n rounds extra)} (hg : g ∈ l)
    {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range P.work ∨ u ∈ Set.range (markedPolicyTarget n rounds extra i) := by
  rcases List.mem_append.mp hl with hl | hl
  · exact Or.inl (programCircuit_target_mem M _ _ P w hl hg hu)
  · exact Or.inr (gather_target_mem (markedPolicyGather i port) hl hg hu)

theorem markedPolicyProgramCircuit_target_mem {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) {l : List (Instr (arenaWidth n rounds extra))}
    (hl : l ∈ markedPolicyProgramCircuit i port M P w) {g : Instr (arenaWidth n rounds extra)} (hg : g ∈ l)
    {u : Fin (arenaWidth n rounds extra)} (hu : historyMixingWire g = some u) :
    u ∈ Set.range P.work ∨ u ∈ Set.range (attemptPlacement n rounds extra i) := by
  rcases markedPolicyProgramCircuit_target_record i port M P w hl hg hu with h | ⟨j,hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨outcome n (markedPolicyWire j),hj⟩

/-- Active, missing and expected-side controls lie outside the local
extraction chart. The policy computation never modifies that chart. -/
theorem markedPolicyProgramCircuit_chartTarget_free {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) (j : Fin (regularTagWidth n))
    (hOff : attemptPlacement n rounds extra i ((defect n).data j) ∉ Set.range P.work) :
    ∀ l ∈ markedPolicyProgramCircuit i port M P w, ∀ g ∈ l,
      historyMixingWire g ≠ some (attemptPlacement n rounds extra i ((defect n).data j)) := by
  intro l hl g hg he
  rcases List.mem_append.mp hl with hProgram | hGather
  · exact hOff (programCircuit_target_mem M _ _ P w hProgram hg he)
  · obtain ⟨k,hk⟩ := gather_target_mem (markedPolicyGather i port) hGather hg he
    have hk' : outcome n (markedPolicyWire k) = (defect n).data j :=
      (attemptPlacement n rounds extra i).injective hk
    have hWire : markedPolicyWire k ≠ .good := by fin_cases k <;> decide
    exact (kept n).outcomeOff _ hWire ⟨j,hk'.symm⟩

/-- The installed controls are exact on every occupied fiber, even when
the original raw reply and the prover's quantum state are entangled. -/
theorem markedPolicyProgramCircuit_records {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) (word : Str) (right : Bool) (policy : SourceSubstitution SourceDefectFamily)
    (hFit : 3 ≤ cap) (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ time)
    (hCap : w.length + time * pushMax M.tm.m ≤ cap) (hOutput : f word = List.ofFn (markedPolicyRecord right policy))
    (hPort : markedProgramRecordPorts M P hFit = port.trans (arenaTail n rounds extra))
    (hOff : ∀ j, markedPolicyTarget n rounds extra i j ∉ Set.range P.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 → ((∀ j, x (P.work j) = false) ∧ instantiate (x ∘ P.source) w = word) ∧
      ∀ j, x (markedPolicyTarget n rounds extra i j) = false)
    (y : Qubits (arenaWidth n rounds extra)) (hy : runLayered (markedPolicyProgramCircuit i port M P w) ψ y ≠ 0) :
    y ∘ markedPolicyTarget n rounds extra i = markedPolicyRecord right policy := by
  let G := markedPolicyGather (n := n) i port
  let z := NativeWireGather.gatherBasis G y
  have hZ : runLayered (programCircuit M cap time P w) ψ z ≠ 0 := by
    rwa [markedPolicyProgramCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
      NativeWireGather.run_circuit] at hy
  obtain ⟨hRead,a,ha,hSame⟩ := markedProgramRecord_support M P hFit w word _ hLength hTime hCap hOutput ψ
    (fun x hx => (hReady x hx).1) z hZ
  rw [hPort] at hRead
  funext j
  have hBlank : z (G.output j) = false := (hSame _ (hOff j)).trans ((hReady a ha).2 j)
  have hControl : NativeWireGather.gathered G z j = markedPolicyRecord right policy j := congrFun hRead j
  have hGather := NativeWireGather.gatherBasis_output G z j
  rw [show NativeWireGather.gatherBasis G z = y from NativeWireGather.gatherBasis_involution G y, hBlank,
    Bool.false_xor, hControl] at hGather
  exact hGather

/-- Each occupied outcome receives the stopped controls computed from
its own protected tape and original attempt type. -/
theorem markedPolicyProgramCircuit_occupied {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) (right : Bool) (policy : Qubits (arenaWidth n rounds extra) → SourceSubstitution SourceDefectFamily)
    (hFit : 3 ≤ cap) (hTime : M.time.eval w.length ≤ time) (hCap : w.length + time * pushMax M.tm.m ≤ cap)
    (hPort : markedProgramRecordPorts M P hFit = port.trans (arenaTail n rounds extra))
    (hOff : ∀ j, markedPolicyTarget n rounds extra i j ∉ Set.range P.work)
    (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 → (∀ j, x (P.work j) = false) ∧ ∀ j, x (markedPolicyTarget n rounds extra i j) = false)
    (hOutput : ∀ x, ψ x ≠ 0 → f (instantiate (x ∘ P.source) w) = List.ofFn (markedPolicyRecord right (policy x)))
    (y : Qubits (arenaWidth n rounds extra)) (hy : runLayered (markedPolicyProgramCircuit i port M P w) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      (∀ j, j ∉ Set.range P.work → j ∉ Set.range (markedPolicyTarget n rounds extra i) → y j = x j) ∧
      y ∘ markedPolicyTarget n rounds extra i = markedPolicyRecord right (policy x) := by
  let G := markedPolicyGather (n := n) i port
  let z := NativeWireGather.gatherBasis G y
  have hZ : runLayered (programCircuit M cap time P w) ψ z ≠ 0 := by
    rwa [markedPolicyProgramCircuit, show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
      NativeWireGather.run_circuit] at hy
  let x := Steane.replaceBits P.work z (fun _ => false)
  obtain ⟨hx,hSame,hRead⟩ := markedProgramRecord_occupied M P hFit w (markedPolicyRecord right ∘ policy)
    hTime hCap ψ (fun x hx => (hReady x hx).1) hOutput z hZ
  rw [hPort] at hRead
  refine ⟨x,hx,?_,?_⟩
  · intro j hj hu
    exact (NativeWireGather.gatherBasis_outside G y j hu).symm.trans (hSame j hj)
  · funext j
    have hBlank : z (G.output j) = false := (hSame _ (hOff j)).trans ((hReady x hx).2 j)
    have hControl : NativeWireGather.gathered G z j = markedPolicyRecord right (policy x) j := congrFun hRead j
    have hGather := NativeWireGather.gatherBasis_output G z j
    rw [show NativeWireGather.gatherBasis G z = y from NativeWireGather.gatherBasis_involution G y,
      hBlank,Bool.false_xor,hControl] at hGather
    exact hGather

/-- On one fixed original raw history, running the policy loader
exactly extends its basis record while retaining every payload amplitude. -/
theorem markedPolicyProgramCircuit_amplitude {n rounds extra tape cap time : ℕ} {f : Str → Str}
    (i : Fin rounds) (port : Fin 3 ↪ Fin extra) (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ r, Fintype (M.tm.Γ r)] (P : ProgramLayout (arenaWidth n rounds extra) tape (Padded.width M.toTM2ComputableAux cap time))
    (w : Template tape) (word : Str) (hLength : word.length = w.length) (hTime : M.time.eval w.length ≤ time)
    (hCap : w.length + time * pushMax M.tm.m ≤ cap) (ψ : QState (arenaWidth n rounds extra))
    (hReady : ∀ x, ψ x ≠ 0 → (∀ j, x (P.work j) = false) ∧ instantiate (x ∘ P.source) w = word) :
    ∃ s, s ∘ Padded.outputWire M.toTM2ComputableAux cap time = paddedBank cap (f word) ∧
      ∀ y, let before := NativeWireGather.gatherBasis (markedPolicyGather i port) y
      runLayered (markedPolicyProgramCircuit i port M P w) ψ y =
        if before ∘ P.work = s then ψ (Steane.replaceBits P.work before (fun _ => false)) else 0 := by
  obtain ⟨s,hOutput,hRun⟩ := programCircuit_amplitudes M P w word hLength hTime hCap ψ hReady
  refine ⟨s,hOutput,fun y => ?_⟩
  dsimp only
  rw [markedPolicyProgramCircuit,show ∀ (a b : Layered (arenaWidth n rounds extra)) φ,
    runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
    NativeWireGather.run_circuit]
  exact hRun _

end QSampVerif.HNTest.NativeLabel
