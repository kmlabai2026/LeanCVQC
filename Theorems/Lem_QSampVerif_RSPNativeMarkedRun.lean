import Theorems.Lem_QSampVerif_NativeMarkedKeepLayout
import Theorems.Lem_QSampVerif_RSPMarkedReplyFiber

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 650000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMarkedKeepLayout
open NativePacket (coreWire packetWire withPacket)

/-- Place the original reply step and its independent loader/report wires in
an arena shared by the whole marked source experiment. -/
structure MarkedReplyPorts {n : ℕ} (s : RoundStep n) (extra : ℕ) where
  tapeWidth : ℕ
  tape : Fin tapeWidth ↪ Fin extra
  report : Fin s.outW.length ↪ Fin extra
  disjoint : ∀ i j, tape i ≠ report j
  bank : MessageBank s.inW.length tapeWidth

namespace MarkedReplyPorts

private def splits (n tape report : ℕ) : Fin (n + tape + report) ≃ Fin n ⊕ (Fin tape ⊕ Fin report) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))

private def tailPlacement {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) :
    (Fin L.tapeWidth ⊕ Fin s.outW.length) ↪ Fin extra :=
  ⟨Sum.elim L.tape L.report, by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (L.tape.injective h)
    · exact (L.disjoint _ _ h).elim
    · exact (L.disjoint _ _ h.symm).elim
    · exact congrArg Sum.inr (L.report.injective h)⟩

private theorem arenaCore_ne_tail (n rounds extra : ℕ) (a : Fin n) (b : Fin extra) :
    arenaCore n rounds extra a ≠ arenaTail n rounds extra b := by
  intro h
  have hv : a.val = n + 326 * rounds + b.val := congrArg Fin.val h
  have ha := a.isLt
  omega

def placement {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) :
    Fin (n + L.tapeWidth + s.outW.length) ↪ Fin (arenaWidth n rounds extra) :=
  (splits n L.tapeWidth s.outW.length).toEmbedding.trans
    ⟨Sum.elim (arenaCore n rounds extra) (fun q => arenaTail n rounds extra (L.tailPlacement q)), by
      intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl ((arenaCore n rounds extra).injective h)
      · exact (arenaCore_ne_tail n rounds extra _ _ h).elim
      · exact (arenaCore_ne_tail n rounds extra _ _ h.symm).elim
      · exact congrArg Sum.inr (L.tailPlacement.injective ((arenaTail n rounds extra).injective h))⟩

private theorem splits_core (n tape report : ℕ) (i : Fin n) :
    splits n tape report (coreWire (n + tape) report (coreWire n tape i)) = .inl i := by
  rw [show coreWire (n + tape) report (coreWire n tape i) = (splits n tape report).symm (.inl i) by
    apply Fin.ext
    rfl, Equiv.apply_symm_apply]

theorem placement_core {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (i : Fin n) :
    L.placement rounds (coreWire (n + L.tapeWidth) s.outW.length (coreWire n L.tapeWidth i)) = arenaCore n rounds extra i := by
  change Sum.elim _ _ (splits n L.tapeWidth s.outW.length
    (coreWire (n + L.tapeWidth) s.outW.length (coreWire n L.tapeWidth i))) = _
  rw [splits_core]
  rfl

theorem placement_report {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (i : Fin s.outW.length) :
    L.placement rounds (packetWire (n + L.tapeWidth) s.outW.length i) = arenaTail n rounds extra (L.report i) := by
  have hSplit : splits n L.tapeWidth s.outW.length (packetWire (n + L.tapeWidth) s.outW.length i) = .inr (.inr i) := by
    rw [show packetWire (n + L.tapeWidth) s.outW.length i =
      (splits n L.tapeWidth s.outW.length).symm (.inr (.inr i)) by apply Fin.ext; rfl, Equiv.apply_symm_apply]
  change Sum.elim _ _ (splits n L.tapeWidth s.outW.length (packetWire (n + L.tapeWidth) s.outW.length i)) = _
  rw [hSplit]
  rfl

theorem placement_tape {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (i : Fin L.tapeWidth) :
    L.placement rounds (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i)) =
      arenaTail n rounds extra (L.tape i) := by
  have hSplit : splits n L.tapeWidth s.outW.length
      (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i)) = .inr (.inl i) := by
    rw [show coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i) =
      (splits n L.tapeWidth s.outW.length).symm (.inr (.inl i)) by apply Fin.ext; rfl,Equiv.apply_symm_apply]
  change Sum.elim _ _ (splits n L.tapeWidth s.outW.length
    (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth i))) = _
  rw [hSplit]
  rfl

/-- Every wire used by a placed reply lies in the original prover core or
its external message/report area. No per-attempt extraction bank is used. -/
theorem placement_mem_core_or_tail {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra)
    (rounds : ℕ) (j : Fin (n + L.tapeWidth + s.outW.length)) :
    L.placement rounds j ∈ Set.range (arenaCore n rounds extra) ∨
      L.placement rounds j ∈ Set.range (arenaTail n rounds extra) := by
  unfold placement
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  cases h : splits n L.tapeWidth s.outW.length j with
  | inl u => exact Or.inl ⟨u, rfl⟩
  | inr q => exact Or.inr ⟨L.tailPlacement q, rfl⟩

/-- A placed reply uses its declared local tape and reply banks on the
arena tail. All other wires it uses are in the original prover core. -/
theorem placement_mem_core_or_bank {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra)
    (rounds : ℕ) (j : Fin (n + L.tapeWidth + s.outW.length)) :
    L.placement rounds j ∈ Set.range (arenaCore n rounds extra) ∨
      L.placement rounds j ∈ Set.range (fun i => arenaTail n rounds extra (L.tape i)) ∨
      L.placement rounds j ∈ Set.range (fun i => arenaTail n rounds extra (L.report i)) := by
  unfold placement
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  cases h : splits n L.tapeWidth s.outW.length j with
  | inl u => exact Or.inl ⟨u,rfl⟩
  | inr q =>
    cases q with
    | inl t => exact Or.inr (Or.inl ⟨t,rfl⟩)
    | inr r => exact Or.inr (Or.inr ⟨r,rfl⟩)

def circuit {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) : Layered (arenaWidth n rounds extra) :=
  Steane.embedCircuit (L.placement rounds) (runtimeRecord s L.bank)

theorem circuit_fiber {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (msg : Str) (ψ : QState (arenaWidth n rounds extra)) (x : Qubits (arenaWidth n rounds extra))
    (φ : QState n) (tape : Qubits L.tapeWidth)
    (hInput : ∀ i, tape (L.bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, tape (L.bank.scratch j) = false)
    (hFiber : ∀ y, ψ (Steane.replaceBits (L.placement rounds) x y) = withPacket (withPacket φ tape) (fun _ => false) y) :
    let point := x ∘ L.placement rounds
    let raw := point ∘ packetWire (n + L.tapeWidth) s.outW.length
    runLayered (L.circuit rounds) ψ x =
      withPacket (response (some s) msg φ raw) tape (point ∘ coreWire (n + L.tapeWidth) s.outW.length) := by
  rw [circuit, Steane.runEmbedded_apply, funext hFiber]
  exact runtimeRecord_fiber s L.bank msg tape φ hInput hScratch _

end MarkedReplyPorts

/-- One literal attempted call runs its first public response, writes the
private selection and decoded labels, processes the mark, returns to the
original core, and then runs the fixed-round verifier's second reply slot. -/
structure MarkedRuntimeAttempt (n rounds extra : ℕ) where
  first : RoundStep n
  firstPorts : MarkedReplyPorts first extra
  second : RoundStep n
  secondPorts : MarkedReplyPorts second extra
  formatRecord : Layered (arenaWidth n rounds extra)
  anchor : Fin 9

/-- The original verifier saturates at the prover's submitted step list.
An omitted step is represented by the empty physical reply word. -/
def markedOriginalStep (P : Prover) (i : ℕ) : RoundStep P.n :=
  P.steps[i]?.getD ⟨[], [], []⟩

theorem markedOriginalStep_present (P : Prover) (i : ℕ) (s : RoundStep P.n)
    (h : P.steps[i]? = some s) : markedOriginalStep P i = s := by
  simp [markedOriginalStep, h]

theorem markedOriginalStep_absent_reply (P : Prover) (i : ℕ) (h : P.steps[i]? = none) :
    (markedOriginalStep P i).outW = [] := by simp [markedOriginalStep, h]

/-- Select the actual two prover rounds of this attempt, with the original
message ports and a private post-first-reply formatting program. -/
def MarkedRuntimeAttempt.ofProver (P : Prover) {rounds extra : ℕ} (i : Fin rounds)
    (first : MarkedReplyPorts (markedOriginalStep P (2 * i.val)) extra)
    (second : MarkedReplyPorts (markedOriginalStep P (2 * i.val + 1)) extra)
    (formatRecord : Layered (arenaWidth P.n rounds extra)) (anchor : Fin 9) : MarkedRuntimeAttempt P.n rounds extra :=
  ⟨markedOriginalStep P (2 * i.val), first, markedOriginalStep P (2 * i.val + 1), second, formatRecord, anchor⟩

namespace MarkedRuntimeAttempt

private theorem run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

def circuit {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) : Layered (arenaWidth n rounds extra) :=
  singletonLayers ((A.firstPorts.circuit rounds ++ A.formatRecord) ++
    placedCircuit (extra := extra) i A.second A.anchor ++ A.secondPorts.circuit rounds)

theorem circuit_valid {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) :
    ∀ l ∈ A.circuit i, LayerOk l := singletonLayers_layerOk _

theorem circuit_run {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds)
    (ψ : QState (arenaWidth n rounds extra)) :
    runLayered (A.circuit i) ψ =
      runLayered (A.secondPorts.circuit rounds)
        (runLayered (placedCircuit (extra := extra) i A.second A.anchor)
          (runLayered A.formatRecord (runLayered (A.firstPorts.circuit rounds) ψ))) := by
  rw [circuit, singletonLayers_run, run_append, run_append, run_append]

theorem circuit_numInstr {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) :
    numInstr (A.circuit i) = numInstr (runtimeRecord A.first A.firstPorts.bank) + numInstr A.formatRecord +
      numInstr (NativeMarkedKeepLayout.circuit A.second A.anchor) + numInstr (runtimeRecord A.second A.secondPorts.bank) := by
  have hAppend {m : ℕ} (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  simp only [circuit, singletonLayers_numInstr, hAppend, MarkedReplyPorts.circuit, placedCircuit,
    NativeRoutedLookup.embedCircuit_numInstr]

/-- The single coherent native run keeps the actual chronological order and
keeps its private tape and raw-answer registers coherent through the end. -/
def runCircuit {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) : Layered (arenaWidth n rounds extra) :=
  singletonLayers (prepass ++ (List.finRange rounds).flatMap (fun i => (A i).circuit i))

theorem runCircuit_valid {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) : ∀ l ∈ runCircuit A prepass, LayerOk l := singletonLayers_layerOk _

theorem runCircuit_run {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) (ψ : QState (arenaWidth n rounds extra)) :
    runLayered (runCircuit A prepass) ψ =
      (List.finRange rounds).foldl (fun φ i => runLayered ((A i).circuit i) φ) (runLayered prepass ψ) := by
  rw [runCircuit, singletonLayers_run, run_append]
  generalize runLayered prepass ψ = φ
  induction (List.finRange rounds) generalizing φ with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons, List.foldl_cons, run_append]
    exact ih _

/-- A uniform per-attempt resource bound gives the full coherent run's
resource bound, including the caller's private tape prepass. -/
theorem runCircuit_size_le {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass : Layered (arenaWidth n rounds extra)) (bound : ℕ)
    (hBound : ∀ i, numInstr ((A i).circuit i) ≤ bound) :
    numInstr (runCircuit A prepass) ≤ numInstr prepass + rounds * bound := by
  have hAppend {m : ℕ} (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hList (l : List (Fin rounds)) : numInstr (l.flatMap fun i => (A i).circuit i) ≤ l.length * bound := by
    induction l with
    | nil => simp [numInstr]
    | cons i l ih =>
      simp only [List.flatMap_cons, hAppend, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hBound i) ih).trans_eq (Nat.add_comm ..)
  rw [runCircuit, singletonLayers_numInstr, hAppend]
  have hFin := hList (List.finRange rounds)
  rw [List.length_finRange] at hFin
  exact Nat.add_le_add_left hFin _

/-- Finish the coherent source run with a native score and counter readout.
The resulting circuit is a valid zero-input quantum distinguisher. -/
def distinguisher {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) : QDistinguisher where
  n := arenaWidth n rounds extra
  inW := []
  circ := singletonLayers (runCircuit A prepass ++ finish)
  outWire := output

theorem distinguisher_valid {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) :
    (distinguisher A prepass finish output).Valid := ⟨List.nodup_nil, singletonLayers_layerOk _⟩

theorem distinguisher_accept {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) (packet : Option Str) :
    (distinguisher A prepass finish output).accept packet =
      ∑ x : Qubits (arenaWidth n rounds extra),
        if x output then ‖runLayered finish ((List.finRange rounds).foldl
          (fun φ i => runLayered ((A i).circuit i) φ) (runLayered prepass (zeroState (arenaWidth n rounds extra)))) x‖ ^ 2 else 0 := by
  have hNoInput : loadX ([] : List (Fin (arenaWidth n rounds extra))) (padEnc (encOpt packet))
      (zeroState (arenaWidth n rounds extra)) = zeroState (arenaWidth n rounds extra) := by
    funext x
    simp [loadX, xmask]
  simp only [QDistinguisher.accept, distinguisher, hNoInput, singletonLayers_run, run_append, runCircuit_run]
  rfl

theorem distinguisher_size_le {n rounds extra : ℕ} (A : Fin rounds → MarkedRuntimeAttempt n rounds extra)
    (prepass finish : Layered (arenaWidth n rounds extra)) (output : Fin (arenaWidth n rounds extra)) (bound : ℕ)
    (hBound : ∀ i, numInstr ((A i).circuit i) ≤ bound) :
    (distinguisher A prepass finish output).size ≤
      arenaWidth n rounds extra + numInstr prepass + rounds * bound + numInstr finish + 1 := by
  have h := runCircuit_size_le A prepass bound hBound
  have hAppend (a b : Layered (arenaWidth n rounds extra)) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  simp only [distinguisher, QDistinguisher.size, List.length_nil, Nat.add_zero, singletonLayers_numInstr, hAppend]
  omega

end MarkedRuntimeAttempt

end QSampVerif.HNTest.NativeLabel
