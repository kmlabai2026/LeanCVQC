import Definitions.Def_QSampVerif_QFHEScheme
import Theorems.Lem_QSampVerif_NativeProgramCode
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity

variable {m n gates reports : ℕ}

private abbrev gateData (n gates : ℕ) : Fin n ↪ Fin (NativeProgramCode.width n gates) :=
  NativeProgramInterpreter.dataWire n gates (NativeProgramCode.recordWidth n)

private abbrev readData (n reports : ℕ) : Fin n ↪ Fin (NativeProgrammableReadout.width n reports) :=
  (Fin.castAddEmb reports).trans (NativeProgramInterpreter.dataWire (n + reports) reports n)

/-- The instruction interpreter and report interpreter share precisely their data
wires. Their program records, scratch and report wires are separate. -/
structure Layout (m n gates reports : ℕ) where
  program : Fin (NativeProgramCode.width n gates) ↪ Fin m
  readout : Fin (NativeProgrammableReadout.width n reports) ↪ Fin m
  dataAgreement : ∀ i, program (gateData n gates i) = readout (readData n reports i)
  disjointBanks : ∀ g r, program g = readout r → ∃ i, g = gateData n gates i ∧ r = readData n reports i

/-- Physical width of the two interpreters, with the common data bank counted once. -/
abbrev width (n gates reports : ℕ) :=
  NativeProgramCode.width n gates + (NativeProgrammableReadout.width n reports - n)

/-- Canonical placement of the common data followed by the two disjoint workspaces. -/
def contiguous (n gates reports : ℕ) : Layout (width n gates reports) n gates reports where
  program := Fin.castLEEmb (Nat.le_add_right ..)
  readout :=
    { toFun := fun j => ⟨if j.val < n then j.val else j.val + (NativeProgramCode.width n gates - n), by
        have h := j.isLt
        have hG : n ≤ NativeProgramCode.width n gates := by
          change n ≤ n + gates * NativeProgramCode.recordWidth n + NativeProgramCode.recordWidth n + 5
          omega
        have hR : n ≤ NativeProgrammableReadout.width n reports := by
          change n ≤ n + reports + reports * n + n + 5
          omega
        unfold width
        split <;> omega⟩
      inj' := by
        intro i j he
        have h := congrArg Fin.val he
        change (if i.val < n then i.val else i.val + (NativeProgramCode.width n gates - n)) =
          (if j.val < n then j.val else j.val + (NativeProgramCode.width n gates - n)) at h
        apply Fin.ext
        split at h <;> split at h <;> omega }
  dataAgreement i := by
    apply Fin.ext
    change i.val = (if i.val < n then i.val else i.val + (NativeProgramCode.width n gates - n))
    rw [if_pos i.isLt]
  disjointBanks g r he := by
    have h := congrArg Fin.val he
    change g.val = (if r.val < n then r.val else r.val + (NativeProgramCode.width n gates - n)) at h
    by_cases hr : r.val < n
    · rw [if_pos hr] at h
      exact ⟨⟨r.val, hr⟩, Fin.ext h, Fin.ext rfl⟩
    · rw [if_neg hr] at h
      have hg := g.isLt
      omega

/-- Shared quantum data register. -/
def dataWire (L : Layout m n gates reports) : Fin n ↪ Fin m :=
  (gateData n gates).trans L.program

/-- Fixed ordered ciphertext report wires. -/
def reportWire (L : Layout m n gates reports) : Fin reports ↪ Fin m :=
  (NativeProgrammableReadout.report n reports).trans L.readout

/-- The circuit reads its immutable gate records, then reads the immutable
report-address records and routes the selected data into the report bank. -/
def circuit (L : Layout m n gates reports) : Layered m :=
  Steane.embedCircuit L.program (NativeProgramCode.circuit n gates) ++
    Steane.embedCircuit L.readout (NativeProgrammableReadout.circuit n reports)

def gateDirty (L : Layout m n gates reports) (x : Qubits m) : Prop :=
  NativeProgramInterpreter.dirty (n := n) (slots := gates) (bits := NativeProgramCode.recordWidth n) (x ∘ L.program)

def readoutDirty (L : Layout m n gates reports) (x : Qubits m) : Prop :=
  NativeProgramInterpreter.dirty (n := n + reports) (slots := reports) (bits := n) (x ∘ L.readout)

def reportDirty (L : Layout m n gates reports) (x : Qubits m) : Prop :=
  ∃ r, x (reportWire L r) = true

/-- The native gate program encoded on the immutable instruction slots. -/
def hasGateCode (L : Layout m n gates reports) (word : List (Instr n)) (x : Qubits m) : Prop :=
  ∀ s, NativeProgramInterpreter.readRecord (n := n) (x ∘ L.program) s = NativeProgramCode.slotCode word gates s

/-- The optional output address for each measured slot is a runtime program field. -/
def hasReadout (L : Layout m n gates reports) (route : Fin reports → Option (Fin n)) (x : Qubits m) : Prop :=
  ∀ s, NativeProgramInterpreter.readRecord (n := n + reports) (x ∘ L.readout) s =
    NativeProgrammableReadout.address (route s)

private theorem readout_outside_data (L : Layout m n gates reports)
    (r : Fin (NativeProgrammableReadout.width n reports)) (hr : n ≤ r.val) :
    ¬∃ i, dataWire L i = L.readout r := by
  rintro ⟨i, he⟩
  have he' : L.readout (readData n reports i) = L.readout r :=
    (L.dataAgreement i).symm.trans he
  have hv := congrArg Fin.val (L.readout.injective he')
  change i.val = r.val at hv
  exact Nat.not_lt_of_ge hr (hv ▸ i.isLt)

private theorem report_outside_program (L : Layout m n gates reports) (s : Fin reports) :
    ∀ j, reportWire L s ≠ L.program j := by
  intro j he
  obtain ⟨i, _, hi⟩ := L.disjointBanks j _ he.symm
  have hv := congrArg Fin.val hi
  change n + s.val = i.val at hv
  have h := i.isLt
  omega

private theorem restrict_replace {k m : ℕ} (e : Fin k ↪ Fin m) (x : Qubits m) (y : Qubits k) :
    Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside e x y)

private theorem replace_nested {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m) (x : Qubits m)
    (y : Qubits k) :
    Steane.replaceBits f x (Steane.replaceBits e (x ∘ f) y) = Steane.replaceBits (e.trans f) x y := by
  funext j
  by_cases h₁ : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h₁
    rw [Steane.replaceBits_inside]
    by_cases h₂ : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := h₂
      exact (Steane.replaceBits_inside _ _ _ a).trans (Steane.replaceBits_inside (e.trans f) x y a).symm
    · have h₃ : ¬∃ a, (e.trans f) a = f i := fun ⟨a, ha⟩ => h₂ ⟨a, f.injective ha⟩
      rw [Steane.replaceBits_outside _ _ _ _ h₂, Steane.replaceBits_outside _ _ _ _ h₃]
      rfl
  · have he : ¬∃ a, (e.trans f) a = j := fun ⟨a, ha⟩ => h₁ ⟨e a, ha⟩
    rw [Steane.replaceBits_outside _ _ _ _ h₁, Steane.replaceBits_outside _ _ _ _ he]

private theorem runLayer_zero {n : ℕ} (l : List (Instr n)) : runLayer l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    have hZero : g.apply (fun _ => 0) = fun _ => 0 := by
      cases g <;> funext x <;> simp [Instr.apply, apply1, cnotState]
    simpa only [runLayer, List.foldl_cons, hZero] using ih

private theorem run_program (L : Layout m n gates reports) (word : List (Instr n)) (hWord : word.length ≤ gates)
    (ψ : QState m) (hψ : ∀ x, gateDirty L x → ψ x = 0) (x : Qubits m)
    (hx : ¬gateDirty L x) (hCode : hasGateCode L word x) :
    runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ x =
      runLayer word (fun y => ψ (Steane.replaceBits (dataWire L) x y)) (x ∘ dataWire L) := by
  rw [Steane.runEmbedded_apply]
  have hFiber (y : Qubits (NativeProgramCode.width n gates))
      (hy : NativeProgramInterpreter.dirty (n := n) (slots := gates) (bits := NativeProgramCode.recordWidth n) y) :
      ψ (Steane.replaceBits L.program x y) = 0 :=
    hψ _ (by simpa only [gateDirty, restrict_replace] using hy)
  rw [NativeProgramCode.run_word word hWord _ hFiber _ hx hCode]
  simp only [replace_nested]
  rfl

private theorem run_program_preserve (L : Layout m n gates reports) (ψ : QState m)
    (hψ : ∀ x, gateDirty L x → ψ x = 0) (P : Qubits m → Prop)
    (hP : ∀ x y, P x → P (Steane.replaceBits (dataWire L) x y)) (hSupport : ∀ x, P x → ψ x = 0)
    (x : Qubits m) (hx : P x) :
    runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ x = 0 := by
  classical
  rw [Steane.runEmbedded_apply]
  have hFiber (y : Qubits (NativeProgramCode.width n gates))
      (hy : NativeProgramInterpreter.dirty (n := n) (slots := gates) (bits := NativeProgramCode.recordWidth n) y) :
      ψ (Steane.replaceBits L.program x y) = 0 :=
    hψ _ (by simpa only [gateDirty, restrict_replace] using hy)
  by_cases hG : gateDirty L x
  · unfold NativeProgramCode.circuit
    exact NativeProgramInterpreter.circuit_clean _ _ hFiber _ hG
  · unfold NativeProgramCode.circuit
    rw [NativeProgramInterpreter.run_circuit _ _ hFiber _ hG]
    simp only [replace_nested]
    have hZero : (fun y => ψ (Steane.replaceBits ((gateData n gates).trans L.program) x y)) = fun _ => 0 :=
      funext fun y => hSupport _ (hP x y hx)
    rw [hZero, runLayer_zero]

private theorem data_changes_keep_readoutDirty (L : Layout m n gates reports) (x : Qubits m) (y : Qubits n) :
    readoutDirty L x → readoutDirty L (Steane.replaceBits (dataWire L) x y) := by
  have hW (j : Fin (NativeProgrammableReadout.width n reports)) (hj : n ≤ j.val) :
      Steane.replaceBits (dataWire L) x y (L.readout j) = x (L.readout j) :=
    Steane.replaceBits_outside _ _ _ _ (readout_outside_data L j hj)
  have hZero := hW (NativeProgramInterpreter.zeroWire (n + reports) reports n)
    (by change n ≤ n + reports + reports * n + n + 3; omega)
  have hSelect := hW (NativeProgramInterpreter.selectionWire (n + reports) reports n)
    (by change n ≤ n + reports + reports * n; omega)
  have hCarry (i : Fin (n + 2)) := hW (NativeProgramInterpreter.carryWire (n + reports) reports n i)
    (by change n ≤ n + reports + reports * n + 1 + i.val; omega)
  simp only [readoutDirty, NativeProgramInterpreter.dirty, Function.comp_apply, hZero, hSelect, hCarry, imp_self]

private theorem data_changes_keep_reportDirty (L : Layout m n gates reports) (x : Qubits m) (y : Qubits n) :
    reportDirty L x → reportDirty L (Steane.replaceBits (dataWire L) x y) := by
  intro hx
  obtain ⟨s, hs⟩ := hx
  have hfree := readout_outside_data L (NativeProgrammableReadout.report n reports s)
    (by change n ≤ n + s.val; omega)
  exact ⟨s, (Steane.replaceBits_outside _ _ _ _ hfree).trans hs⟩

/-- Exact combined gate and ciphertext-readout semantics. Readout amplitudes are
the gate-word amplitudes in the requested data fiber, at the correct report. -/
theorem run_circuit (L : Layout m n gates reports)
    (word : List (Instr n)) (hWord : word.length ≤ gates) (route : Fin reports → Option (Fin n))
    (ψ : QState m) (hGate : ∀ x, gateDirty L x → ψ x = 0)
    (hReadout : ∀ x, readoutDirty L x → ψ x = 0) (hReport : ∀ x, reportDirty L x → ψ x = 0)
    (x : Qubits m) (hxG : ¬gateDirty L x) (hxR : ¬readoutDirty L x)
    (hgCode : hasGateCode L word x) (hrCode : hasReadout L route x) :
    runLayered (circuit L) ψ x =
      if x ∘ reportWire L = NativeProgrammableReadout.routedValue route (x ∘ L.readout) then
        runLayer word
          (fun y => ψ (Steane.replaceBits (dataWire L)
            (Steane.replaceBits (reportWire L) x (fun _ => false)) y))
          (x ∘ dataWire L)
      else 0 := by
  classical
  let η := runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ
  have hηR : ∀ z, readoutDirty L z → η z = 0 :=
    run_program_preserve L ψ hGate _ (data_changes_keep_readoutDirty L) hReadout
  have hηReport : ∀ z, reportDirty L z → η z = 0 :=
    run_program_preserve L ψ hGate _ (data_changes_keep_reportDirty L) hReport
  rw [circuit, show ∀ (a b : Layered m), runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from
    fun _ _ => List.foldl_append .., Steane.runEmbedded_apply]
  have hFiber (z : Qubits (NativeProgrammableReadout.width n reports))
      (hz : NativeProgramInterpreter.dirty (n := n + reports) (slots := reports) (bits := n) z) :
      η (Steane.replaceBits L.readout x z) = 0 :=
    hηR _ (by simpa only [readoutDirty, restrict_replace] using hz)
  have hFiberReport (z : Qubits (NativeProgrammableReadout.width n reports))
      (hz : ∃ s, z (NativeProgrammableReadout.report n reports s) = true) :
      η (Steane.replaceBits L.readout x z) = 0 := by
    obtain ⟨s, hs⟩ := hz
    exact hηReport _ ⟨s, (Steane.replaceBits_inside _ _ _ _).trans hs⟩
  change runLayered (NativeProgrammableReadout.circuit n reports)
    (fun z => η (Steane.replaceBits L.readout x z)) (x ∘ L.readout) = _
  rw [NativeProgrammableReadout.run_circuit_cleanReport route _ hFiber hFiberReport _ hxR hrCode, replace_nested]
  let clear := Steane.replaceBits (reportWire L) x (fun _ => false)
  have hInputs : clear ∘ L.program = x ∘ L.program := by
    funext j
    exact Steane.replaceBits_outside (reportWire L) x (fun _ => false) (L.program j)
      (fun ⟨s, hs⟩ => report_outside_program L s j hs)
  have hClearGate : ¬gateDirty L clear := by simpa only [gateDirty, hInputs] using hxG
  have hClearCode : hasGateCode L word clear := by simpa only [hasGateCode, hInputs] using hgCode
  have hData : clear ∘ dataWire L = x ∘ dataWire L := funext (fun i => congrFun hInputs (gateData n gates i))
  change (if x ∘ reportWire L = NativeProgrammableReadout.routedValue route (x ∘ L.readout) then η clear else 0) = _
  rw [show η clear = _ from run_program L word hWord ψ hGate clear hClearGate hClearCode, hData]

/-- The ordered quantum data and report wires which the readout may change. -/
def readoutMutable (L : Layout m n gates reports) : Fin (n + reports) ↪ Fin m :=
  (NativeProgramInterpreter.dataWire (n + reports) reports n).trans L.readout

/-- The complete interpreter preserves every support constraint invariant under
changes of its data and report registers, including immutable program records. -/
theorem circuit_preserves_support (L : Layout m n gates reports) (ψ : QState m)
    (hGate : ∀ x, gateDirty L x → ψ x = 0) (hReadout : ∀ x, readoutDirty L x → ψ x = 0)
    (outside : Qubits m → Prop)
    (hData : ∀ x y, outside x → outside (Steane.replaceBits (dataWire L) x y))
    (hReport : ∀ x y, outside x → outside (Steane.replaceBits (readoutMutable L) x y))
    (hψ : ∀ x, outside x → ψ x = 0)
    (x : Qubits m) (hx : outside x) : runLayered (circuit L) ψ x = 0 := by
  classical
  let η := runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ
  have hηR : ∀ z, readoutDirty L z → η z = 0 :=
    run_program_preserve L ψ hGate _ (data_changes_keep_readoutDirty L) hReadout
  have hη : ∀ z, outside z → η z = 0 := run_program_preserve L ψ hGate outside hData hψ
  change runLayered _ _ _ = _
  rw [circuit, show ∀ (a b : Layered m), runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from
    fun _ _ => List.foldl_append .., Steane.runEmbedded_apply]
  let ξ := fun y => η (Steane.replaceBits L.readout x y)
  have hξ (y : Qubits (NativeProgrammableReadout.width n reports))
      (hy : NativeProgramInterpreter.dirty (n := n + reports) (slots := reports) (bits := n) y) : ξ y = 0 :=
    hηR _ (by simpa only [readoutDirty, restrict_replace] using hy)
  change runLayered (NativeProgrammableReadout.circuit n reports) ξ (x ∘ L.readout) = 0
  by_cases hBad : readoutDirty L x
  · exact NativeProgramInterpreter.circuit_clean _ ξ hξ _ hBad
  · unfold NativeProgrammableReadout.circuit
    rw [NativeProgramInterpreter.run_circuit _ ξ hξ _ hBad]
    have hz : (fun y => ξ (Steane.replaceBits (NativeProgramInterpreter.dataWire (n + reports) reports n)
        (x ∘ L.readout) y)) = fun _ => 0 := by
      funext y
      dsimp only [ξ]
      rw [replace_nested]
      exact hη _ (hReport x y hx)
    rw [hz, runLayer_zero]

theorem circuit_valid (L : Layout m n gates reports) : ∀ l ∈ circuit L, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (NativeProgramCode.circuit_valid _ _) _ hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (NativeProgrammableReadout.circuit_valid _ _) _ hl

theorem circuit_numInstr (L : Layout m n gates reports) :
    numInstr (circuit L) = numInstr (NativeProgramCode.circuit n gates) +
      numInstr (NativeProgrammableReadout.circuit n reports) := by
  have h (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [circuit, h, NativeRoutedLookup.embedCircuit_numInstr, NativeRoutedLookup.embedCircuit_numInstr]

/-- The bounded instruction word for a published Eval circuit, using the initial
data wires and leaving the extra allocated data wires available. -/
def evalWord (E : EvalCircuit) (hFit : E.N ≤ n) : List (Instr n) :=
  E.circ.flatten.map (Steane.embedInstr (Fin.castLEEmb hFit))

/-- The ordered output-wire code for Eval, with no address in the unused report slots. -/
def evalRoute (reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) : Fin reports → Option (Fin n) :=
  fun s => (E.outW[s.val]?).map (Fin.castLEEmb hFit)

private theorem evalRoute_correct (L : Layout m n gates reports) (E : EvalCircuit) (hFit : E.N ≤ n)
    (x : Qubits m) (s : Fin reports) :
    NativeProgrammableReadout.routedValue (evalRoute reports E hFit) (x ∘ L.readout) s =
      ((E.outW[s.val]?).map (x ∘ ((Fin.castLEEmb hFit).trans (dataWire L)))).getD false := by
  change (((E.outW[s.val]?).map (Fin.castLEEmb hFit)).map
    (fun j => x (L.readout (readData n reports j)))).getD false = _
  cases h : E.outW[s.val]? with
  | none => rfl
  | some j =>
    change x (L.readout (readData n reports (Fin.castLEEmb hFit j))) =
      x (L.program (gateData n gates (Fin.castLEEmb hFit j)))
    rw [← L.dataAgreement]

/-- A fixed padded Eval circuit computes the same amplitudes as the original
homomorphic Eval instruction word, with its exact ordered output measurement.
Unused ciphertext slots have false values. -/
theorem run_eval (L : Layout m n gates reports) (E : EvalCircuit) (hFit : E.N ≤ n)
    (hGates : E.circ.flatten.length ≤ gates) (ψ : QState m)
    (hGate : ∀ x, gateDirty L x → ψ x = 0)
    (hReadout : ∀ x, readoutDirty L x → ψ x = 0) (hReport : ∀ x, reportDirty L x → ψ x = 0)
    (x : Qubits m) (hxG : ¬gateDirty L x) (hxR : ¬readoutDirty L x)
    (hgCode : hasGateCode L (evalWord E hFit) x) (hrCode : hasReadout L (evalRoute reports E hFit) x) :
    let e := (Fin.castLEEmb hFit).trans (dataWire L)
    runLayered (circuit L) ψ x =
      if x ∘ reportWire L = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false then
        runLayered E.circ (fun y => ψ (Steane.replaceBits e
          (Steane.replaceBits (reportWire L) x (fun _ => false)) y)) (x ∘ e)
      else 0 := by
  classical
  dsimp only
  have hLen : (evalWord E hFit).length ≤ gates := by simpa only [evalWord, List.length_map] using hGates
  rw [run_circuit L (evalWord E hFit) hLen (evalRoute reports E hFit) ψ hGate hReadout hReport x hxG hxR hgCode hrCode]
  have hRoute := funext (evalRoute_correct L E hFit x)
  rw [hRoute]
  let e := Fin.castLEEmb hFit
  let cleared := Steane.replaceBits (reportWire L) x (fun _ => false)
  let ψData := fun y => ψ (Steane.replaceBits (dataWire L) cleared y)
  have hEmbed := Steane.runEmbedded_apply e E.circ ψData (x ∘ dataWire L)
  rw [runLayered_eq_runLayer_flatten] at hEmbed
  have hWord : (Steane.embedCircuit e E.circ).flatten = evalWord E hFit := by
    simp only [Steane.embedCircuit, List.map_flatten, evalWord]
    rfl
  rw [hWord] at hEmbed
  have hd (y : Qubits E.N) :
      ψData (Steane.replaceBits e (x ∘ dataWire L) y) = ψ (Steane.replaceBits (e.trans (dataWire L)) cleared y) := by
    have he : cleared ∘ dataWire L = x ∘ dataWire L := by
      funext j
      exact Steane.replaceBits_outside (reportWire L) x (fun _ => false) (dataWire L j)
        (fun ⟨s, hs⟩ => report_outside_program L s (gateData n gates j) hs)
    change ψ (Steane.replaceBits (dataWire L) cleared (Steane.replaceBits e (x ∘ dataWire L) y)) = _
    rw [← he, replace_nested]
  change (if _ then runLayer (evalWord E hFit) ψData (x ∘ dataWire L) else (0 : ℂ)) = _
  rw [hEmbed]
  simp only [hd]
  rfl

end QSampVerif.NativeEvalProgram
