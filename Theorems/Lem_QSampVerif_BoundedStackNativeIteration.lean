import Theorems.Lem_QSampVerif_BoundedStackNativeStep

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2 QAlgorithms QAlgorithms.Complexity

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}
variable [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- Include one fresh workspace per transition and a final ordered result bank.
Each transition starts with zero-initialized output and scratch. -/
abbrev historyWidth (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :=
  (t + 1) * nativeStepWidth M cap

def historyBox (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin (t + 1)) :
    Fin (nativeStepWidth M cap) ↪ Fin (historyWidth M cap t) where
  toFun j := finProdFinEquiv (i, j)
  inj' _ _ h := congrArg Prod.snd (finProdFinEquiv.injective h)

omit [DecidableEq K] in
private theorem historyBox_disjoint (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) {i j : Fin (t + 1)} (h : i ≠ j)
    (a b : Fin (nativeStepWidth M cap)) :
    historyBox M cap t i a ≠ historyBox M cap t j b := by
  intro he
  exact h (congrArg Prod.fst (finProdFinEquiv.injective he))

/-- Input and final result registers use the same order within their boxes. -/
def historySource (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin (t + 1)) :
    Fin (fieldCount Γ Λ σ cap) ↪ Fin (historyWidth M cap t) :=
  (nativeStepLayout M cap).gather.input.trans (historyBox M cap t i)

def advanceGather (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) :
    NativeWireGather.Layout (historyWidth M cap t) (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) where
  input := (nativeStepResult M cap).trans (historyBox M cap t i.castSucc)
  output := historySource M cap t i.succ
  route := some
  disjoint a b := historyBox_disjoint M cap t (by
    intro h
    have he := congrArg Fin.val h
    change i.val = i.val + 1 at he
    omega) _ _

def historyStage (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) : Layered (historyWidth M cap t) :=
  Steane.embedCircuit (historyBox M cap t i.castSucc) (nativeStep M cap) ++
    NativeWireGather.circuit (advanceGather M cap t i)

private def historyPrefix (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) : (k : ℕ) → k ≤ t → Layered (historyWidth M cap t)
  | 0, _ => []
  | k + 1, h => historyPrefix M cap t k (by omega) ++ historyStage M cap t ⟨k, h⟩

/-- A fixed Clifford+T circuit for a bounded number of classical stack transitions. -/
def historyCircuit (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) : Layered (historyWidth M cap t) :=
  historyPrefix M cap t t le_rfl

/-- The native history is the ordered concatenation of its time slots. -/
theorem historyCircuit_eq_stages (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :
    historyCircuit M cap t = (List.finRange t).flatMap (historyStage M cap t) := by
  have h (k : ℕ) (hk : k ≤ t) :
      historyPrefix M cap t k hk =
        (List.finRange k).flatMap (fun i => historyStage M cap t (i.castLE hk)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [historyPrefix, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
      rfl
  exact h t le_rfl

/-- At an iteration position, the current source contains the configuration and
its output/scratch and all later boxes remain fresh. -/
structure HistoryReady (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin (t + 1))
    (R : Registers Γ Λ σ cap) (x : Qubits (historyWidth M cap t)) : Prop where
  source : ∀ j, x (historySource M cap t i j) = pack R j
  scratch : ∀ w, (¬∃ j, (nativeStepLayout M cap).gather.input j = w) →
    x (historyBox M cap t i w) = false
  later : ∀ j : Fin (t + 1), i.val < j.val → ∀ w, x (historyBox M cap t j w) = false

omit [DecidableEq K] in
private theorem lookup_off_source (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (w : Fin (NativeProgramInterpreter.width (fieldCount Γ Λ σ cap) (fieldCount Γ Λ σ cap) (lookupArity M))) :
    ¬∃ j, (nativeStepLayout M cap).gather.input j = (nativeStepLayout M cap).lookup w := by
  rintro ⟨j, hj⟩
  have he := congrArg Fin.val hj
  change j.val = fieldCount Γ Λ σ cap + w.val at he
  have hBound := j.isLt
  omega

private theorem runLayered_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

private theorem historyStage_correct (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t)
    (R : Registers Γ Λ σ cap) (x : Qubits (historyWidth M cap t))
    (h : HistoryReady M cap t i.castSucc R x) :
    ∃ y, runLayered (historyStage M cap t i) (basisAmplitudes x) = basisAmplitudes y ∧
      HistoryReady M cap t i.succ (stepRegisters M R) y := by
  let cur := historyBox M cap t i.castSucc
  let old := x ∘ cur
  let next := stepRegisters M R
  let localNext := Steane.replaceBits (nativeStepResult M cap) old (pack next)
  let mid := Steane.replaceBits cur x localNext
  let move := advanceGather M cap t i
  let final := NativeWireGather.gatherBasis move mid
  have hLookup (w : Fin (NativeProgramInterpreter.width (fieldCount Γ Λ σ cap)
      (fieldCount Γ Λ σ cap) (lookupArity M))) :
      old ((nativeStepLayout M cap).lookup w) = false :=
    h.scratch _ (lookup_off_source M cap w)
  have hClean : ¬NativeRoutedLookup.dirty (nativeStepLayout M cap) old := by
    simp [NativeRoutedLookup.dirty, NativeProgramInterpreter.dirty, hLookup]
  have hLocal : runLayered (nativeStep M cap) (basisAmplitudes old) = basisAmplitudes localNext :=
    run_nativeStep_basis M R old hClean h.source (fun _ _ => hLookup _) (fun _ => hLookup _)
  have hLater (j : Fin (t + 1)) (hj : i.val < j.val) (w : Fin (nativeStepWidth M cap)) :
      mid (historyBox M cap t j w) = false := by
    have hne : i.castSucc ≠ j := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
    change Steane.replaceBits cur x localNext (historyBox M cap t j w) = _
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨a, ha⟩ => historyBox_disjoint M cap t hne a w ha)]
    exact h.later j hj w
  have hResult (j : Fin (fieldCount Γ Λ σ cap)) : mid (move.input j) = pack next j := by
    change Steane.replaceBits cur x localNext (cur (nativeStepResult M cap j)) = _
    rw [Steane.replaceBits_inside]
    exact Steane.replaceBits_inside _ _ _ j
  refine ⟨final, ?_, ?_⟩
  · rw [historyStage, runLayered_append]
    have hEmbed := Steane.runEmbedded_basis cur (nativeStep M cap) x localNext hLocal
    change runLayered (NativeWireGather.circuit move)
      (runLayered (Steane.embedCircuit cur (nativeStep M cap)) (basisAmplitudes x)) = _
    rw [hEmbed]
    exact NativeWireGather.run_basis move mid
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      change NativeWireGather.gatherBasis move mid (move.output j) = pack next j
      rw [NativeWireGather.gatherBasis_output]
      have hZero : mid (move.output j) = false := hLater i.succ i.val.lt_succ_self _
      have hGather : NativeWireGather.gathered move mid j = mid (move.input j) := rfl
      rw [hZero, Bool.false_xor, hGather, hResult]
    · intro w hw
      change NativeWireGather.gatherBasis move mid (historyBox M cap t i.succ w) = _
      rw [NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨j, hj⟩ =>
        hw ⟨j, (historyBox M cap t i.succ).injective hj⟩)]
      exact hLater i.succ i.val.lt_succ_self w
    · intro j hj w
      have hne : i.succ ≠ j := fun he => (Nat.ne_of_lt hj) (congrArg Fin.val he)
      change NativeWireGather.gatherBasis move mid (historyBox M cap t j w) = _
      rw [NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨k, hk⟩ =>
        historyBox_disjoint M cap t hne _ _ hk)]
      exact hLater j (Nat.lt_trans i.val.lt_succ_self hj) w

private theorem historyPrefix_correct (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (k : ℕ) (hk : k ≤ t)
    (R : Registers Γ Λ σ cap) (x : Qubits (historyWidth M cap t)) (h : HistoryReady M cap t 0 R x) :
    ∃ y, runLayered (historyPrefix M cap t k hk) (basisAmplitudes x) = basisAmplitudes y ∧
      HistoryReady M cap t ⟨k, by omega⟩ ((stepRegisters M)^[k] R) y := by
  induction k with
  | zero => exact ⟨x, rfl, h⟩
  | succ k ih =>
    have hLess : k ≤ t := by omega
    obtain ⟨mid, hMidRun, hMid⟩ := ih hLess
    obtain ⟨final, hRun, hFinal⟩ := historyStage_correct M cap t ⟨k, hk⟩ _ mid hMid
    refine ⟨final, ?_, ?_⟩
    · rw [historyPrefix, runLayered_append, hMidRun]
      exact hRun
    · rw [Function.iterate_succ_apply']
      exact hFinal

/-- The fixed native circuit computes a bounded number of stack-machine
transitions and leaves their result in the final box's ordered source bank. -/
theorem historyCircuit_correct (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (R : Registers Γ Λ σ cap)
    (x : Qubits (historyWidth M cap t)) (h : HistoryReady M cap t 0 R x) :
    ∃ y, runLayered (historyCircuit M cap t) (basisAmplitudes x) = basisAmplitudes y ∧
      ∀ j, y (historySource M cap t (Fin.last t) j) = pack ((stepRegisters M)^[t] R) j := by
  obtain ⟨y, hy, hr⟩ := historyPrefix_correct M cap t t le_rfl R x h
  exact ⟨y, hy, hr.source⟩

/-- The canonical basis input installs only the initial stack configuration. -/
def historyInput (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (R : Registers Γ Λ σ cap) :
    Qubits (historyWidth M cap t) :=
  Steane.replaceBits (historySource M cap t 0) (fun _ => false) (pack R)

omit [DecidableEq K] in
theorem historyInput_ready (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (R : Registers Γ Λ σ cap) :
    HistoryReady M cap t 0 R (historyInput M cap t R) where
  source j := Steane.replaceBits_inside _ _ _ j
  scratch w hw := Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ =>
    hw ⟨j, (historyBox M cap t 0).injective hj⟩)
  later i hi w := Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => by
    have hne : (0 : Fin (t + 1)) ≠ i := fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he)
    exact historyBox_disjoint M cap t hne _ w hj)

private theorem numInstr_append {n : ℕ} (c d : Layered n) : numInstr (c ++ d) = numInstr c + numInstr d := by
  simp [numInstr]


private theorem historyStage_numInstr_le (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) (i : Fin t) :
    numInstr (historyStage M cap t i) ≤ numInstr (nativeStep M cap) + fieldCount Γ Λ σ cap := by
  simp only [historyStage, numInstr_append, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_left (NativeWireGather.circuit_numInstr_le (advanceGather M cap t i)) _

/-- Runtime and capacity bounds for the stack machine yield polynomial circuit size. -/
theorem historyCircuit_numInstr_le (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :
    numInstr (historyCircuit M cap t) ≤ t * (numInstr (nativeStep M cap) + fieldCount Γ Λ σ cap) := by
  have hPrefix (k : ℕ) (hk : k ≤ t) :
      numInstr (historyPrefix M cap t k hk) ≤ k * (numInstr (nativeStep M cap) + fieldCount Γ Λ σ cap) := by
    induction k with
    | zero => simp [historyPrefix, numInstr]
    | succ k ih =>
      rw [historyPrefix, numInstr_append, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (historyStage_numInstr_le M cap t ⟨k, hk⟩)
  exact hPrefix t le_rfl

theorem historyCircuit_valid (M : Λ → Stmt Γ Λ σ) (cap t : ℕ) :
    ∀ l ∈ historyCircuit M cap t, LayerOk l := by
  have hPrefix (k : ℕ) (hk : k ≤ t) : ∀ l ∈ historyPrefix M cap t k hk, LayerOk l := by
    induction k with
    | zero => simp [historyPrefix]
    | succ k ih =>
      intro l hl
      simp only [historyPrefix, historyStage, List.mem_append] at hl
      rcases hl with hl | hl | hl
      · exact ih (by omega) l hl
      · exact NativeRoutedLookup.embedCircuit_valid _ _ (nativeStep_valid M cap) l hl
      · exact NativeWireGather.circuit_valid _ l hl
  exact hPrefix t le_rfl


section Witness

open Turing
open E261Clock (pushMax)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- When the time and register bounds cover the input, the concrete native
circuit for a TM2 witness ends with the witness's exact halting configuration. -/
theorem historyCircuit_witness {f : List Bool → List Bool}
    (A : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    [∀ k, Fintype (A.tm.Γ k)]
    (w : List Bool) (t cap : ℕ) (hTime : A.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax A.tm.m ≤ cap) :
    let R : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
      writeRegisters (initList A.tm (w.map A.inputAlphabet.invFun))
    let H : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
      writeRegisters (haltList A.tm ((f w).map A.outputAlphabet.invFun))
    ∃ y, runLayered (historyCircuit A.tm.m cap t) (basisAmplitudes (historyInput A.tm.m cap t R)) =
      basisAmplitudes y ∧ ∀ j, y (historySource A.tm.m cap t (Fin.last t) j) = pack H j := by
  let R : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
    writeRegisters (initList A.tm (w.map A.inputAlphabet.invFun))
  let H : Registers A.tm.Γ A.tm.Λ A.tm.σ cap :=
    writeRegisters (haltList A.tm ((f w).map A.outputAlphabet.invFun))
  have hExec : (stepRegisters A.tm.m)^[t] R = H := run_witness A w t cap hTime hCap
  have h := historyCircuit_correct A.tm.m cap t R (historyInput A.tm.m cap t R) (historyInput_ready _ _ _ _)
  rwa [hExec] at h

end Witness

end

end QSampVerif.BoundedStackExecution
