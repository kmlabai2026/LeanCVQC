import Theorems.Lem_QSampVerif_RSPHonestSchedule
import Theorems.Lem_QSampVerif_NativeFixedTranscript

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeRoundSerializer NativeProgramEncoding
open BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable {r : ℕ} (d : HonestRSPSchedule r)

/-- All wires of the final Bell interpreter outside its shared data register
are still zero on the support of a source-prefix path. -/
def HonestRSPSchedule.outsideDataZero (ψ : QState (d.tag.width A)) : Prop :=
  ∀ x, ψ x ≠ 0 → ∀ j, (¬ ∃ k, dataWire (d.tag.pipeline.layout A) k = j) → x j = false

private theorem zero_supported : d.outsideDataZero A (zeroState (d.tag.width A)) := by
  classical
  intro x hx j _
  by_contra h
  apply hx
  have hZero : x ≠ (fun _ => false) := fun he => h (congrFun he j)
  exact if_neg hZero

private theorem relocated_source_preserves {s : RoundStep (d.tag.width A)} (hs : s ∈ d.sourceSteps A)
    (msg : Str) (ψ : QState (d.tag.width A)) (h : d.outsideDataZero A ψ)
    (a : Qubits s.outW.length) : d.outsideDataZero A (NativeFixedTranscript.response (some s) msg ψ a) := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
  obtain ⟨step, _, rfl⟩ := List.mem_map.mp hi
  let moved := relocateStep (d.attemptOffset A i.val) (d.attemptAmbient A i) step
  intro x hx j hj
  change project moved.outW a (runLayered moved.circ (loadX moved.inW (padEnc msg) ψ)) x ≠ 0 at hx
  unfold project at hx
  split at hx
  next _ =>
    by_contra hBad
    apply hx
    rw [relocateStep_response]
    have hOutside : ¬∃ k, d.attemptWire A i k = j := by
      rintro ⟨k, he⟩
      obtain ⟨l, hl⟩ := d.attemptWire_in_data A i k
      exact hj ⟨l, hl.trans he⟩
    have hZero : (fun y => ψ (Steane.replaceBits (d.attemptWire A i) x y)) = 0 := by
      funext y
      by_contra hn
      apply hBad
      have he := h _ hn j hj
      rwa [Steane.replaceBits_outside _ _ _ _ hOutside] at he
    change runLayered step.circ (loadX step.inW (padEnc msg)
      (fun y => ψ (Steane.replaceBits (d.attemptWire A i) x y))) (x ∘ d.attemptWire A i) = 0
    rw [hZero]
    exact congrFun (Steane.runLayered_zero step.circ) _
  next _ => exact (hx rfl).elim

/-- Arbitrary prefix replies, including zero-mass histories, leave the final
tag compiler and readout ancillas fresh. -/
theorem HonestRSPSchedule.path_outsideDataZero (messages : ℕ → Str) (i rounds : ℕ)
    (p : NativeFixedTranscript.Path (d.prover A) i rounds) (hCut : i + rounds ≤ 2 * d.attempts)
    (ψ : QState (d.tag.width A)) (h : d.outsideDataZero A ψ) :
    d.outsideDataZero A (NativeFixedTranscript.pathState (d.prover A) messages i rounds p ψ) := by
  induction rounds generalizing i ψ with
  | zero => exact h
  | succ rounds ih =>
    obtain ⟨a, tail⟩ := p
    have hBefore : i < (d.sourceSteps A).length := by rw [d.sourceSteps_length A]; omega
    have hStep : (d.prover A).steps[i]? = (d.sourceSteps A)[i]? := List.getElem?_append_left hBefore
    have hResponse : d.outsideDataZero A (NativeFixedTranscript.response (d.prover A).steps[i]?
        (messages i) ψ a) := by
      generalize hEq : (d.prover A).steps[i]? = step at a ⊢
      cases step with
      | none => exact h
      | some step =>
        exact relocated_source_preserves A d (List.mem_of_getElem? (hStep.symm.trans hEq)) _ _ h a
    exact ih (i + 1) tail (by omega) _ hResponse

private theorem clean_after_data {n slots bits : ℕ} (x : Qubits (NativeProgramInterpreter.width n slots bits))
    (h : ∀ i, n ≤ i.val → x i = false) : ¬NativeProgramInterpreter.dirty x := by
  have hZero := h (NativeProgramInterpreter.zeroWire n slots bits) (by
    change n ≤ n + slots * bits + bits + 3; omega)
  have hCarry (i : Fin (bits + 2)) := h (NativeProgramInterpreter.carryWire n slots bits i) (by
    change n ≤ n + slots * bits + 1 + i.val; omega)
  have hSelect := h (NativeProgramInterpreter.selectionWire n slots bits) (by
    change n ≤ n + slots * bits; omega)
  simp only [NativeProgramInterpreter.dirty, hZero, hCarry, hSelect, Bool.false_eq_true, false_or,
    exists_false, not_false_eq_true]

/-- Outside-data zero support supplies every clean register required by the
compiler-driven Eval round. -/
theorem _root_.QSampVerif.NativeEvalProgram.PipelineBounds.ready_of_outsideDataZero (p : PipelineBounds) (ψ : QState (p.width A))
    (hs : ∀ x, ψ x ≠ 0 → ∀ j, (¬∃ k, dataWire (p.layout A) k = j) → x j = false) :
    TagInterpreterReady (p.compilerWires A) (fun _ => false) ψ := by
  let L := p.layout A
  let W := p.compilerWires A
  intro x hx
  have hG (i : Fin (NativeProgramCode.width p.data p.gates)) (hi : p.data ≤ i.val) :
      x (L.program i) = false := by
    apply hs x hx
    rintro ⟨j, h⟩
    have he := congrArg Fin.val (L.program.injective h)
    change j.val = i.val at he
    have hj := j.isLt
    omega
  have hR (i : Fin (NativeProgrammableReadout.width p.data p.reports))
      (hi : p.data ≤ i.val) : x (L.readout i) = false := by
    apply hs x hx
    rintro ⟨j, h⟩
    have he := congrArg Fin.val (L.readout.injective ((L.dataAgreement j).symm.trans h))
    change j.val = i.val at he
    have hj := j.isLt
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    change x (W.localBank j) = false
    apply hs x hx
    rintro ⟨i, he⟩
    exact W.offGate j _ he.symm
  · exact clean_after_data (x ∘ L.program) hG
  · apply clean_after_data (x ∘ L.readout)
    exact fun i hi => hR i (Nat.le_trans (Nat.le_add_right ..) hi)
  · rintro ⟨i, hi⟩
    exact Bool.false_ne_true ((hR (NativeProgrammableReadout.report p.data p.reports i)
      (Nat.le_add_right ..)).symm.trans hi)
  · intro i
    apply hG
    change p.data ≤ p.data + _ + _
    omega
  · intro i
    apply hR
    change p.data ≤ p.data + p.reports + _ + _
    omega

theorem HonestRSPSchedule.tagInterpreterReady (ψ : QState (d.tag.width A)) (hs : d.outsideDataZero A ψ) :
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ :=
  d.tag.pipeline.ready_of_outsideDataZero A ψ hs

/-- Each actual source-only path of the scheduled prover begins the tag
round with the required clean workspace. -/
theorem HonestRSPSchedule.path_tag_ready (messages : ℕ → Str) (p : NativeFixedTranscript.Path (d.prover A) 0 (2 * d.attempts)) :
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false)
      (NativeFixedTranscript.pathState (d.prover A) messages 0 (2 * d.attempts) p (zeroState (d.prover A).n)) :=
  d.tagInterpreterReady A _ (d.path_outsideDataZero A messages 0 _ p (by omega) _ (zero_supported A d))

end

end QSampVerif.HNTest.NativeMeasurement
