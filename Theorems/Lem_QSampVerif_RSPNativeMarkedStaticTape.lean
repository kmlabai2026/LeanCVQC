import Theorems.Lem_QSampVerif_RSPMarkedStaticRequest
import Theorems.Lem_QSampVerif_NativeTapeProgramList
import Theorems.Lem_QSampVerif_NativeRuntimeTranscript

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeTapeTemplate NativeFixedTranscript
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A physical private tape carries the original fair wire array and all
presampled mark and one-hot family records. -/
structure NativeMarkedTapeLayout (size K width : ℕ) where
  original : Fin size ↪ Fin width
  mark : Fin K → Fin width
  family : Fin K → Fin 121 → Fin width

/-- Read the physical native mark and one-hot family bank. The decoder
also has a value on unused basis configurations. -/
def NativeMarkedTapeLayout.read {size K width : ℕ} (A : NativeMarkedTapeLayout size K width)
    (x : Qubits width) : RSPMarkedTape K where
  marks i := x (A.mark i)
  families i := match (List.ofFn (id : Fin 121 → Fin 121)).find? (fun j => x (A.family i j)) with
    | none => none
    | some j => sourceDefectFamilyIndex.symm j

theorem NativeMarkedTapeLayout.read_eq {size K width : ℕ} (A : NativeMarkedTapeLayout size K width)
    (x : Qubits width) (aux : RSPMarkedTape K)
    (hMark : ∀ i, x (A.mark i) = aux.marks i)
    (hFamily : ∀ i j, x (A.family i j) = decide (sourceDefectFamilyIndex (aux.families i) = j)) :
    A.read x = aux := by
  have hDraw (i : Fin K) :
      (List.ofFn (id : Fin 121 → Fin 121)).find? (fun j => x (A.family i j)) =
        some (sourceDefectFamilyIndex (aux.families i)) := by
    apply (List.find?_ofFn_eq_some_of_injective (f := id) (p := fun j => x (A.family i j))
      (i := sourceDefectFamilyIndex (aux.families i)) Function.injective_id).mpr
    refine ⟨?_,?_⟩
    · simp only [id,hFamily,decide_true]
    · intro j hj
      have hNe : sourceDefectFamilyIndex (aux.families i) ≠ j := fun h => lt_irrefl _ (h ▸ hj)
      simp [hFamily,hNe]
  have hF (i : Fin K) : (A.read x).families i = aux.families i := by
    simp only [NativeMarkedTapeLayout.read,hDraw,Equiv.symm_apply_apply]
  cases aux
  exact congrArg₂ RSPMarkedTape.mk (funext hMark) (funext hF)

theorem NativeMarkedTapeLayout.read_congr {size K width : ℕ} (A : NativeMarkedTapeLayout size K width)
    (x y : Qubits width) (hMark : ∀ i, x (A.mark i) = y (A.mark i))
    (hFamily : ∀ i j, x (A.family i j) = y (A.family i j)) : A.read x = A.read y := by
  refine congrArg₂ RSPMarkedTape.mk (funext hMark) (funext fun i => ?_)
  have hRow : (fun j => x (A.family i j)) = fun j => y (A.family i j) := funext (hFamily i)
  simp only [hRow]

def rspMarkedStaticTemplate {size width : ℕ} (C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width) : Template width :=
  let original := (rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes).map (Sum.map id A.original)
  let marks := List.ofFn fun i => Sum.inr (A.mark i)
  let rows := List.ofFn (fun i => List.ofFn (fun j => Sum.inr (A.family i j))) ++
    [literal (List.ofFn fun j : Fin 121 => decide (sourceDefectFamilyIndex none = j))]
  tuple [original, marks, tuple rows, literal (unary modes.length), literal (unary d), literal (unary (round % 2))]

private theorem placed_input {a b : ℕ} (e : Fin a ↪ Fin b) (x : Qubits b) (w : Template a) :
    instantiate x (w.map (Sum.map id e)) = instantiate (x ∘ e) w := by
  simp only [instantiate, List.map_map]
  apply congrArg (fun f => w.map f)
  funext y
  cases y <;> rfl

theorem rspMarkedStaticTemplate_instantiate {size width : ℕ} (C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (x : Qubits width) (aux : RSPMarkedTape modes.length)
    (hMarks : ∀ i, x (A.mark i) = aux.marks i)
    (hFamilies : ∀ i j, x (A.family i j) = decide (sourceDefectFamilyIndex (aux.families i) = j)) :
    instantiate x (rspMarkedStaticTemplate C₀ d κ L bits round modes A) =
      rspIndexedMarkedStaticInput C₀ d κ L bits round modes (List.ofFn (x ∘ A.original)) aux := by
  have hReadMarks : instantiate x (List.ofFn (fun i => Sum.inr (A.mark i))) = aux.markWord := by
    rw [instantiate, List.map_ofFn]
    exact congrArg List.ofFn (funext hMarks)
  have hRead (i : Fin modes.length) : instantiate x (List.ofFn (fun j => Sum.inr (A.family i j))) =
      List.ofFn (fun j => decide (sourceDefectFamilyIndex (aux.families i) = j)) := by
    rw [instantiate, List.map_ofFn]
    exact congrArg List.ofFn (funext (hFamilies i))
  simp only [rspMarkedStaticTemplate, instantiate_tuple, List.map_cons, List.map_nil,
    instantiate_literal, placed_input, rspIndexedRequestTemplate_instantiate, hReadMarks,
    List.map_append, List.map_ofFn, Function.comp_def, hRead, rspIndexedMarkedStaticInput]
  rfl

/-- The same stack program produces every public request from the
pre-sampled marked tape. It needs no private raw-reply input. -/
theorem rspMarkedStaticTape_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
        (A : NativeMarkedTapeLayout size modes.length width) (x : Qubits width) (aux : RSPMarkedTape modes.length),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        (∀ i, x (A.mark i) = aux.marks i) →
        (∀ i j, x (A.family i j) = decide (sourceDefectFamilyIndex (aux.families i) = j)) →
        f (instantiate x (rspMarkedStaticTemplate C₀ d κ L bits round modes A)) =
          rspIndexedMarkedMessage S κ L bits C₀ d round modes (List.ofFn (x ∘ A.original)) reference aux := by
  obtain ⟨f, ⟨M⟩, hf⟩ := rspIndexedMarkedStaticMessage_polytime hS reference
  refine ⟨f, M, ?_⟩
  intro size width C₀ d κ L bits round modes A x aux hC hd hK hm hF
  rw [rspMarkedStaticTemplate_instantiate C₀ d κ L bits round modes A x aux hm hF]
  exact hf C₀ d κ L bits round modes (List.ofFn (x ∘ A.original)) aux hC hd hK

/-- Prepare a separate actual message output bank for every round.
A coherent tape can drive these circuits before any prover response. -/
theorem rspMarkedStaticMessageTape_basis {S : QFHEScheme} {f : Str → Str} {size width m rounds : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (P : ProgramListLayout m width rounds (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (aux : RSPMarkedTape modes.length)
    (hMessage : ∀ i : Fin rounds,
      f (instantiate (x ∘ P.source) (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A)) =
        rspIndexedMarkedMessage S κ L bits C₀ d i.val modes (List.ofFn (x ∘ P.source ∘ A.original)) reference aux)
    (hZero : ∀ i j, x ((P.slot i).work j) = false)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length + t * pushMax M.tm.m ≤ cap) :
    let W := fun i : Fin rounds => rspMarkedStaticTemplate C₀ d κ L bits i.val modes A
    ∃ y, runLayered (programListCircuit M cap t P W) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range P.workspace → y j = x j) ∧
      ∀ i : Fin rounds, y ∘ readyOutput M cap t P i = paddedBank cap
        (rspIndexedMarkedMessage S κ L bits C₀ d i.val modes (List.ofFn (x ∘ P.source ∘ A.original)) reference aux) := by
  obtain ⟨y, hy, hOff, hRead⟩ := programListCircuit_basis M cap t P _ x hZero hTime hCap
  exact ⟨y, hy, hOff, fun i => (hRead i).trans (congrArg (paddedBank cap) (hMessage i))⟩

/-- The presampled marked output banks can drive all marked prover rounds
through the original wire-loading interface. -/
theorem rspMarkedStaticMessageTape_runtimeReady {S : QFHEScheme} {f : Str → Str}
    {size width m rounds : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (cap t C₀ d κ L bits : ℕ) (modes : List RSPComputationMode) (A : NativeMarkedTapeLayout size modes.length width)
    (layout : ProgramListLayout m width rounds (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (aux : RSPMarkedTape modes.length)
    (P : Prover) (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length m)
    (hPorts : ∀ i : Fin P.steps.length, ∀ hi : i.val < rounds, ∀ j : Fin P.steps[i.val].inW.length,
      ∃ hj : j.val < 2 * cap, (bank i).input j = readyOutput M cap t layout ⟨i.val, hi⟩ ⟨j.val, hj⟩)
    (hApart : ∀ i j, (bank i).scratch j ∉ Set.range layout.workspace)
    (hScratch : ∀ i j, x ((bank i).scratch j) = false)
    (hMessage : ∀ i : Fin rounds,
      f (instantiate (x ∘ layout.source) (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A)) =
        rspIndexedMarkedMessage S κ L bits C₀ d i.val modes (List.ofFn (x ∘ layout.source ∘ A.original)) reference aux)
    (hZero : ∀ i j, x ((layout.slot i).work j) = false)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspMarkedStaticTemplate C₀ d κ L bits i.val modes A).length + t * pushMax M.tm.m ≤ cap) :
    let W := fun i : Fin rounds => rspMarkedStaticTemplate C₀ d κ L bits i.val modes A
    ∃ y, runLayered (programListCircuit M cap t layout W) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
      RuntimeReady P bank y (fun i => rspIndexedMarkedMessage S κ L bits C₀ d i modes
        (List.ofFn (x ∘ layout.source ∘ A.original)) reference aux) rounds := by
  obtain ⟨y, hy, hOff, hOut⟩ := rspMarkedStaticMessageTape_basis M cap t C₀ d κ L bits modes A
    layout reference x aux hMessage hZero hTime hCap
  refine ⟨y, hy, hOff, ?_⟩
  intro i hi
  constructor
  · intro j
    obtain ⟨hj, hLoc⟩ := hPorts i hi j
    rw [hLoc]
    exact congrFun (hOut ⟨i.val, hi⟩) ⟨j.val, hj⟩
  · intro j
    exact (hOff ((bank i).scratch j) (hApart i j)).trans (hScratch i j)

end QSampVerif.HNTest
