import Theorems.Lem_QSampVerif_RSPNativeMessageProgram
import Theorems.Lem_QSampVerif_NativeTapeProgramList

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock NativeTapeTemplate
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem tupleLength (fields : List Str) :
    (tup fields).length = 2 * (fields.map List.length).sum + fields.length := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    change (selfDelim field ++ tup rest).length = _
    simp only [List.length_append, selfDelim_length, ih, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- All physical machine inputs have linear length in the common tape and
the public unary parameters. -/
theorem rspIndexedMessageTemplate_length_le (size C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) :
    (rspIndexedMessageTemplate size C₀ d κ L bits round modes).length ≤
      20 * (size + C₀ + d + κ + L + bits + round + modes.length) + 72 := by
  let a : Qubits size := fun _ => false
  have hLen : (instantiate a (rspIndexedMessageTemplate size C₀ d κ L bits round modes)).length =
      (rspIndexedMessageTemplate size C₀ d κ L bits round modes).length := List.length_map _
  rw [← hLen, rspIndexedMessageTemplate_instantiate]
  simp only [rspIndexedRequestInput, rspReplayHeader, tupleLength, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, unary, List.length_replicate,
    List.length_ofFn, rspModeWord, List.length_map]
  omega

variable {S : QFHEScheme} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

/-- Generate all original padded messages into distinct physical banks,
using the same private tape for every attempt. -/
noncomputable def rspMessageTapeCircuit {n size rounds : ℕ} (cap t C₀ d κ L bits : ℕ)
    (modes : List RSPComputationMode)
    (layout : ProgramListLayout n size rounds (Padded.width M.toTM2ComputableAux cap t)) : Layered n :=
  programListCircuit M cap t layout (fun i => rspIndexedMessageTemplate size C₀ d κ L bits i.val modes)

theorem rspMessageTapeCircuit_basis {n size rounds : ℕ} (cap t C₀ d κ L bits : ℕ)
    (modes : List RSPComputationMode)
    (layout : ProgramListLayout n size rounds (Padded.width M.toTM2ComputableAux cap t))
    (hMessage : ∀ tape i, f (instantiate tape (rspIndexedMessageTemplate size C₀ d κ L bits i modes)) =
      rspIndexedMessage S κ L bits C₀ d modes (List.ofFn tape) i)
    (x : Qubits n) (hZero : ∀ i j, x ((layout.slot i).work j) = false)
    (hTime : ∀ i : Fin rounds, M.time.eval (rspIndexedMessageTemplate size C₀ d κ L bits i.val modes).length ≤ t)
    (hCap : ∀ i : Fin rounds,
      (rspIndexedMessageTemplate size C₀ d κ L bits i.val modes).length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (rspMessageTapeCircuit M cap t C₀ d κ L bits modes layout) (basisAmplitudes x) =
        basisAmplitudes y ∧
      (∀ j, j ∉ Set.range layout.workspace → y j = x j) ∧
      ∀ i : Fin rounds, y ∘ readyOutput M cap t layout i = paddedBank cap
        (rspIndexedMessage S κ L bits C₀ d modes (List.ofFn (x ∘ layout.source)) i.val) := by
  obtain ⟨y, hy, hOff, hOutputs⟩ := programListCircuit_basis M cap t layout _ x hZero hTime hCap
  exact ⟨y, hy, hOff, fun i => (hOutputs i).trans (congrArg (paddedBank cap) (hMessage _ _))⟩

/-- There is a single bounded-stack machine used at every round and every
assignment of the verifier's internal tape. -/
theorem rspMessageTape_machine {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ (size C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (x : Qubits size),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (instantiate x (rspIndexedMessageTemplate size C₀ d κ L bits i modes)) =
          rspIndexedMessage S κ L bits C₀ d modes (List.ofFn x) i := by
  obtain ⟨f, ⟨M⟩, hf⟩ := rspIndexedMessage_polytime hS
  refine ⟨f, M, ?_⟩
  intro size C₀ d κ L bits i modes x hc hd hk
  rw [rspIndexedMessageTemplate_instantiate]
  exact hf C₀ d κ L bits i modes (List.ofFn x) hc hd hk

end QSampVerif.HNTest
