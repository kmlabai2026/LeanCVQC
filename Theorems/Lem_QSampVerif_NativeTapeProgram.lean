import Theorems.Lem_QSampVerif_NativeTapeTemplate
import Theorems.Lem_QSampVerif_BoundedStackPaddedCircuit

set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A read-only private tape and a clean workspace for a reversible bounded
classical machine. Other quantum or classical registers may be interleaved. -/
structure ProgramLayout (m tape work : ℕ) where
  source : Fin tape ↪ Fin m
  work : Fin work ↪ Fin m
  disjoint : ∀ i j, source i ≠ work j

variable {m tape : ℕ} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

private noncomputable def inputLayout (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t)) :
    Layout m tape (2 * cap) where
  source := L.source
  destination := (Padded.inputWire M.toTM2ComputableAux cap t).trans L.work
  disjoint := fun i j => L.disjoint i (Padded.inputWire M.toTM2ComputableAux cap t j)

/-- Compile one actual polynomial-time program on a symbolic private input.
The output and all classical workspace are retained in the declared range. -/
noncomputable def programCircuit (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) : Layered m :=
  circuit (inputLayout M cap t L) w ++
    Steane.embedCircuit L.work (Padded.circuit M.toTM2ComputableAux cap t)

/-- All executions with the same instantiated input word produce identical
classical workspace, regardless of their preserved spectator wires. -/
theorem programCircuit_basis_family (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) (msg : Str) (hLength : msg.length = w.length)
    (hTime : M.time.eval w.length ≤ t) (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ z, z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f msg) ∧
      ∀ x : Qubits m, (∀ j, x (L.work j) = false) → instantiate (x ∘ L.source) w = msg →
      runLayered (programCircuit M cap t L w) (basisAmplitudes x) =
        basisAmplitudes (Steane.replaceBits L.work x z) := by
  obtain ⟨z, hz, hOutput⟩ := Padded.circuit_padded_correct M msg t cap
    (by rwa [hLength]) (by rwa [hLength])
  refine ⟨z, hOutput, ?_⟩
  intro x hZero hMsg
  let A := M.toTM2ComputableAux
  let input := Padded.inputWire A cap t
  let I := inputLayout M cap t L
  let ready := Steane.replaceBits I.destination x (paddedBank cap msg)
  have hInput : runLayered (circuit I w) (basisAmplitudes x) = basisAmplitudes ready := by
    have h := circuit_basis I w x (fun j => hZero (input j))
    change runLayered (circuit I w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits I.destination x (paddedBank cap (instantiate (x ∘ L.source) w))) at h
    rw [hMsg] at h
    exact h
  have hRead : ready ∘ L.work = Padded.initialBasis A cap t msg := by
    funext j
    by_cases hin : j ∈ Set.range input
    · obtain ⟨i, rfl⟩ := hin
      exact (Steane.replaceBits_inside I.destination x (paddedBank cap msg) i).trans
        (Steane.replaceBits_inside input (fun _ => false) (paddedBank cap msg) i).symm
    · have hWork : L.work j ∉ Set.range I.destination := by
        rintro ⟨i, he⟩
        exact hin ⟨i, L.work.injective he⟩
      exact (Steane.replaceBits_outside I.destination x (paddedBank cap msg) (L.work j) hWork).trans
        ((hZero j).trans
          (Steane.replaceBits_outside input (fun _ => false) (paddedBank cap msg) j hin).symm)
  have hAppend {n : ℕ} (a b : Layered n) (ψ : QState n) :
      runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
  rw [programCircuit, hAppend, hInput]
  have hResult := Steane.runEmbedded_basis L.work _ ready z (by rwa [hRead])
  apply hResult.trans
  apply congrArg basisAmplitudes
  funext j
  by_cases hj : j ∈ Set.range L.work
  · obtain ⟨i, rfl⟩ := hj
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · have hOff : j ∉ Set.range I.destination := fun ⟨a, he⟩ => hj ⟨input a, he⟩
    rw [Steane.replaceBits_outside _ _ _ _ hj, Steane.replaceBits_outside _ _ _ _ hj]
    exact Steane.replaceBits_outside I.destination x (paddedBank cap msg) j hOff

theorem programCircuit_basis (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) (x : Qubits m) (hZero : ∀ j, x (L.work j) = false)
    (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    ∃ z, runLayered (programCircuit M cap t L w) (basisAmplitudes x) =
      basisAmplitudes (Steane.replaceBits L.work x z) ∧
      z ∘ Padded.outputWire M.toTM2ComputableAux cap t = paddedBank cap (f (instantiate (x ∘ L.source) w)) := by
  let msg := instantiate (x ∘ L.source) w
  have hLength : msg.length = w.length := List.length_map _
  obtain ⟨z, hOut, hRun⟩ := programCircuit_basis_family M cap t L w msg hLength hTime hCap
  exact ⟨z, hRun x hZero rfl, hOut⟩

theorem programCircuit_valid (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) : ∀ l ∈ programCircuit M cap t L w, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact circuit_valid _ _ _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (Padded.circuit_valid _ _ _) _ h

set_option maxHeartbeats 800000 in
theorem programCircuit_numInstr_le (cap t : ℕ) (L : ProgramLayout m tape (Padded.width M.toTM2ComputableAux cap t))
    (w : Template tape) :
    numInstr (programCircuit M cap t L w) ≤ 4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t) := by
  have h := circuit_numInstr_le (inputLayout M cap t L) w
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [programCircuit, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  omega

end QSampVerif.NativeTapeTemplate
