import Theorems.Lem_QSampVerif_NativeTapeProgram

set_option autoImplicit false

namespace QSampVerif.NativeTapeTemplate

open QAlgorithms QAlgorithms.Complexity Turing
open BoundedStackExecution E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Distinct machine invocations have separate output and work space, but all
of them read the same private tape. -/
structure ProgramListLayout (m tape jobs work : ℕ) where
  source : Fin tape ↪ Fin m
  workspace : Fin jobs × Fin work ↪ Fin m
  disjoint : ∀ i j, source i ≠ workspace j

namespace ProgramListLayout

variable {m tape jobs work : ℕ}

def slot (L : ProgramListLayout m tape jobs work) (i : Fin jobs) : ProgramLayout m tape work where
  source := L.source
  work := ⟨fun j => L.workspace (i, j), fun _ _ h => congrArg Prod.snd (L.workspace.injective h)⟩
  disjoint k j := L.disjoint k (i, j)

theorem slot_disjoint (L : ProgramListLayout m tape jobs work) {i k : Fin jobs} (h : i ≠ k)
    (j j' : Fin work) : (L.slot i).work j ≠ (L.slot k).work j' :=
  fun e => h (congrArg Prod.fst (L.workspace.injective e))

end ProgramListLayout

variable {m tape jobs : ℕ} {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f)
variable [∀ k, Fintype (M.tm.Γ k)]

private noncomputable def jobListCircuit (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) (selected : List (Fin jobs)) : Layered m :=
  selected.flatMap fun i => programCircuit M cap t (L.slot i) (w i)

noncomputable def programListCircuit (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) : Layered m :=
  jobListCircuit M cap t L w (List.finRange jobs)

noncomputable def readyOutput (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t)) (i : Fin jobs) :
    Fin (2 * cap) ↪ Fin m :=
  (Padded.outputWire M.toTM2ComputableAux cap t).trans (L.slot i).work

private theorem jobListCircuit_basis (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) (selected : List (Fin jobs)) (hDistinct : selected.Nodup)
    (x : Qubits m) (hZero : ∀ i ∈ selected, ∀ j, x ((L.slot i).work j) = false)
    (hTime : ∀ i ∈ selected, M.time.eval (w i).length ≤ t) (hCap : ∀ i ∈ selected, (w i).length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (jobListCircuit M cap t L w selected) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, (¬ ∃ i ∈ selected, ∃ k, (L.slot i).work k = j) → y j = x j) ∧
      (∀ i ∈ selected, y ∘ readyOutput M cap t L i = paddedBank cap (f (instantiate (x ∘ L.source) (w i)))) := by
  induction selected generalizing x with
  | nil => exact ⟨x, rfl, fun _ _ => rfl, by simp⟩
  | cons i selected ih =>
    obtain ⟨hi, hDistinct⟩ := List.nodup_cons.mp hDistinct
    obtain ⟨z, hz, hOut⟩ := programCircuit_basis M cap t (L.slot i) (w i) x
      (hZero i List.mem_cons_self) (hTime i List.mem_cons_self) (hCap i List.mem_cons_self)
    let x' := Steane.replaceBits (L.slot i).work x z
    have hApart (j : Fin m) (h : j ∉ Set.range (L.slot i).work) : x' j = x j :=
      Steane.replaceBits_outside _ _ _ _ h
    have hTape : x' ∘ L.source = x ∘ L.source := by
      funext j
      exact hApart _ (fun ⟨k, hk⟩ => L.disjoint j (i, k) hk.symm)
    have hAfter (k : Fin jobs) (hk : k ∈ selected) (j : Fin (Padded.width M.toTM2ComputableAux cap t)) :
        x' ((L.slot k).work j) = false :=
      have hNe : i ≠ k := by
        intro h
        exact hi (h.symm ▸ hk)
      (hApart _ (fun ⟨a, h⟩ => L.slot_disjoint hNe a j h)).trans
        (hZero k (List.mem_cons_of_mem i hk) j)
    obtain ⟨y, hy, hOff, hOutputs⟩ := ih hDistinct x' hAfter
      (fun k hk => hTime k (List.mem_cons_of_mem i hk)) (fun k hk => hCap k (List.mem_cons_of_mem i hk))
    refine ⟨y, ?_, ?_, ?_⟩
    · have hAppend {n : ℕ} (a b : Layered n) (ψ : QState n) :
          runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append
      simp only [jobListCircuit, List.flatMap_cons, hAppend]
      rw [hz]
      exact hy
    · intro j hj
      have h1 := hOff j (fun ⟨k, hk, l, hl⟩ => hj ⟨k, List.mem_cons_of_mem i hk, l, hl⟩)
      exact h1.trans (hApart j (fun ⟨k, hk⟩ => hj ⟨i, List.mem_cons_self, k, hk⟩))
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · have hY : y ∘ readyOutput M cap t L k = z ∘ Padded.outputWire M.toTM2ComputableAux cap t := by
          funext j
          let a := Padded.outputWire M.toTM2ComputableAux cap t j
          have hEq := hOff ((L.slot k).work a) (by
            rintro ⟨l, hl, b, hb⟩
            have hNe : l ≠ k := by
              intro h
              exact hi (h ▸ hl)
            exact L.slot_disjoint hNe b a hb)
          exact hEq.trans (Steane.replaceBits_inside (L.slot k).work x z a)
        exact hY.trans hOut
      · simpa only [hTape] using hOutputs k hk

/-- All runtime messages are computed from a common tape, while input coins
and every wire outside the classical work boxes remain intact. -/
theorem programListCircuit_basis (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) (x : Qubits m) (hZero : ∀ i j, x ((L.slot i).work j) = false)
    (hTime : ∀ i, M.time.eval (w i).length ≤ t) (hCap : ∀ i, (w i).length + t * pushMax M.tm.m ≤ cap) :
    ∃ y, runLayered (programListCircuit M cap t L w) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range L.workspace → y j = x j) ∧
      (∀ i, y ∘ readyOutput M cap t L i = paddedBank cap (f (instantiate (x ∘ L.source) (w i)))) := by
  obtain ⟨y, hy, hOff, hOutputs⟩ := jobListCircuit_basis M cap t L w (List.finRange jobs)
    (List.nodup_finRange jobs) x (fun i _ => hZero i) (fun i _ => hTime i) (fun i _ => hCap i)
  exact ⟨y, hy, (fun j hj => hOff j (fun ⟨i, _, k, hk⟩ => hj ⟨(i, k), hk⟩)),
    fun i => hOutputs i (List.mem_finRange i)⟩

theorem programListCircuit_numInstr_le (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) :
    numInstr (programListCircuit M cap t L w) ≤
      jobs * (4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t)) := by
  let cost := 4 * cap + numInstr (Padded.circuit M.toTM2ComputableAux cap t)
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  have hList (selected : List (Fin jobs)) :
      numInstr (jobListCircuit M cap t L w selected) ≤ selected.length * cost := by
    induction selected with
    | nil => simp [jobListCircuit, numInstr]
    | cons i selected ih =>
      simp only [jobListCircuit, List.flatMap_cons, List.length_cons, hAppend, Nat.succ_mul]
      exact (Nat.add_le_add (programCircuit_numInstr_le M cap t (L.slot i) (w i)) ih).trans_eq
        (Nat.add_comm _ _)
  simpa only [programListCircuit, List.length_finRange] using hList (List.finRange jobs)

theorem programListCircuit_valid (cap t : ℕ)
    (L : ProgramListLayout m tape jobs (Padded.width M.toTM2ComputableAux cap t))
    (w : Fin jobs → Template tape) :
    ∀ l ∈ programListCircuit M cap t L w, LayerOk l := by
  intro l hl
  simp only [programListCircuit, jobListCircuit, List.mem_flatMap] at hl
  obtain ⟨i, _, hi⟩ := hl
  exact programCircuit_valid M cap t (L.slot i) (w i) l hi

end QSampVerif.NativeTapeTemplate
