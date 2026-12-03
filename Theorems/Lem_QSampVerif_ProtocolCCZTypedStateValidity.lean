import Theorems.Lem_QSampVerif_ProtocolCCZUseStageReplay

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode HonestSourceEval

namespace NativeCCZKeyState

variable {v : ℕ}

/-- The typed finite state has one physical slot per prover wire and forty
two two-bit control cells per native node. -/
def Valid (s : NativeCCZKeyState v) (wires nodes : ℕ) : Prop :=
  s.pads.length = wires ∧ s.controls.length = 42*nodes ∧ ∀ c ∈ s.controls,c.length ≤ 2

theorem initial_valid (wires nodes : ℕ) : (initial (v := v) wires nodes).Valid wires nodes := by
  simp [Valid,initial]

theorem valid_fits {s : NativeCCZKeyState v} {wires nodes : ℕ} (h : s.Valid wires nodes) :
    s.verifierState.Fits wires nodes (3*7^v) := s.verifierState_fits wires nodes h.1 h.2.1 h.2.2

theorem writePads_valid {s : NativeCCZKeyState v} {wires nodes roles : ℕ} (h : s.Valid wires nodes)
    (index : Fin roles → ℕ) (keys : RegisterKeys v roles) : (s.writePads index keys).Valid wires nodes :=
  ⟨(s.writePads_length index keys).trans h.1,h.2⟩

theorem writeControl_valid {s : NativeCCZKeyState v} {wires nodes : ℕ} (h : s.Valid wires nodes)
    (i : ℕ) (bits : Str) (hBits : bits.length ≤ 2) : (s.writeControl i bits).Valid wires nodes := by
  refine ⟨h.1,List.length_set.trans h.2.1,?_⟩
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with hOld | hNew
  · exact h.2.2 c hOld
  · exact hNew ▸ hBits

private theorem writeControl_opt_valid {s : NativeCCZKeyState v} {wires nodes : ℕ} (h : s.Valid wires nodes)
    (i : ℕ) (bits : Option (Bool × Bool)) {q : NativeCCZKeyState v}
    (hq : q ∈ bits.map fun a => s.writeControl i [a.1,a.2]) : q.Valid wires nodes := by
  cases bits with
  | none => cases hq
  | some a => cases hq; exact writeControl_valid h i [a.1,a.2] (by simp)

end NativeCCZKeyState

namespace NativeCCZPlacedUse

theorem applyPatch_valid {v reads writes ambient nodes : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v reads writes ambient roster) {s : NativeCCZKeyState v} (h : s.Valid ambient nodes)
    (patch : Option (RegisterKeys v writes)) {q : NativeCCZKeyState v} (hq : q ∈ P.applyPatch s patch) : q.Valid ambient nodes := by
  cases patch with
  | none => cases hq
  | some keys => cases hq; exact NativeCCZKeyState.writePads_valid h _ keys

theorem prelude_valid {v writes ambient nodes : ℕ} {roster : List Str} (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster) {s : NativeCCZKeyState v}
    (h : s.Valid ambient nodes) : (P.prelude stage s).Valid ambient nodes := NativeCCZKeyState.writePads_valid h _ _

end NativeCCZPlacedUse

/-- Each accepted native use transition preserves the verifier arena and
the size of every chronological control cell, for arbitrary raw replies. -/
theorem nativeCCZUseAdvance_valid (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {v ambient nodes : ℕ} {roster : List Str} (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (π : Equiv.Perm (Positions v)) {s : NativeCCZKeyState v} (h : s.Valid ambient nodes)
    (raw : Str) (decoded order : Bool) (cell : ℕ) {q : NativeCCZKeyState v}
    (hq : q ∈ nativeCCZUseAdvance split tracks π s raw decoded order cell stage P) : q.Valid ambient nodes := by
  fin_cases stage
  · exact P.applyPatch_valid (P.prelude_valid 0 h) _ hq
  · exact NativeCCZKeyState.writeControl_opt_valid (P.prelude_valid 1 h) cell _ hq
  · exact P.applyPatch_valid h _ hq
  · exact P.applyPatch_valid h _ hq
  · exact P.applyPatch_valid h _ hq
  · exact NativeCCZKeyState.writeControl_opt_valid h cell _ hq
  · exact P.applyPatch_valid h _ hq
  · exact NativeCCZKeyState.writeControl_opt_valid h cell _ hq
  · exact P.applyPatch_valid h _ hq
  · exact P.applyPatch_valid h _ hq

end QSampVerif.TriorthogonalCCZ
