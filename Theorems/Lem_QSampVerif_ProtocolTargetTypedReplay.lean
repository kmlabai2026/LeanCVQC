import Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory
import Theorems.Lem_QSampVerif_ProtocolTargetCompiledReplay

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode

/-- The actual result at each completed logical gate is either a
rejection or the exact chronological physical chart with its live pads. -/
theorem targetLiveCompiledTrajectory {v depth ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (context : Str)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (seed : Str) {advance : Bool → Str → Str → Option Str} (completed : ℕ)
    (hCount : completed ≤ (compiledTargetWord lam C).length)
    (hSeed : ∃ (L : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C 0) (protocolPreparationJobs lam C))
      (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), seed = tup (L.rows global keys))
    (hNext : ∀ (i : Fin (compiledTargetWord lam C).length), i.val < completed →
      ∀ (L : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
        (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)) (state : Str),
        advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [context,unary i.val])
          (tup (L.rows global keys)) = some state →
        ∃ (L' : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
          (keys' : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (L'.rows global keys')) :
    let instructions := targetLiveCompiledInstructions lam C completed context
    let result (i : ℕ) := (instructions.take i).foldl (targetLiveAdvance advance) (some seed)
    (∀ i ≤ completed, ∀ state ∈ result i,
      ∃ (L : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
        (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (L.rows global keys)) ∧
    (∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤
        targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient) ∧
    ((result completed).isSome = true → ∀ i ≤ completed, (result i).isSome = true) := by
  intro instructions result
  let logical := ambientWidth C.n (targetTicketBits lam C)
  let capacity := targetLiveTableCapacity logical (3*7^v) ambient
  have hInstructions : instructions.length = completed := by simp [instructions,targetLiveCompiledInstructions]
  have hBranch (i : ℕ) (hi : i < completed) :
      result (i+1) = (result i).bind (advance (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i]'(hi.trans_le hCount)))
        (tup [context,unary i])) := by
    let q : Fin (compiledTargetWord lam C).length := ⟨i,hi.trans_le hCount⟩
    have hi' : i < instructions.length := by rwa [hInstructions]
    have hAt : instructions[i] = (PhysicalEmitter.gateTag (compiledTargetWord lam C)[q],tup [context,unary q.val]) :=
      (List.getElem_eq_iff hi').mpr (targetLiveCompiledInstructions_at lam C completed context q hi)
    unfold result
    rw [List.take_succ_eq_append_getElem hi',List.foldl_append,hAt,List.foldl_cons,List.foldl_nil]
    rfl
  have hInvariant (i : ℕ) (hi : i ≤ completed) (state : Str) (hs : state ∈ result i) :
      ∃ (L : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
        (keys : Fin logical → Pad (Positions v)), state = tup (L.rows global keys) := by
    induction i generalizing state with
    | zero =>
      have hEq : seed = state := Option.mem_some_iff.mp (show state ∈ some seed from hs)
      subst state
      exact hSeed
    | succ i ih =>
      have hi' : i < completed := Nat.lt_of_succ_le hi
      let g : Fin (compiledTargetWord lam C).length := ⟨i,hi'.trans_le hCount⟩
      rw [hBranch i hi'] at hs
      obtain ⟨prior,hPrior,hResult⟩ := Option.mem_bind_iff.mp hs
      obtain ⟨L,keys,hKeys⟩ := ih hi'.le prior hPrior
      exact hNext g hi' L keys state (hKeys ▸ hResult)
  refine ⟨hInvariant,?_,?_⟩
  · intro pre hp
    have hPre : instructions.take pre.length = pre := by
      obtain ⟨rest,hEq⟩ := hp
      rw [← hEq,List.take_append_of_le_length le_rfl,List.take_length]
    have hLength : pre.length ≤ completed := hp.length_le.trans_eq hInstructions
    rw [← hPre]
    change (encOpt (result pre.length)).length ≤ capacity
    cases hResult : result pre.length with
    | none => exact Nat.le_add_right 1 _
    | some state =>
      obtain ⟨L,keys,hState⟩ := hInvariant pre.length hLength state (by rw [hResult]; simp)
      rw [hState]
      exact L.rows_capacity global keys
  · intro hFull i hi
    have hList : instructions.take completed = instructions := List.take_of_length_le (by rw [hInstructions])
    rw [show result completed = instructions.foldl (targetLiveAdvance advance) (some seed) by unfold result; rw [hList]] at hFull
    let rest := instructions.drop i
    have hSplit : instructions = instructions.take i ++ rest := (List.take_append_drop i instructions).symm
    rw [hSplit,List.foldl_append] at hFull
    change (rest.foldl (targetLiveAdvance advance) (result i)).isSome = true at hFull
    cases h : result i with
    | some s => rfl
    | none =>
      have hNone (rs : List (Bool × Str)) : rs.foldl (targetLiveAdvance advance) none = none := by
        induction rs with
        | nil => rfl
        | cons r rs ih => exact ih
      rw [h,hNone] at hFull
      cases hFull

end QSampVerif
