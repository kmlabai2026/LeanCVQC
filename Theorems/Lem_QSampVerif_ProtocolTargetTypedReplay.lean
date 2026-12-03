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

/-- Replaying earlier completed gates in a shorter view gives the same
live state once the current gate callbacks agree on their original
clipped reply windows. -/
theorem targetLiveCompiledTrajectory_samePrefix (lam : ℕ) (C : TargetCircuit) (context earlier : Str)
    {advance : Bool → Str → Str → Option Str} (seed : Str) (full take : ℕ)
    (hFull : full ≤ (compiledTargetWord lam C).length) (hTake : take ≤ full) :
    let history := targetLiveCompiledInstructions lam C full context
    let earlierRecords := targetLiveCompiledInstructions lam C take earlier
    let state (j : ℕ) := (history.take j).foldl (targetLiveAdvance advance) (some seed)
    (∀ (i : Fin (compiledTargetWord lam C).length), i.val < take → ∀ s ∈ state i.val,
      advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [context,unary i.val]) s =
        advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [earlier,unary i.val]) s) →
    earlierRecords.foldl (targetLiveAdvance advance) (some seed) = state take := by
  intro history firstHistory state hStep
  have hFirst : firstHistory.length = take := by simp [firstHistory,targetLiveCompiledInstructions]
  have hHistory : history.length = full := by simp [history,targetLiveCompiledInstructions]
  have hAt (j : ℕ) (hi : j ≤ take) :
      (firstHistory.take j).foldl (targetLiveAdvance advance) (some seed) = state j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj : j < take := Nat.lt_of_succ_le hi
      let i : Fin (compiledTargetWord lam C).length := ⟨j,(hj.trans_le hTake).trans_le hFull⟩
      have hEarly : j < firstHistory.length := by rwa [hFirst]
      have hLate : j < history.length := by rw [hHistory]; exact hj.trans_le hTake
      let tag := PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]
      have hFirstRecord : firstHistory[j] = (tag,tup [earlier,unary j]) := (List.getElem_eq_iff hEarly).mpr
        (targetLiveCompiledInstructions_at lam C take earlier i hj)
      have hLastRecord : history[j] = (tag,tup [context,unary j]) := (List.getElem_eq_iff hLate).mpr
        (targetLiveCompiledInstructions_at lam C full context i (hj.trans_le hTake))
      change (firstHistory.take (j+1)).foldl (targetLiveAdvance advance) (some seed) =
        (history.take (j+1)).foldl (targetLiveAdvance advance) (some seed)
      rw [List.take_succ_eq_append_getElem hEarly,List.take_succ_eq_append_getElem hLate,
        List.foldl_append,List.foldl_append,hFirstRecord,hLastRecord,ih hj.le]
      change (state j).bind (advance tag (tup [earlier,unary j])) =
        (state j).bind (advance tag (tup [context,unary j]))
      cases h : state j with
      | none => rfl
      | some s =>
        have hMem : s ∈ state i.val := by change s ∈ state j; rw [h]; simp
        exact (hStep i hj s hMem).symm
  have hComplete := hAt take le_rfl
  rw [List.take_of_length_le hFirst.le] at hComplete
  exact hComplete

/-- A literal successor in the accepted compiled replay is precisely the
corresponding compiled gate callback on its preceding live record. -/
theorem targetLiveCompiledTrajectory_step_at (lam : ℕ) (C : TargetCircuit) (ctx seed : Str)
    {advance : Bool → Str → Str → Option Str} (n : ℕ) (i : Fin (compiledTargetWord lam C).length) (hi : i.val < n)
    (state next : Str) :
    let instructions := targetLiveCompiledInstructions lam C n ctx
    let current (j : ℕ) := (instructions.take j).foldl (targetLiveAdvance advance) (some seed)
    current i.val = some state → current (i.val+1) = some next →
    advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) state = some next := by
  intro instructions current hState hNext
  have hFit : i.val < instructions.length := by
    simpa only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range] using hi
  have hAt : instructions[i.val] = (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i],tup [ctx,unary i.val]) :=
    (List.getElem_eq_iff hFit).mpr (targetLiveCompiledInstructions_at lam C n ctx i hi)
  change (instructions.take (i.val+1)).foldl (targetLiveAdvance advance) (some seed) = some next at hNext
  rw [List.take_succ_eq_append_getElem hFit,List.foldl_append,hAt] at hNext
  change targetLiveAdvance advance (current i.val) _ = some next at hNext
  rw [hState] at hNext
  exact hNext

/-- An honest callback that returns the updated live rows advances the
actual bounded replay by one compiled instruction. -/
theorem targetLiveCompiledTrajectory_step_accepts (lam : ℕ) (C : TargetCircuit) (ctx seed : Str)
    {advance : Bool → Str → Str → Option Str} (n : ℕ) (i : Fin (compiledTargetWord lam C).length) (hi : i.val < n)
    (before after : Str) :
    let instructions := targetLiveCompiledInstructions lam C n ctx
    let current (j : ℕ) := (instructions.take j).foldl (targetLiveAdvance advance) (some seed)
    current i.val = some before →
    advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) before = some after →
    current (i.val+1) = some after := by
  intro instructions current hBefore hAdvance
  have hFit : i.val < instructions.length := by
    simpa only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range] using hi
  have hAt : instructions[i.val] = (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i],tup [ctx,unary i.val]) :=
    (List.getElem_eq_iff hFit).mpr (targetLiveCompiledInstructions_at lam C n ctx i hi)
  change (instructions.take (i.val+1)).foldl (targetLiveAdvance advance) (some seed) = some after
  rw [List.take_succ_eq_append_getElem hFit,List.foldl_append,hAt]
  change targetLiveAdvance advance (current i.val) _ = some after
  rw [hBefore]
  exact hAdvance

end QSampVerif
