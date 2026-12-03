import Theorems.Lem_QSampVerif_ProtocolTargetNativeReadouts
import Theorems.Lem_QSampVerif_FiniteStateReadout
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout

/-- The terminal report is accepted exactly when every packet decodes.
All decoded bit values are returned in their chronological order. -/
def targetTerminalOutput (answers : List (Option Bool)) : Option Str :=
  if answers.all Option.isSome then some (answers.map fun answer => answer.getD false) else none

theorem targetTerminalOutput_isSome (answers : List (Option Bool)) :
    (targetTerminalOutput answers).isSome = answers.all Option.isSome := by
  unfold targetTerminalOutput
  cases answers.all Option.isSome <;> rfl

/-- An accepted sample records exactly the successful bit decoded at each
terminal position. -/
theorem targetTerminalOutput_eq_some_iff (answers : List (Option Bool)) (sample : Str) :
    targetTerminalOutput answers = some sample ↔ answers = sample.map some := by
  constructor
  · intro h
    have hPresent : answers.all Option.isSome = true := by
      rw [← targetTerminalOutput_isSome,h]
      rfl
    have hBits : answers.map (fun answer => answer.getD false) = sample := by
      unfold targetTerminalOutput at h
      rw [if_pos hPresent,Option.some.injEq] at h
      exact h
    rw [← hBits,List.map_map]
    have hMap : answers.map ((some : Bool → Option Bool) ∘ fun answer => answer.getD false) = answers.map id := by
      apply List.map_congr_left
      intro answer hMem
      have hs := List.all_eq_true.mp hPresent answer hMem
      obtain ⟨bit,rfl⟩ := Option.isSome_iff_exists.mp hs
      rfl
    simpa only [List.map_id] using hMap.symm
  · rintro rfl
    unfold targetTerminalOutput
    have hPresent : (sample.map some).all Option.isSome = true := by simp
    rw [if_pos hPresent,List.map_map]
    change some (sample.map id) = some sample
    rw [List.map_id]

theorem targetTerminalOutput_nativeOrder (lam : ℕ) (C : TargetCircuit)
    (x : Qubits (ambientWidth C.n (targetTicketBits lam C))) :
    targetTerminalOutput ((targetTerminalWires lam C).map (fun i => some (x i))) =
      ambientReadout (targetTicketBits lam C) C x := by
  rw [← targetTerminalWires_readout]
  unfold targetTerminalOutput
  simp only [List.all_map,Function.comp_def,Option.isSome_some,List.map_map,Option.getD_some]
  rw [if_pos (List.all_eq_true.mpr fun _ _ => rfl)]

private theorem mapTerminalAnswer_polytime (spec : Option Bool → Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ answers : List (Option Bool),
      f (tup (answers.map encOptBool)) = answers.map spec := by
  let field (w : Str) := [spec (if w.getD 0 false then some (w.getD 1 false) else none)]
  obtain ⟨read,hRead,hr⟩ := FiniteStateReadout.bounded_polytime 2 field
  have hField (answer : Option Bool) : read (encOptBool answer) = [spec answer] := by
    rw [hr _ (by cases answer <;> simp [encOptBool])]
    cases answer <;> rfl
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hRead
  refine ⟨f,hf,?_⟩
  intro answers
  rw [h,List.flatMap_map,List.flatMap_congr (fun x _ => hField x)]
  induction answers with
  | nil => rfl
  | cons a tail ih => simp [ih]

/-- Assemble the final verifier output from the actual terminal decoder
replies. Their success flags determine acceptance and their bits determine
the returned sample. -/
theorem targetTerminalOutput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ answers : List (Option Bool), f (tup (answers.map encOptBool)) = encOpt (targetTerminalOutput answers) := by
  obtain ⟨flags,hFlags,hf⟩ := mapTerminalAnswer_polytime Option.isSome
  obtain ⟨bits,hBits,hb⟩ := mapTerminalAnswer_polytime (fun v => v.getD false)
  obtain ⟨select,hSelect,hs⟩ := unaryTupleLookup_polytime
  let check (w : Str) := unary (w.foldl Bool.and true).toNat
  have hCheck : PolyTimeComputable check := FiniteStateReadout.polytime Bool.and (fun b => unary b.toNat) true
  have hFold (w : Str) (b : Bool) : w.foldl Bool.and b = (b && w.all id) := by
    induction w generalizing b with
    | nil => cases b <;> rfl
    | cons a w ih => simp [ih,Bool.and_assoc]
  let fail := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hFail : PolyTimeComputable fail := StringTransducers.rewriteBits_polytime ..
  let accept (w : Str) := true :: bits w
  have hAccept : PolyTimeComputable accept := (StringTransducers.prepend_polytime [true]).comp hBits
  refine ⟨fun w => select (tup [check (flags w),tup [fail w,accept w]]),
    hSelect.comp ((hCheck.comp hFlags).tup2 (hFail.tup2 hAccept)),?_⟩
  intro answers
  let w := tup (answers.map encOptBool)
  have hFail' : fail w = [false] := by simp [fail,StringTransducers.rewriteBits]
  have hFlag' : check (flags w) = unary (answers.all Option.isSome).toNat := by
    change unary (List.foldl Bool.and true (flags w)).toNat = _
    rw [show flags w = answers.map Option.isSome from hf answers,hFold]
    simp [List.all_map]
  have hAccept' : accept w = encOpt (some (answers.map fun a => a.getD false)) :=
    congrArg (fun xs => true::xs) (hb answers)
  change select (tup [check (flags w),tup [fail w,accept w]]) = _
  rw [hFlag',hFail',hAccept']
  unfold targetTerminalOutput
  by_cases h : answers.all Option.isSome = true
  · rw [h]
    change select (tup [unary 1,tup [[false],encOpt (some _)]]) = _
    rw [hs [[false],encOpt (some _)] 1 (by simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT])]
    rfl
  · have hh : answers.all Option.isSome = false := Bool.eq_false_of_not_eq_true h
    rw [hh]
    change select (tup [unary 0,tup [[false],encOpt (some _)]]) = _
    rw [hs [[false],encOpt (some _)] 0 (by simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT])]
    rfl

end QSampVerif
