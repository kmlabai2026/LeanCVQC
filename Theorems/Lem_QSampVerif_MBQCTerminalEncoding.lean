import Theorems.Lem_QSampVerif_MBQCHonestRoundTemplate
import Theorems.Lem_QSampVerif_NativeTemplateStream

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

private def outIndex (a : Fin 3 → ℕ) : ℕ := a 2 + a 0*(a 1-1)

private theorem outIndex_program : HasProgram outIndex :=
  add (argument 2) (mul (argument 0) (sub (argument 1) (constant 1)))

private def outWork (j : ℕ) (a : Fin 3 → ℕ) : ℕ := a 1*a 0 + (j + 7 * outIndex a)

private theorem outWork_program (j : ℕ) : HasProgram (outWork j) :=
  add (mul (argument 1) (argument 0)) (add (constant j) (mul (constant 7) outIndex_program))

private def OutSpec := { p : ℕ × ℕ × ℕ // p.2.2 < p.1 ∧ 0 < p.2.1 }

private def outPlacement (d : OutSpec) : Fin 7 ↪ Fin (MBQCQuantumGrid.width d.val.1 d.val.2.1) :=
  (MBQCQuantumGrid.affine d.val.1 d.val.2.1).downgradePlacement ⟨d.val.2.2,d.property.1⟩
    ⟨d.val.2.1-1,by have h := d.property.2; omega⟩

private theorem outRound_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ) (row : Fin rows) (h : 0 < cols),
      f (input (![rows,cols,row.val] : Fin 3 → ℕ)) =
        roundCode (((MBQCQuantumGrid.affine rows cols).downgradePorts row ⟨cols-1,by omega⟩).step) := by
  let a (d : OutSpec) : Fin 3 → ℕ := ![d.val.1,d.val.2.1,d.val.2.2]
  let value : Fin 7 → (Fin 3 → ℕ) → ℕ := ![outIndex,outWork 6,outWork 4,outWork 0,outWork 1,outWork 2,outWork 3]
  have hP (j : Fin 7) : HasProgram (value j) := by
    fin_cases j
    · exact outIndex_program
    all_goals apply outWork_program
  have hAt (d : OutSpec) (j : Fin 7) : value j (a d) = (outPlacement d j).val := by
    fin_cases j <;> rfl
  obtain ⟨wires,hWires,hw⟩ := NativeTemplateStream.wireList_polytime a outPlacement value hP hAt
  obtain ⟨remap,hRemap,hr⟩ := remapRoundCode_polytime
  let code := roundCode MBQCDowngradePorts.standard.step
  let fixed := StringTransducers.rewriteBits code [] (fun _ => [])
  have hFixed : PolyTimeComputable fixed := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => remap (tup [wires w,fixed w]),hRemap.comp (hWires.tup2 hFixed),?_⟩
  intro rows cols row h
  let d : OutSpec := ⟨(rows,cols,row.val),row.isLt,h⟩
  let w := input (a d)
  have hf : fixed w = code := by simp [fixed,StringTransducers.rewriteBits]
  change remap (tup [wires w,fixed w]) = _
  rw [hf,hw d,hr]
  unfold outPlacement
  rw [MBQCQuantumGrid.downgradePlacement_step]

/-- Generate every terminal downgrade round from the public copy dimensions. -/
theorem affineMBQCDowngradeSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ), f (input (![rows,cols] : Fin 2 → ℕ)) =
      tup ((MBQCQuantumGrid.affine rows cols).downgradeSchedule.map roundCode) := by
  obtain ⟨out,hOut,ho⟩ := outRound_polytime
  have hCount : HasProgram (fun a : Fin 2 → ℕ => if 0 < a 1 then a 0 else 0) :=
    ifLt (constant 0) (argument 1) (argument 0) (constant 0)
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedTupleRows_polytime
    (StringTransducers.selfDelim_polytime.comp hOut) hCount
  refine ⟨f,hf,?_⟩
  intro rows cols
  rw [hs]
  change ((List.range (if 0 < cols then rows else 0)).flatMap (fun i => selfDelim
    (out (input (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i))))) = _
  by_cases h : 0 < cols
  · let step (r : Fin rows) := ((MBQCQuantumGrid.affine rows cols).downgradePorts r ⟨cols-1,by omega⟩).step
    rw [if_pos h,MBQCQuantumGrid.downgradeSchedule,dif_pos h]
    have hElem (i : ℕ) (hi : i < rows) :
        out (input (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i)) = roundCode (step ⟨i,hi⟩) := by
      have ha : (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i) = ![rows,cols,i] := by
        funext j
        fin_cases j <;> rfl
      rw [ha]
      exact ho rows cols ⟨i,hi⟩ h
    have hList : (List.range rows).map (fun i => out (input (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i))) =
        (List.ofFn step).map roundCode := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hI : i < rows := by simpa only [List.length_map,List.length_range] using hi
        rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_ofFn]
        exact hElem i hI
    unfold tup
    rw [← hList,List.flatMap_map]
  · simp [h,MBQCQuantumGrid.downgradeSchedule,tup]

end QSampVerif
