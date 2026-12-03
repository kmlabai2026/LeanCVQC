import Theorems.Lem_QSampVerif_ProtocolPreparationCircuits
import Theorems.Lem_QSampVerif_BrickworkSecretSwapProgram
import Theorems.Lem_QSampVerif_FixedAdjacentSwitchProgram

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

private def switchWires {n : ℕ} (upper : ℕ) (h : upper+1 < n) : Fin 3 ↪ Fin (n+1) where
  toFun := ![⟨upper,by omega⟩,⟨upper+1,by omega⟩,Fin.last n]
  inj' := by
    intro a b he
    have hv := congrArg (fun i : Fin (n+1) => i.val) he
    fin_cases a <;> fin_cases b
    · rfl
    · change upper = upper+1 at hv; omega
    · change upper = n at hv; omega
    · change upper+1 = upper at hv; omega
    · rfl
    · change upper+1 = n at hv; omega
    · change n = upper at hv; omega
    · change n = upper+1 at hv; omega
    · rfl

private def placedSwitchWires (k : PreparationTreeKind) (v : ℕ) (block : Fin k.logicalWires)
    (upper : ℕ) (h : upper+1 < 3*7^v) : Fin 3 ↪ Fin (k.physicalWires v) :=
  (switchWires upper h).trans (k.blockWithControl v block)

private theorem placedSwitchWires_values (k : PreparationTreeKind) (v : ℕ) (block : Fin k.logicalWires)
    (upper : ℕ) (h : upper+1 < 3*7^v) :
    (fun i : Fin 3 => (placedSwitchWires k v block upper h i).val) =
      ![block.val*(3*7^v)+upper,block.val*(3*7^v)+upper+1,k.logicalWires*(3*7^v)] := by
  have hBlock (q : ℕ) (hq : q < 3*7^v) :
      (k.blockWithControl v block ⟨q,by omega⟩).val = block.val*(3*7^v)+q := by
    change (if hp : q < 3*7^v then k.physicalBlock v block ⟨q,hp⟩ else
      (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))).val = _
    rw [dif_pos hq]
    change q+(3*7^v)*block.val = _
    ac_rfl
  have hLast : (k.blockWithControl v block (Fin.last (3*7^v))).val = k.logicalWires*(3*7^v) := by
    change (if hp : 3*7^v < 3*7^v then k.physicalBlock v block ⟨3*7^v,hp⟩ else
      (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))).val = _
    rw [dif_neg (Nat.lt_irrefl _)]
  funext i
  fin_cases i
  · exact hBlock upper (by omega)
  · exact hBlock (upper+1) h
  · exact hLast

private theorem switchPlacedSlots_eq (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (s : ℕ × Bool) (h : s.1+1 < 3*7^v) :
    (expandPermutationSwitch s h).map (Option.map (Steane.embedInstr (k.blockWithControl v j))) =
      (threeWireSwap s.2).map (Option.map (Steane.embedInstr (placedSwitchWires k v j s.1 h))) := by
  have hSmall : expandPermutationSwitch s h =
      (threeWireSwap s.2).map (Option.map (Steane.embedInstr (switchWires s.1 h))) := by
    exact (threeWireSwap_embed (switchWires s.1 h) s.2).symm
  rw [hSmall,List.map_map]
  apply List.map_congr_left
  intro g _
  cases g with
  | none => rfl
  | some g => cases g <;> rfl

/-- Compile one enabled or disabled neighboring switch on the actual
addresses of a specified resource block. -/
theorem placedSwitchSlots_polytime (k : PreparationTreeKind) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ v (j : Fin k.logicalWires) (s : ℕ × Bool) (h : s.1+1 < 3*7^v),
        f (tup [tup [unary (7^v),unary j.val],neighboringSwitchCode s]) =
          tup (((expandPermutationSwitch s h).map (Option.map (Steane.embedInstr (k.blockWithControl v j)))).map
            brickworkGateSlotCode) := by
  obtain ⟨switch,hSwitch,hs⟩ := brickworkSecretSwapSlots_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let b := argument (0 : Fin 3)
  let j := argument (1 : Fin 3)
  let row := argument (2 : Fin 3)
  let blockSize := mul (constant 3) b
  let base := mul j blockSize
  obtain ⟨upper,hUpper,hu⟩ := add base row
  obtain ⟨lower,hLower,hl⟩ := add (add base row) (constant 1)
  obtain ⟨control,hControl,hc⟩ := mul (constant k.logicalWires) blockSize
  let numbers (w : Str) := tup [field 0 (field 0 w),field 1 (field 0 w),field 0 (field 1 w)]
  have hNumbers : PolyTimeComputable numbers := by
    apply tuple_polytime [field 0 ∘ field 0,field 1 ∘ field 0,field 0 ∘ field 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact (hField 0).comp (hField 0)
    · exact (hField 1).comp (hField 0)
    · exact (hField 0).comp (hField 1)
  let physical (w : Str) := tup [upper (numbers w),lower (numbers w),control (numbers w)]
  have hPhysical : PolyTimeComputable physical := by
    apply tuple_polytime [upper ∘ numbers,lower ∘ numbers,control ∘ numbers]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hUpper.comp hNumbers
    · exact hLower.comp hNumbers
    · exact hControl.comp hNumbers
  let flag := field 1 ∘ field 1
  have hFlag : PolyTimeComputable flag := (hField 1).comp (hField 1)
  refine ⟨fun w => switch (tup [physical w,flag w]),hSwitch.comp (hPhysical.tup2 hFlag),?_⟩
  intro v j s h
  let a := tup [unary (7^v),unary j.val]
  let sCode := neighboringSwitchCode s
  let w := tup [a,sCode]
  have hFirst : field 0 w = a := hF 0 ![a,sCode]
  have hSecond : field 1 w = sCode := hF 1 ![a,sCode]
  have hData : numbers w = input (![7^v,j.val,s.1] : Fin 3 → ℕ) := by
    change tup [field 0 (field 0 w),field 1 (field 0 w),field 0 (field 1 w)] = _
    rw [hFirst,hSecond,show field 0 a = unary (7^v) from hF 0 ![unary (7^v),unary j.val],
      show field 1 a = unary j.val from hF 1 ![unary (7^v),unary j.val],
      show field 0 sCode = unary s.1 from hF 0 ![unary s.1,[s.2]]]
    rfl
  let e := placedSwitchWires k v j s.1 h
  have hPhys : physical w = tup (List.ofFn fun i => unary (e i).val) := by
    change tup [upper (numbers w),lower (numbers w),control (numbers w)] = _
    rw [hData,hu,hl,hc]
    have hAddr := placedSwitchWires_values k v j s.1 h
    change (fun i => (e i).val) = _ at hAddr
    rw [show (fun i => unary (e i).val) =
      (fun i => unary ((![j.val*(3*7^v)+s.1,j.val*(3*7^v)+s.1+1,k.logicalWires*(3*7^v)] : Fin 3 → ℕ) i))
      from congrArg (fun g : Fin 3 → ℕ => fun i => unary (g i)) hAddr]
    rfl
  have hFlagEq : flag w = [s.2] := by
    change field 1 (field 1 w) = _
    rw [hSecond]
    exact hF 1 ![unary s.1,[s.2]]
  change switch (tup [physical w,flag w]) = _
  rw [hPhys,hFlagEq,hs,← threeWireSwap_embed e s.2]
  rw [switchPlacedSlots_eq k v j s h]
  rfl

end QSampVerif.PreparationTreeKind
