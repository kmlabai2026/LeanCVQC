import Theorems.Lem_QSampVerif_BrickworkGatePlacements

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The private native slot's opcode and operand fields. An idle slot has
an empty tile word until the public padding is written. -/
def brickworkGateSlotCode {n : ℕ} : Option (Instr n) → Str
  | none => tup [unary 0,unary 0,unary 0]
  | some (.h i) => tup [unary 1,unary i.val,unary 0]
  | some (.s i) => tup [unary 2,unary i.val,unary 0]
  | some (.t i) => tup [unary 3,unary i.val,unary 0]
  | some (.x i) => tup [unary 4,unary i.val,unary 0]
  | some (.cnot i j _) => tup [unary 5,unary i.val,unary j.val]

private theorem constant_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  rw [← he]
  exact StringTransducers.rewriteBits_polytime ..

private theorem fixedTilePlacement_polytime (ts : List BrickworkTileInstruction) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ row,
      f (unary row) = brickworkTileBankCode (ts.map fun t => (row,t)) := by
  induction ts with
  | nil => exact ⟨fun _ => [],constant_polytime [],fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨f,hf,h⟩ := ih
    let emit (w : Str) := selfDelim (tup [w,unary t.index.val])
    have hId : PolyTimeComputable (id : Str → Str) := by
      have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
        funext w
        simp [StringTransducers.rewriteBits]
      rw [← he]
      exact StringTransducers.rewriteBits_polytime ..
    have hEmit : PolyTimeComputable emit :=
      StringTransducers.selfDelim_polytime.comp (hId.tup2 (constant_polytime _))
    refine ⟨fun w => emit w ++ f w,hEmit.append hf,?_⟩
    intro row
    change emit (unary row) ++ f (unary row) = _
    rw [h]
    rfl

private theorem routedCnotTileBank_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i j,
      f (tup [unary i,unary j]) = brickworkTileBankCode ((brickworkRoutedCnotTokens i j).map brickworkCnotTile) := by
  obtain ⟨route,hRoute,hr⟩ := brickworkRoutedCnotTokens_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  obtain ⟨direction,hDirection,hd⟩ := FiniteStateReadout.bounded_polytime 1
    (fun w => unary (if w.getD 0 false then 5 else 6))
  let token (w : Str) := selfDelim (tup [field 0 w,direction (field 1 w)])
  have hToken : PolyTimeComputable token :=
    StringTransducers.selfDelim_polytime.comp ((hField 0).tup2 (hDirection.comp (hField 1)))
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hToken
  refine ⟨map ∘ route,hMap.comp hRoute,?_⟩
  intro i j
  change map (route (tup [unary i,unary j])) = _
  rw [hr,hm,List.flatMap_map]
  have hAt (t : ℕ × Bool) : token (brickworkCnotTokenCode t) =
      selfDelim (brickworkTilePlacementCode (brickworkCnotTile t)) := by
    rcases t with ⟨row,b⟩
    change selfDelim (tup [field 0 (tup [unary row,[b]]),direction (field 1 (tup [unary row,[b]]))]) = _
    rw [show field 0 (tup [unary row,[b]]) = unary row from hF 0 ![unary row,[b]],
      show field 1 (tup [unary row,[b]]) = [b] from hF 1 ![unary row,[b]],hd [b] (by simp)]
    cases b <;> rfl
  simp only [brickworkTileBankCode,List.map_map,tup,List.flatMap_map,Function.comp_def,hAt]

private def localTiles : Fin 5 → List BrickworkTileInstruction :=
  ![[],[.upperH],[.upperT,.upperT],[.upperT],
    [.upperH,.upperT,.upperT,.upperT,.upperT,.upperH]]

/-- Render the active tile records of the actual private option-gate word.
Every gate type uses the same public slot padding in the next phase. -/
theorem brickworkGatePlacements_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (g : Option (Instr n)),
      f (brickworkGateSlotCode g) = brickworkTileBankCode (brickworkGatePlacements g) := by
  obtain ⟨pick,hPick,hp⟩ := unaryTupleLookup_polytime
  obtain ⟨cnot,hCnot,hc⟩ := routedCnotTileBank_polytime
  choose play hPlay hs using (fun i : Fin 5 => fixedTilePlacement_polytime (localTiles i))
  choose field hField hF using (fun i : Fin 3 => tupField_polytime i)
  let localCodes (w : Str) := (List.ofFn play).map fun g => g (field 1 w)
  let routed (w : Str) := cnot (tup [field 1 w,field 2 w])
  have hRouted : PolyTimeComputable routed := hCnot.comp ((hField 1).tup2 (hField 2))
  have hLocal : PolyTimeComputable (fun w => tup (localCodes w)) := by
    have h := tuple_polytime ((List.ofFn play).map fun g => g ∘ field 1) (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact (hPlay j).comp (hField 1))
    simpa only [localCodes,List.map_map,Function.comp_def] using h
  let casesWord (w : Str) := tup (localCodes w ++ [routed w])
  have hCases : PolyTimeComputable casesWord := by
    have he : casesWord = fun w => tup (localCodes w) ++ selfDelim (routed w) := by
      funext w
      simp [casesWord,tup,List.flatMap_append]
    rw [he]
    exact hLocal.append (StringTransducers.selfDelim_polytime.comp hRouted)
  refine ⟨fun w => pick (tup [field 0 w,casesWord w]),hPick.comp ((hField 0).tup2 hCases),?_⟩
  have hLocalCase (j : Fin 5) (i k : ℕ) :
      pick (tup [field 0 (tup [unary j.val,unary i,unary k]),casesWord (tup [unary j.val,unary i,unary k])]) =
        brickworkTileBankCode ((localTiles j).map (fun t => (i,t))) := by
    let w := tup [unary j.val,unary i,unary k]
    let xs := localCodes w ++ [routed w]
    have hj : j.val < (localCodes w).length := by simp [localCodes]
    have hx : j.val < xs.length := by simp [xs,localCodes]; omega
    change pick (tup [field 0 w,tup xs]) = _
    rw [show field 0 w = unary j.val from hF 0 ![unary j.val,unary i,unary k],hp xs j.val hx]
    change (localCodes w ++ [routed w])[j.val] = _
    rw [List.getElem_append_left hj]
    change ((List.ofFn play).map (fun g => g (field 1 w)))[j.val] = _
    rw [List.getElem_map,List.getElem_ofFn,show field 1 w = unary i from hF 1 ![unary j.val,unary i,unary k]]
    exact hs j i
  intro n g
  cases g with
  | none => exact hLocalCase 0 0 0
  | some g =>
    cases g with
    | h i => exact hLocalCase 1 i.val 0
    | s i => exact hLocalCase 2 i.val 0
    | t i => exact hLocalCase 3 i.val 0
    | x i => exact hLocalCase 4 i.val 0
    | cnot i j h =>
      let w := tup [unary 5,unary i.val,unary j.val]
      let xs := localCodes w ++ [routed w]
      have hLen : (localCodes w).length = 5 := by simp [localCodes]
      have hBound : 5 < xs.length := by simp [xs,hLen]
      change pick (tup [field 0 w,tup xs]) = _
      rw [show field 0 w = unary 5 from hF 0 ![unary 5,unary i.val,unary j.val],hp xs 5 hBound]
      change (localCodes w ++ [routed w])[5] = _
      have hR : (localCodes w ++ [routed w])[5] = routed w := by
        rw [List.getElem_append_right (by rw [hLen])]
        simp
      rw [hR]
      change cnot (tup [field 1 w,field 2 w]) = _
      rw [show field 1 w = unary i.val from hF 1 ![unary 5,unary i.val,unary j.val],
        show field 2 w = unary j.val from hF 2 ![unary 5,unary i.val,unary j.val],hc]
      rfl

end QSampVerif
