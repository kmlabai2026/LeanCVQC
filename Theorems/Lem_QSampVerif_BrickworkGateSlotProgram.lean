import Theorems.Lem_QSampVerif_BrickworkGatePlacementProgram
import Theorems.Lem_QSampVerif_BrickworkFixedGateSlots

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic HNTest

private def brickworkRawAngles {rows : ℕ} (hr : 2 ≤ rows) (strips : List (BrickworkStripPair rows)) : List (ZMod 8) :=
  (brickworkAngleColumns hr strips).flatMap List.ofFn

private theorem brickworkRawAngles_append {rows : ℕ} (hr : 2 ≤ rows) (a b : List (BrickworkStripPair rows)) :
    brickworkRawAngles hr (a++b) = brickworkRawAngles hr a ++ brickworkRawAngles hr b := by
  simp only [brickworkRawAngles,brickworkAngleColumns,realCopyBrickworkActions,List.flatMap_append,List.filterMap_append]

private theorem brickworkRawAngles_blank {rows : ℕ} (hr : 2 ≤ rows) (l : ℕ) :
    brickworkRawAngles hr (List.replicate l (BrickworkStripPair.idle rows)) = List.replicate (l*(8*rows)) 0 := by
  induction l with
  | zero => simp only [List.replicate_zero,Nat.zero_mul]; rfl
  | succ l ih =>
    rw [List.replicate_succ,show BrickworkStripPair.idle rows :: List.replicate l (BrickworkStripPair.idle rows) =
      [BrickworkStripPair.idle rows] ++ List.replicate l (BrickworkStripPair.idle rows) from rfl,
      brickworkRawAngles_append,ih,show brickworkRawAngles hr [BrickworkStripPair.idle rows] =
        List.replicate (8*rows) 0 from brickworkAngleColumns_idle hr,← List.replicate_add]
    congr 1
    exact (Nat.add_comm _ _).trans (Nat.succ_mul l (8*rows)).symm

private theorem mbqcAnglesWord_append (a b : List (ZMod 8)) :
    mbqcAnglesWord (a++b) = mbqcAnglesWord a ++ mbqcAnglesWord b := by
  simp only [mbqcAnglesWord,List.map_append,tup,List.flatMap_append]

/-- A single gate slot has the same logical tiles as the unpadded
compiler, followed by the precise number of fully idle strip pairs. -/
theorem brickworkGateSlot_rawAngles {n : ℕ} (g : Option (Instr n)) :
    brickworkRawAngles (by omega) (brickworkGateSlot g) =
      brickworkTileBankAngles (n+2) (brickworkGatePlacements g) ++
        List.replicate ((brickworkGateSlotStrips n-(brickworkGatePlacements g).length)*(8*(n+2))) 0 := by
  have hAngles := brickworkCompiledPlacements_angles [g.toList]
  have hRaw : brickworkRawAngles (by omega) (brickworkCompiledStrips [g.toList]) =
      brickworkTileBankAngles (n+2) (brickworkGatePlacements g) := by
    change brickworkRawAngles (by omega) (brickworkCompiledStrips [g.toList]) ++ List.replicate (n+2) 0 =
      brickworkTileBankAngles (n+2) (brickworkCompiledPlacements [g.toList]) ++ List.replicate (n+2) 0 at hAngles
    rw [brickworkCompiledPlacements_gateSlot] at hAngles
    exact List.append_cancel_right hAngles
  have hSize : (brickworkCompiledStrips [g.toList]).length = (brickworkGatePlacements g).length := by
    rw [← brickworkCompiledPlacements_gateSlot]
    simp [brickworkCompiledStrips,brickworkCompiledPlacements,BrickworkPairGate.tilePlacements,List.length_flatMap]
  rw [brickworkGateSlot,brickworkFixedStrips,brickworkRawAngles_append,brickworkRawAngles_blank,hRaw,hSize]

private theorem zeroAngleWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n, f (unary n) = mbqcAnglesWord (List.replicate n 0) := by
  let code := selfDelim (brickworkAngleCode 0)
  let f := StringTransducers.rewriteBits [] [] (fun _ => code)
  refine ⟨f,StringTransducers.rewriteBits_polytime ..,?_⟩
  intro n
  simp only [f,StringTransducers.rewriteBits,unary,List.nil_append,List.append_nil,
    mbqcAnglesWord,List.map_replicate,tup]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.flatMap_cons,ih]
    rfl

private theorem placementCount_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ ts, f (brickworkTileBankCode ts) = unary ts.length := by
  let one := StringTransducers.rewriteBits [true] [] (fun _ => [])
  have hOne : PolyTimeComputable one := StringTransducers.rewriteBits_polytime ..
  obtain ⟨f,hf,h⟩ := StackMachineComposition.TupleMap.map_polytime hOne
  refine ⟨f,hf,?_⟩
  intro ts
  rw [brickworkTileBankCode,h,List.flatMap_map]
  have hOneEq (w : Str) : one w = [true] := by simp [one,StringTransducers.rewriteBits]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,hOneEq,ih]
    rfl

private theorem slotInactiveAngles_program :
    HasProgram (fun a : Fin 2 → ℕ => (brickworkGateSlotStrips (a 0)-a 1)*(8*(a 0+2))) := by
  let n := argument (0 : Fin 2)
  let width := add n (constant 2)
  have hSlots : HasProgram (fun a : Fin 2 → ℕ => brickworkGateSlotStrips (a 0)) :=
    mul (constant 6) (add (mul (constant 12) width) (constant 1))
  exact mul (sub hSlots (argument 1)) (mul (constant 8) width)

/-- Compile the angle bank of a single native gate, including unused
positions inside its fixed public slot. -/
theorem brickworkGateSlotAngleWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ n (g : Option (Instr n)),
      f (tup [unary n,brickworkGateSlotCode g]) =
        mbqcAnglesWord (brickworkRawAngles (by omega) (brickworkGateSlot g)) := by
  obtain ⟨placements,hPlacements,hp⟩ := brickworkGatePlacements_polytime
  obtain ⟨active,hActive,ha⟩ := brickworkTileBankAngles_polytime
  obtain ⟨count,hCount,hc⟩ := placementCount_polytime
  obtain ⟨inactive,hInactive,hi⟩ := slotInactiveAngles_program
  obtain ⟨zero,hZero,hz⟩ := zeroAngleWord_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let width := StringTransducers.rewriteBits [true,true] [] (fun b => [b])
  have hWidth : PolyTimeComputable width := StringTransducers.rewriteBits_polytime ..
  let tiles := placements ∘ field 1
  have hTiles : PolyTimeComputable tiles := hPlacements.comp (hField 1)
  let live (w : Str) := active (tup [width (field 0 w),tiles w])
  have hLive : PolyTimeComputable live := hActive.comp ((hWidth.comp (hField 0)).tup2 hTiles)
  let tail (w : Str) := zero (inactive (tup [field 0 w,count (tiles w)]))
  have hTail : PolyTimeComputable tail := hZero.comp (hInactive.comp ((hField 0).tup2 (hCount.comp hTiles)))
  refine ⟨fun w => live w ++ tail w,hLive.append hTail,?_⟩
  intro n g
  let w := tup [unary n,brickworkGateSlotCode g]
  have hn : field 0 w = unary n := hF 0 ![unary n,brickworkGateSlotCode g]
  have hT : tiles w = brickworkTileBankCode (brickworkGatePlacements g) := by
    change placements (field 1 w) = _
    rw [show field 1 w = brickworkGateSlotCode g from hF 1 ![unary n,brickworkGateSlotCode g],hp]
  have hWide : width (field 0 w) = unary (n+2) := by
    rw [hn]
    simp [width,StringTransducers.rewriteBits,unary,List.replicate_succ]
  have hAct : live w = mbqcAnglesWord (brickworkTileBankAngles (n+2) (brickworkGatePlacements g)) := by
    change active (tup [width (field 0 w),tiles w]) = _
    rw [hWide,hT,ha]
  have hPad : tail w =
      mbqcAnglesWord (List.replicate ((brickworkGateSlotStrips n-(brickworkGatePlacements g).length)*(8*(n+2))) 0) := by
    change zero (inactive (tup [field 0 w,count (tiles w)])) = _
    rw [hn,hT,hc]
    rw [show inactive (tup [unary n,unary (brickworkGatePlacements g).length]) =
      unary ((brickworkGateSlotStrips n-(brickworkGatePlacements g).length)*(8*(n+2))) from
      hi ![n,(brickworkGatePlacements g).length],hz]
  change live w ++ tail w = _
  rw [hAct,hPad,brickworkGateSlot_rawAngles,mbqcAnglesWord_append]

/-- Generate the full fixed-slot angle bank in the same encoding used
by the private MBQC plans. The terminal column is appended once. -/
theorem brickworkFixedGateSlotsAngleWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (n : ℕ) (gs : List (Option (Instr n))),
      f (tup [unary n,tup (gs.map brickworkGateSlotCode)]) =
        mbqcAnglesWord (brickworkMBQCAngles (by omega) (brickworkFixedGateSlots gs)) := by
  obtain ⟨gate,hGate,hg⟩ := brickworkGateSlotAngleWord_polytime
  obtain ⟨join,hJoin,hj⟩ := TupleSharedHeader.prependHeader_polytime
  obtain ⟨map,hMap,hm⟩ := StackMachineComposition.TupleMap.map_polytime hGate
  obtain ⟨zero,hZero,hz⟩ := zeroAngleWord_polytime
  choose field hField hF using (fun i : Fin 2 => tupField_polytime i)
  let width := StringTransducers.rewriteBits [true,true] [] (fun b => [b])
  have hWidth : PolyTimeComputable width := StringTransducers.rewriteBits_polytime ..
  let tokens (w : Str) := join (selfDelim (field 0 w) ++ field 1 w)
  have hTokens : PolyTimeComputable tokens :=
    hJoin.comp ((StringTransducers.selfDelim_polytime.comp (hField 0)).append (hField 1))
  refine ⟨fun w => map (tokens w) ++ zero (width (field 0 w)),
    (hMap.comp hTokens).append (hZero.comp (hWidth.comp (hField 0))),?_⟩
  intro n gs
  let t := tup (gs.map brickworkGateSlotCode)
  let w := tup [unary n,t]
  have hW : field 0 w = unary n := hF 0 ![unary n,t]
  have hT : field 1 w = t := hF 1 ![unary n,t]
  have hPlans : map (tokens w) =
      mbqcAnglesWord (brickworkRawAngles (by omega) (brickworkFixedGateSlots gs)) := by
    change map (join (selfDelim (field 0 w) ++ field 1 w)) = _
    rw [hW,hT,show t = tup (gs.map brickworkGateSlotCode) from rfl,hj,hm,List.flatMap_map,List.flatMap_map]
    clear hW hT w t
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons,hg n g,ih]
      change _ = mbqcAnglesWord (brickworkRawAngles (by omega) (brickworkGateSlot g ++ brickworkFixedGateSlots gs))
      rw [brickworkRawAngles_append,mbqcAnglesWord_append]
  have hTerminal : width (field 0 w) = unary (n+2) := by
    rw [hW]
    simp [width,StringTransducers.rewriteBits,unary,List.replicate_succ]
  change map (tokens w) ++ zero (width (field 0 w)) = _
  rw [hPlans,hTerminal,hz,← mbqcAnglesWord_append]
  rfl

end QSampVerif
