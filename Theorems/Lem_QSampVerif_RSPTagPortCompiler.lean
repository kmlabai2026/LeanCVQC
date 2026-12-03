import Theorems.Lem_QSampVerif_RSPHonestTagPlacement
import Theorems.Lem_QSampVerif_UnaryVariableDivision
import Theorems.Lem_QSampVerif_NativeTemplateStream
import Theorems.Lem_QSampVerif_HonestSourceEvalPacket

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity UnaryTupleArithmetic HonestSourceEval TicketWordAssembly

private theorem unaryMod {k : ℕ} {f g : (Fin k → ℕ) → ℕ}
    (hf : HasProgram f) (hg : HasProgram g) : HasProgram (fun w => f w % g w) := by
  have he : (fun w => f w - g w * (f w / g w)) = fun w => f w % g w := by
    funext w
    have h := Nat.div_add_mod (f w) (g w)
    omega
  rw [← he]
  exact sub hf (mul hg (UnaryVariableDivision.div hf hg))

/-- A graph row is decoded by division of its unary ordinal. The last two
coordinates are offsets from the start of the nine-qubit retained banks. -/
def tagPortRow (w : Fin 2 → ℕ) : Fin 4 → ℕ :=
  let r := w 0
  let row := w 1
  let v := row / 4
  let dir := row % 4
  let x := v / r
  let y := v % r
  let extra := (dir % 2) % r
  let shift (z : ℕ) := (((2 % r) * z) % r + extra) % r
  let nx := if dir < 2 then (x + shift y) % r else x
  let ny := if dir < 2 then y else (y + shift x) % r
  ![v, nx * r + ny, dir + 1, dir + 5]

theorem tagPortRow_component_polytime (j : Fin 4) : HasProgram (fun w => tagPortRow w j) := by
  let r (w : Fin 2 → ℕ) := w 0
  let row (w : Fin 2 → ℕ) := w 1
  let v (w : Fin 2 → ℕ) := row w / 4
  let d (w : Fin 2 → ℕ) := row w % 4
  let x (w : Fin 2 → ℕ) := v w / r w
  let y (w : Fin 2 → ℕ) := v w % r w
  let extra (w : Fin 2 → ℕ) := (d w % 2) % r w
  let shift (z : (Fin 2 → ℕ) → ℕ) (w : Fin 2 → ℕ) := ((((2 % r w) * z w) % r w) + extra w) % r w
  have hR : HasProgram r := argument 0
  have hRow : HasProgram row := argument 1
  have hv : HasProgram v := UnaryVariableDivision.div hRow (constant 4)
  have hd : HasProgram d := unaryMod hRow (constant 4)
  have hx : HasProgram x := UnaryVariableDivision.div hv hR
  have hy : HasProgram y := unaryMod hv hR
  have hExtra : HasProgram extra := unaryMod (unaryMod hd (constant 2)) hR
  have hShift (z : (Fin 2 → ℕ) → ℕ) (hz : HasProgram z) : HasProgram (shift z) :=
    unaryMod (add (unaryMod (mul (unaryMod (constant 2) hR) hz) hR) hExtra) hR
  have hX : HasProgram (fun w => if d w < 2 then (x w + shift y w) % r w else x w) :=
    ifLt hd (constant 2) (unaryMod (add hx (hShift y hy)) hR) hx
  have hY : HasProgram (fun w => if d w < 2 then y w else (y w + shift x w) % r w) :=
    ifLt hd (constant 2) hy (unaryMod (add hy (hShift x hx)) hR)
  fin_cases j
  · exact hv
  · exact add (mul hX hR) hY
  · exact add hd (constant 1)
  · exact add hd (constant 5)

variable (r : ℕ) [NeZero r]

private theorem ordinal_div (e : RSPTagEdge r) : (rspTagEdgeOrder r e).val / 4 = (rspTagVertexOrder r e.1).val := by
  change (e.2.val + 4 * (rspTagVertexOrder r e.1).val) / 4 = _
  have h := e.2.isLt
  omega

private theorem ordinal_mod (e : RSPTagEdge r) : (rspTagEdgeOrder r e).val % 4 = e.2.val := by
  change (e.2.val + 4 * (rspTagVertexOrder r e.1).val) % 4 = _
  have h := e.2.isLt
  omega

private theorem vertex_quotient (v : RSPTagVertex r) : (rspTagVertexOrder r v).val / r = v.1.val := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hy : v.2.val < r := ZMod.val_lt v.2
  rw [rspTagVertexOrder_index, Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hy, zero_add]

private theorem vertex_remainder (v : RSPTagVertex r) : (rspTagVertexOrder r v).val % r = v.2.val := by
  rw [rspTagVertexOrder_index, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ZMod.val_lt v.2)]

/-- The unary row program computes exactly the endpoints and private port
offsets of the verifier's Margulis graph, even for self-loops. -/
theorem tagPortRow_exact (e : RSPTagEdge r) :
    tagPortRow (![r, (rspTagEdgeOrder r e).val] : Fin 2 → ℕ) =
      ![(rspTagVertexOrder r (rspTagPort r (e, false)).1).val,
        (rspTagVertexOrder r (rspTagPort r (e, true)).1).val,
        (rspTagPort r (e, false)).2.val + 1, (rspTagPort r (e, true)).2.val + 1] := by
  have h2 : (2 : ZMod r).val = 2 % r := ZMod.val_natCast r 2
  have h1 : (1 : ZMod r).val = 1 % r := ZMod.val_one_eq_one_mod r
  funext j
  fin_cases j
  · change (rspTagEdgeOrder r e).val / 4 = (rspTagVertexOrder r e.1).val
    exact ordinal_div r e
  · rw [show (rspTagPort r (e, true)).1 = rspTagForward r e.2 e.1 from rfl]
    let row := (rspTagEdgeOrder r e).val
    let d := row % 4
    let v := row / 4
    let h (u : ℕ) := ((2 % r * u) % r + (d % 2) % r) % r
    change (if d < 2 then (v / r + h (v % r)) % r else v / r) * r +
      (if d < 2 then v % r else (v % r + h (v / r)) % r) =
        (rspTagVertexOrder r (rspTagForward r e.2 e.1)).val
    dsimp only [h]
    rw [rspTagVertexOrder_index, show d = e.2.val from ordinal_mod r e,
      show v = (rspTagVertexOrder r e.1).val from ordinal_div r e,
      vertex_quotient r e.1, vertex_remainder r e.1]
    obtain ⟨w, direction⟩ := e
    fin_cases direction <;>
      simp [rspTagForward, ZMod.val_add, ZMod.val_mul, h2, h1]
  · change (rspTagEdgeOrder r e).val % 4 + 1 = e.2.val + 1
    rw [ordinal_mod]
  · change (rspTagEdgeOrder r e).val % 4 + 5 = (4 + e.2.val) + 1
    rw [ordinal_mod]
    omega


private theorem attemptField_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (j : ℕ) (ids : List ℕ) (h : j < ids.length),
      f (tup [unary j, tup (ids.map unary)]) = unary (ids[j]'h) := by
  obtain ⟨index, hIndex, hi⟩ := tupField_polytime (n := 2) 0
  obtain ⟨fields, hFields, hf⟩ := tupField_polytime (n := 2) 1
  obtain ⟨read, hRead, hs⟩ := TranscriptFieldSelector.extractFieldWithIndex_polytime
  let close := affineField 1 0
  let input := fun w => close (index w) ++ fields w
  have hInput : PolyTimeComputable input := ((affineField_polytime _ _).comp hIndex).append hFields
  refine ⟨read ∘ input, hRead.comp hInput, fun j ids hj => ?_⟩
  let values := ids.map unary
  let w := tup [unary j, tup values]
  let rows : Fin 2 → Str := ![unary j, tup values]
  have hw : w = tup (List.ofFn rows) := rfl
  have hArgs : input w = encNat j ++ tup values := by
    change close (index w) ++ fields w = _
    rw [hw, hi, hf]
    change close (unary j) ++ tup values = _
    rw [show close (unary j) = encNat j from by simp [close, affineField_spec]]
  change read (input w) = _
  rw [hArgs]
  have hp : j < values.length := by simpa [values] using hj
  have hl : (values.take j).length = j := by simp [Nat.min_eq_left hp.le]
  have hs' : values = values.take j ++ values[j] :: values.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hFrame : tup values = tup (values.take j) ++ selfDelim values[j] ++ tup (values.drop (j + 1)) := by
    calc
      _ = tup (values.take j ++ values[j] :: values.drop (j + 1)) := congrArg tup hs'
      _ = _ := by simp only [tup, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have he := hs (values.take j) values[j] (tup (values.drop (j + 1)))
  rw [hl] at he
  rw [hFrame, he]
  simp only [values, List.getElem_map]

/-- Emit one physical wire index from the runtime retained-attempt tuple.
The public stride is the allocated working width per attempt, and the
base is the first reference-coordinate offset in each attempt. -/
theorem tagAddressRow_polytime (side : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (a : Fin 2 → ℕ) (stride base : ℕ) (ids : List ℕ)
      (h : tagPortRow a (if side then 1 else 0) < ids.length),
      f (tup [input a, unary stride, unary base, tup (ids.map unary)]) =
        unary (stride * ids[tagPortRow a (if side then 1 else 0)]'h + base + tagPortRow a (if side then 3 else 2)) := by
  let vertex : Fin 4 := if side then 1 else 0
  let port : Fin 4 := if side then 3 else 2
  obtain ⟨getV, hGetV, hv⟩ := tagPortRow_component_polytime vertex
  obtain ⟨getP, hGetP, hp⟩ := tagPortRow_component_polytime port
  obtain ⟨getAttempt, hGetAttempt, ha⟩ := attemptField_polytime
  choose field hField hF using (fun i : Fin 4 => tupField_polytime i)
  let localVertex := getV ∘ field 0
  let localPort := getP ∘ field 0
  let attempt := getAttempt ∘ (fun w => tup [localVertex w, field 3 w])
  let wire (a : Fin 4 → ℕ) := a 0 * a 1 + a 2 + a 3
  obtain ⟨emit, hEmit, he⟩ : HasProgram wire :=
    add (add (mul (argument 0) (argument 1)) (argument 2)) (argument 3)
  have hAttempt : PolyTimeComputable attempt := hGetAttempt.comp ((hGetV.comp (hField 0)).tup2 (hField 3))
  let params := fun w => tup [field 1 w, attempt w, field 2 w, localPort w]
  have hParams : PolyTimeComputable params := by
    apply tuple_polytime [field 1, attempt, field 2, localPort]
    intro g hg
    simp at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 1
    · exact hAttempt
    · exact hField 2
    · exact hGetP.comp (hField 0)
  refine ⟨emit ∘ params, hEmit.comp hParams, fun a stride base ids h => ?_⟩
  let request : Fin 4 → Str := ![input a, unary stride, unary base, tup (ids.map unary)]
  let w := tup [input a, unary stride, unary base, tup (ids.map unary)]
  have hw : w = tup (List.ofFn request) := rfl
  have hPair : tup [localVertex w, field 3 w] = tup [unary (tagPortRow a vertex), tup (ids.map unary)] := by
    simp only [localVertex, Function.comp_apply, hw, hF]
    change tup [getV (input a), tup (ids.map unary)] = _
    rw [hv]
  have hA : attempt w = unary (ids[tagPortRow a vertex]'h) := by
    change getAttempt (tup [localVertex w, field 3 w]) = _
    rw [hPair, ha]
  have hPort : localPort w = unary (tagPortRow a port) := by
    simp only [localPort, Function.comp_apply, hw, hF]
    exact hp a
  have hParam : params w = input (![stride, ids[tagPortRow a vertex]'h, base, tagPortRow a port] : Fin 4 → ℕ) := by
    have hStride : field 1 w = unary stride := (congrArg (field 1) hw).trans (hF 1 request)
    have hBase : field 2 w = unary base := (congrArg (field 2) hw).trans (hF 2 request)
    unfold params
    rw [hStride, hBase, hA, hPort]
    rfl
  change emit (params w) = _
  rw [hParam, he]
  rfl

end QSampVerif.HNTest.NativeMeasurement
