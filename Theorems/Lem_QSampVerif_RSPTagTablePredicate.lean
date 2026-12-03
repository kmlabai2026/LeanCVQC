import Theorems.Lem_QSampVerif_RSPTagEdgeRuntime
import Theorems.Lem_QSampVerif_RSPTagPortCompiler
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic NativeMeasurement

private def tagBasisRow (r : ℕ) (label : RSPTagVertex r × Fin 8 → Axis × Bool) (v : RSPTagVertex r) : List Str :=
  [] :: List.ofFn fun j => rspTagLabelCode (label (v,j))

/-- Private chronological table with one field for each actual tag port. -/
def rspTagPrivateTable (r : ℕ) [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool) : Str :=
  tup (List.ofFn fun i => tup (tagBasisRow r label ((rspTagVertexOrder r).symm i)))

/-- Check a single edge of the private table using the original modular
port schedule and the two literal report offsets. -/
theorem rspTagTableEdge_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool) (b : Str) (e : RSPTagEdge r),
      let j := rspTagEdgeReportIndex r e
      f (tup [tup [unary r, rspTagPrivateTable r label, b], unary (rspTagEdgeOrder r e).val]) =
        [rspTagEdgeAccepted (label (rspTagPort r (e,false))) (label (rspTagPort r (e,true)))
          (b.getD j false) (b.getD (j+1) false)] := by
  obtain ⟨lookup, hLookup, hl⟩ := unaryTupleLookup_polytime
  obtain ⟨read, hRead, hr⟩ := RSPTapeField.read_polytime
  obtain ⟨vote, hVote, hv⟩ := rspTagEdgeAccepted_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose inside hInside hI using (fun j : Fin 3 => tupField_polytime j)
  choose atPort hAtPort hPort using tagPortRow_component_polytime
  let header := outer 0
  let index := outer 1
  let field (j : Fin 3) := inside j ∘ header
  have hField (j : Fin 3) : PolyTimeComputable (field j) := (hInside j).comp (hOuter 0)
  let coordinates (w : Str) := tup [field 0 w, index w]
  have hCoordinates : PolyTimeComputable coordinates := (hField 0).tup2 (hOuter 1)
  let address (j : Fin 4) := atPort j ∘ coordinates
  have hAddr (j : Fin 4) : PolyTimeComputable (address j) := (hAtPort j).comp hCoordinates
  let bank (b : Bool) (w : Str) := lookup (tup [address (if b then 1 else 0) w, field 1 w])
  let entry (b : Bool) (w : Str) := lookup (tup [address (if b then 3 else 2) w, bank b w])
  have hBank (b : Bool) : PolyTimeComputable (bank b) := hLookup.comp ((hAddr _).tup2 (hField 1))
  have hEntry (b : Bool) : PolyTimeComputable (entry b) := hLookup.comp ((hAddr _).tup2 (hBank b))
  let offset := TicketWordAssembly.affineField 2 0
  let wrap := StringTransducers.rewriteBits (encNat 2) [] (fun b => [b])
  have hWrap : PolyTimeComputable wrap := StringTransducers.rewriteBits_polytime ..
  let report (w : Str) := read (offset (index w) ++ wrap (field 2 w))
  have hReport : PolyTimeComputable report := hRead.comp
    (((TicketWordAssembly.affineField_polytime _ _).comp (hOuter 1)).append (hWrap.comp (hField 2)))
  let args (w : Str) := tup [entry false w, tup [entry true w, report w]]
  refine ⟨vote ∘ args, hVote.comp ((hEntry false).tup2 ((hEntry true).tup2 hReport)), ?_⟩
  intro r hz label raw e j
  let k := (rspTagEdgeOrder r e).val
  let table := List.ofFn fun i => tup (tagBasisRow r label ((rspTagVertexOrder r).symm i))
  let h := tup [unary r, tup table, raw]
  let w := tup [h, unary k]
  have hIndex : index w = unary k := hO 1 ![h,unary k]
  have hHeader : header w = h := hO 0 ![h,unary k]
  have hFieldSpec (i : Fin 3) : field i w = (![unary r,tup table,raw] : Fin 3 → Str) i := by
    dsimp only [field, Function.comp_apply]
    rw [hHeader]
    exact hI i ![unary r,tup table,raw]
  have hAddress (i : Fin 4) : address i w = unary (tagPortRow ![r,k] i) := by
    dsimp only [address, Function.comp_apply, coordinates]
    rw [hFieldSpec, hIndex]
    exact hPort i ![r,k]
  have hEntrySpec (b : Bool) : entry b w = rspTagLabelCode (label (rspTagPort r (e,b))) := by
    let p := rspTagPort r (e,b)
    let v := rspTagVertexOrder r p.1
    have hVertexEq : address (if b then 1 else 0) w = unary v.val := by
      rw [hAddress, tagPortRow_exact r e]
      cases b <;> rfl
    have hOffsetEq : address (if b then 3 else 2) w = unary p.2.succ.val := by
      rw [hAddress, tagPortRow_exact r e]
      cases b <;> rfl
    have hV : v.val < table.length := by rw [List.length_ofFn]; exact v.isLt
    have hBankValue : bank b w = tup (tagBasisRow r label p.1) := by
      dsimp only [bank]
      rw [hVertexEq, hFieldSpec]
      change lookup (tup [unary v.val,tup table]) = _
      rw [hl table v.val hV]
      change (List.ofFn (fun i => tup (tagBasisRow r label ((rspTagVertexOrder r).symm i))))[v.val] = _
      rw [List.getElem_ofFn]
      simp [v]
    have hQ : p.2.succ.val < (tagBasisRow r label p.1).length := by
      rw [tagBasisRow, List.length_cons, List.length_ofFn]
      exact p.2.succ.isLt
    dsimp only [entry]
    rw [hOffsetEq, hBankValue, hl _ _ hQ]
    simp only [tagBasisRow, Fin.val_succ, List.getElem_cons_succ, List.getElem_ofFn]
    rfl
  have hStart : 2*k = j := by
    have h := rspTagReportOrder_index r e false
    change 0 + 2*k = j+0 at h
    simpa only [zero_add, add_zero] using h
  have hReportEq : report w = [raw.getD j false, raw.getD (j+1) false] := by
    dsimp only [report, offset]
    rw [hIndex, hFieldSpec, TicketWordAssembly.affineField_spec, Nat.add_zero, hStart]
    have hWrapped : wrap raw = encNat 2 ++ raw := by simp [wrap, StringTransducers.rewriteBits]
    change read (encNat j ++ wrap raw) = _
    rw [hWrapped, hr]
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  change vote (args w) = _
  rw [show args w = tup [rspTagLabelCode (label (rspTagPort r (e,false))),
      tup [rspTagLabelCode (label (rspTagPort r (e,true))), [raw.getD j false,raw.getD (j+1) false]]] by
    simp only [args, hEntrySpec, hReportEq]]
  exact hv _ _ _ _

end QSampVerif.HNTest
