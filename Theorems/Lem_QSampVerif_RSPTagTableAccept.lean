import Theorems.Lem_QSampVerif_RSPTagTablePredicate
import Theorems.Lem_QSampVerif_RSPCounterRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic NativeMeasurement

private def edgeBad {r : ℕ} [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool)
    (raw : Str) (e : RSPTagEdge r) : Bool :=
  let j := rspTagEdgeReportIndex r e
  !rspTagEdgeAccepted (label (rspTagPort r (e,false))) (label (rspTagPort r (e,true)))
    (raw.getD j false) (raw.getD (j+1) false)

theorem rspTagReplyAccepted_eq_tableDecision (r : ℕ) [NeZero r] (log : RSPAttemptLog) (raw : Str) :
    rspTagReplyAccepted r log raw =
      (decide (8*r^2 ≤ raw.length) && decide (∀ e, edgeBad (rspTagPrivateLabel r log) raw e = false)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rspTagReplyAccepted, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h e
    let x : Fin r := ⟨e.1.1.val, ZMod.val_lt e.1.1⟩
    let y : Fin r := ⟨e.1.2.val, ZMod.val_lt e.1.2⟩
    have hx : (x.val : ZMod r) = e.1.1 := ZMod.natCast_zmod_val _
    have hy : (y.val : ZMod r) = e.1.2 := ZMod.natCast_zmod_val _
    have h0 := h x y e.2
    rw [hx, hy] at h0
    unfold edgeBad
    have hE : ((e.1.1,e.1.2),e.2) = e := Prod.eta _
    rw [hE] at h0
    dsimp only
    rw [h0]
    rfl
  · intro h x y i
    have he := h ((x.val,y.val),i)
    unfold edgeBad at he
    simpa only [Bool.not_not, Bool.not_false] using congrArg Bool.not he

private theorem tableGuard_program : HasProgram (fun a : Fin 3 → ℕ =>
    if a 1 < 8 * (a 0)^2 then 0 else if a 2 = 0 then 1 else 0) := by
  have hRange : HasProgram (fun a : Fin 3 → ℕ => 8 * (a 0)^2) := by
    simpa only [pow_two] using mul (constant 8) (mul (argument (0 : Fin 3)) (argument 0))
  convert ifLt (argument 1) hRange (constant 0)
    (ifLt (argument 2) (constant 1) (constant 1) (constant 0)) using 1
  funext a
  simp only [Nat.lt_one_iff]

/-- Check every original edge, preserving the separate short-report
rejection. The edge iterator is the unary row order of the same graph. -/
theorem rspTagPrivateTableAccept_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (r : ℕ) [NeZero r] (label : RSPTagVertex r × Fin 8 → Axis × Bool) (raw : Str),
      f (tup [unary r, rspTagPrivateTable r label, raw]) =
        unary (decide (8*r^2 ≤ raw.length) && decide (∀ e, edgeBad label raw e = false)).toNat := by
  obtain ⟨edge, hEdge, he⟩ := rspTagTableEdge_polytime
  let flipBit := StringTransducers.rewriteBits [] [] (fun b => [!b])
  have hFlip : PolyTimeComputable flipBit := StringTransducers.rewriteBits_polytime ..
  obtain ⟨count, hCount, hc⟩ := countIndexedBits_polytime (hFlip.comp hEdge)
  obtain ⟨guard, hGuard, hg⟩ := tableGuard_program
  obtain ⟨side, hSide, hS⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨reply, hReply, hR⟩ := tupField_polytime (2 : Fin 3)
  have hEdges : HasProgram (fun a : Fin 1 → ℕ => a 0 * a 0 * 4) :=
    mul (mul (argument 0) (argument 0)) (constant 4)
  obtain ⟨total, hTotal, ht⟩ := hEdges
  let frame := selfDelim ∘ side
  have hFrame : PolyTimeComputable frame := StringTransducers.selfDelim_polytime.comp hSide
  have hId : PolyTimeComputable (id : Str → Str) := by
    have heq : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← heq]
    exact StringTransducers.rewriteBits_polytime ..
  let bad := count ∘ (fun w => tup [w, total (frame w)])
  have hBad : PolyTimeComputable bad := hCount.comp (hId.tup2 (hTotal.comp hFrame))
  let size := (fun s : Str => unary s.length) ∘ reply
  let ready (w : Str) := tup [side w, size w, bad w]
  have hReady : PolyTimeComputable ready := by
    apply tuple_polytime [side, size, bad]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hSide
    · exact unaryLength_polytime.comp hReply
    · exact hBad
  refine ⟨guard ∘ ready, hGuard.comp hReady, ?_⟩
  intro r hz label raw
  let table := rspTagPrivateTable r label
  let w := tup [unary r, table, raw]
  let m := r*r*4
  let p (i : ℕ) : Bool := if h : i < m then edgeBad label raw ((rspTagEdgeOrder r).symm ⟨i,h⟩) else false
  let errors := ((List.range m).filter p).length
  have hSideEq : side w = unary r := hS ![unary r, table, raw]
  have hReplyEq : reply w = raw := hR ![unary r, table, raw]
  have hTotalEq : total (frame w) = unary m := by
    change total (selfDelim (side w)) = _
    rw [hSideEq]
    simpa [input, List.ofFn_succ, tup, m] using ht ![r]
  have hBadEq : bad w = unary errors := by
    change count (tup [w, total (frame w)]) = _
    rw [hTotalEq]
    apply hc w m p
    intro i hi
    let e := (rspTagEdgeOrder r).symm ⟨i,hi⟩
    have heIdx : (rspTagEdgeOrder r e).val = i := by simp [e]
    have hEdgeEq := he r label raw e
    dsimp only at hEdgeEq
    rw [heIdx] at hEdgeEq
    change flipBit (edge (tup [w, unary i])) = _
    rw [hEdgeEq]
    simp only [p, dif_pos hi]
    rfl
  have hZero : errors = 0 ↔ ∀ e, edgeBad label raw e = false := by
    constructor
    · intro h e
      let k := rspTagEdgeOrder r e
      have hn : ((List.range m).filter p) = [] := List.length_eq_zero_iff.mp h
      have hNo : p k.val ≠ true := by
        intro hp
        have hm : k.val ∈ (List.range m).filter p := List.mem_filter.mpr ⟨List.mem_range.mpr k.isLt, hp⟩
        rw [hn] at hm
        exact List.not_mem_nil hm
      have he : p k.val = edgeBad label raw e := by simp [p,k,m]
      exact Bool.eq_false_iff.mpr (he ▸ hNo)
    · intro h
      change ((List.range m).filter p).length = 0
      apply List.length_eq_zero_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨hk, htrue⟩ := List.mem_filter.mp hk
      have hk' : k < m := List.mem_range.mp hk
      rw [show p k = false by simp only [p, dif_pos hk', h]] at htrue
      exact Bool.noConfusion htrue
  change guard (ready w) = _
  simp only [ready, size, Function.comp_apply, hSideEq, hReplyEq, hBadEq]
  rw [show guard (tup [unary r, unary raw.length, unary errors]) = _ from hg ![r,raw.length,errors]]
  apply congrArg unary
  change (if raw.length < 8*r^2 then 0 else if errors = 0 then 1 else 0) = _
  by_cases hShort : raw.length < 8*r^2
  · simp only [if_pos hShort, decide_eq_false (Nat.not_le_of_gt hShort), Bool.false_and, Bool.toNat_false]
  · by_cases hAll : ∀ e, edgeBad label raw e = false
    · simp only [if_neg hShort, decide_eq_true (Nat.le_of_not_gt hShort), decide_eq_true hAll,
        Bool.true_and, Bool.toNat_true, if_pos (hZero.mpr hAll)]
    · have hBadZero : errors ≠ 0 := fun he => hAll (hZero.mp he)
      simp only [if_neg hShort, decide_eq_true (Nat.le_of_not_gt hShort), decide_eq_false hAll,
        Bool.true_and, Bool.toNat_false, if_neg hBadZero]

end QSampVerif.HNTest
