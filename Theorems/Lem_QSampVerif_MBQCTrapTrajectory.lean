import Theorems.Lem_QSampVerif_MBQCTrapColumn

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCCopyReplay MBQCPadWord
open scoped Classical

noncomputable section

variable {rows cols n : ℕ}

/-- The actual edge response at the report specified by the verifier's
replay. A vertical round has no classical input or output. -/
def edgeResponse (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ψ : QState n)
    (edge : BrickworkEdge) : QState n :=
  if h : edge.inGrid rows cols then
    let s := L.edgeStep edge h
    match edge with
    | .vertical .. => runLayered s.circ ψ
    | .horizontal row col =>
      let δ := B.horizontalMessage row col
      project s.outW (fun _ => B.report row col)
        (runLayered s.circ (loadX s.inW (padEnc (List.ofFn (phaseBits δ))) ψ))
  else ψ

theorem edgeResponse_vertical (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (c : Fin cols) (p : VerticalSweep.Pair rows c.val) (ψ : QState n) :
    edgeResponse L B ψ (.vertical p.val c.val) = VerticalSweep.response L c ψ p := by
  have hp : (BrickworkEdge.vertical p.val c.val).inGrid rows cols :=
    ⟨Nat.lt_of_succ_lt p.property.1,c.isLt,p.property.1,c.isLt⟩
  simp only [edgeResponse, dif_pos hp, VerticalSweep.response, VerticalSweep.round]

theorem edgeResponse_horizontal (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (c : Fin cols) (h : c.val+1 < cols) (r : Fin rows) (ψ : QState n) :
    edgeResponse L B ψ (.horizontal r.val c.val) = HorizontalSweep.response L B c h ψ r := by
  have hf : (BrickworkEdge.horizontal r.val c.val).inGrid rows cols := ⟨r.isLt,c.isLt,r.isLt,h⟩
  rw [edgeResponse,dif_pos hf]
  rfl

private theorem map_finRange_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The product calculation visits precisely the literal public edge
sequence for a column, including the empty horizontal terminal sequence. -/
theorem column_response_eq (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (c : Fin cols) (ψ : QState n) :
    (brickworkColumnEdges rows cols c.val).foldl (edgeResponse L B) ψ = Column.response L B c ψ := by
  unfold brickworkColumnEdges Column.response
  have hV : (((List.range (rows-1)).filter fun row => brickworkVertical row c.val).map
      fun row => BrickworkEdge.vertical row c.val).foldl (edgeResponse L B) ψ = Column.verticalState L c ψ := by
    rw [← Column.pairs_values rows c.val, List.map_map, List.foldl_map]
    unfold Column.verticalState
    congr 1
    funext φ p
    exact edgeResponse_vertical L B c p φ
  rw [List.foldl_append, hV]
  by_cases h : c.val+1 < cols
  · rw [if_pos h, dif_pos h, ← map_finRange_val rows, List.map_map, List.foldl_map]
    congr 1
    funext φ row
    exact edgeResponse_horizontal L B c h row φ
  · simp only [if_neg h, dif_neg h, List.foldl_nil]

/-- The native chronological brickwork path is exactly the column-fold
physical calculation, with every message and branch label from replay. -/
theorem brickwork_response_eq (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ψ : QState n) :
    (brickworkEdges rows cols).foldl (edgeResponse L B) ψ =
      (List.finRange cols).foldl (fun φ c => Column.response L B c φ) ψ := by
  rw [brickworkEdges, ← map_finRange_val cols, List.foldl_flatMap, List.foldl_map]
  congr 1
  funext φ c
  exact column_response_eq L B c φ

private theorem prefix_take_succ (k : ℕ) (hk : k < cols) :
    (List.finRange cols).take (k+1) = (List.finRange cols).take k ++ [⟨k,hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_finRange]
  rfl

private theorem prefix_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (ket : Fin n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ))
    (k : ℕ) (hk : k ≤ cols) :
    let visited := (List.finRange cols).take k
    let out := visited.foldl (fun state col => Column.nextKets L B color col state) ket
    ∃ a : ℂ, visited.foldl (fun φ c => Column.response L B c φ) (wireProduct ket) = a • wireProduct out ∧
      (∀ (c : Fin cols), c.val = k → Column.Ready L B color c out) ∧
      (∀ (c : Fin cols) (row : Fin rows), c.val < k → c.val+1 < cols →
        HorizontalSweep.accepted B c row = false → a = 0) ∧
      (∀ (c : Fin cols), c.val+1 = cols → k = cols →
        ∀ row, out (L.data (row,c)) = VerticalSweep.matchedKet B color c row) := by
  induction k with
  | zero =>
    refine ⟨1,by simp,?_,fun _ _ hc => False.elim (by omega),fun c hc h => False.elim (by have := c.isLt; omega)⟩
    intro c hc
    refine ⟨?_,fun row j _ => hInitial row j,fun row j i _ => hFresh row j i⟩
    intro row
    exact (hInitial row c).trans (by simp [Column.initialKet,VerticalSweep.liveKet,hc,MBQCCopyReplay.enteringKey])
  | succ i ih =>
    have hi : i < cols := by omega
    let c : Fin cols := ⟨i,hi⟩
    let before := (List.finRange cols).take i
    let pre := before.foldl (fun state col => Column.nextKets L B color col state) ket
    obtain ⟨a,hA,hPre,hBad,_⟩ := ih hi.le
    obtain ⟨b,hB,hThisBad,hReady,hTerminal⟩ := Column.run_product L B hRows color hChoice c pre (hPre c rfl)
    refine ⟨a*b,?_,?_,?_,?_⟩
    · rw [prefix_take_succ i hi, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, hA, Column.response_smul, hB, smul_smul]
    · intro j hj
      rw [prefix_take_succ i hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hNext : c.val+1 < cols := by change i+1 < cols; rw [← hj]; exact j.isLt
      have hEq : HorizontalSweep.successor c hNext = j := Fin.ext hj.symm
      exact hEq ▸ hReady hNext
    · intro j row hj hNext hReject
      by_cases hOld : j.val < i
      · rw [hBad j row hOld hNext hReject,zero_mul]
      · have hjEq : j = c := Fin.ext (by change j.val = i; omega)
        subst j
        rw [hThisBad hNext row hReject,mul_zero]
    · intro j hj hDone row
      rw [prefix_take_succ i hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hjEq : j = c := Fin.ext (by change j.val = i; omega)
      subst j
      exact hTerminal (by omega) row

/-- The complete honest trap copy retains the stated terminal encrypted
inputs. Any rejected raw trap check forces the entire native branch to
have zero amplitude. -/
theorem brickwork_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (ket : Fin n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ)) :
    let out := (List.finRange cols).foldl (fun state col => Column.nextKets L B color col state) ket
    ∃ a : ℂ, (B.accepts cols = false → a = 0) ∧
      (brickworkEdges rows cols).foldl (edgeResponse L B) (wireProduct ket) = a • wireProduct out ∧
      ∀ (c : Fin cols), c.val+1 = cols →
        ∀ row, out (L.data (row,c)) = encryptedVertex (B.outputKey cols row.val) (checkedVertex color (row,c)) := by
  obtain ⟨a,hA,_,hBad,hTerminal⟩ := prefix_product L B hRows color hChoice ket hInitial hFresh cols le_rfl
  have hTake : (List.finRange cols).take cols = List.finRange cols := List.take_of_length_le (by simp)
  rw [hTake] at hA hTerminal
  refine ⟨a,?_,(brickwork_response_eq L B _).trans hA,?_⟩
  · intro hReject
    by_contra hNonzero
    have hAccept : B.accepts cols = true := by
      unfold MBQCCopyReplay.accepts
      rw [List.all_eq_true]
      intro site hSite
      obtain ⟨column,hColumn,hHit⟩ := List.mem_flatMap.mp hSite
      obtain ⟨row,hRow,rfl⟩ := List.mem_map.mp hHit
      have hc : column < cols-1 := List.mem_range.mp hColumn
      have hr : row < rows := hRows ▸ List.mem_range.mp hRow
      let c : Fin cols := ⟨column,by omega⟩
      let r : Fin rows := ⟨row,hr⟩
      change HorizontalSweep.accepted B c r = true
      cases he : HorizontalSweep.accepted B c r with
      | true => rfl
      | false => exact False.elim (hNonzero (hBad c r c.isLt (by change column+1 < cols; omega) he))
    rw [hAccept] at hReject
    contradiction
  · intro c hc row
    have hIndex : c.val = cols-1 := by omega
    have h := hTerminal c hc rfl row
    simpa only [VerticalSweep.matchedKet, MBQCCopyReplay.outputKey, ← hIndex] using h

theorem brickwork_reject_zero (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (ket : Fin n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ)) (hReject : B.accepts cols = false) :
    (brickworkEdges rows cols).foldl (edgeResponse L B) (wireProduct ket) = 0 := by
  obtain ⟨a,hA,hState,_⟩ := brickwork_product L B hRows color hChoice ket hInitial hFresh
  rw [hState,hA hReject,zero_smul]

end

end QSampVerif.TrapCopy
