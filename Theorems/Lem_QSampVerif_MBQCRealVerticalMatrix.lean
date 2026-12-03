import Theorems.Lem_QSampVerif_MBQCRealColumn
import Theorems.Lem_QSampVerif_RealCopyBrickworkRun

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open TrapCopy MBQCCopyReplay
open scoped Matrix Kronecker Classical

noncomputable section

namespace MBQCRealColumn

private def sign (a b : Bool) : ℂ := if a && b then -1 else 1

private theorem vertical_product {rows cols : ℕ} (column : Fin cols) (u : QState rows) (x : Qubits rows)
    (ps : List (VerticalSweep.Pair rows column.val)) :
    ps.foldl (verticalRow column) u x =
      (ps.map (fun p => sign (x (VerticalSweep.upper p)) (x (VerticalSweep.lower p)))).prod * u x := by
  induction ps generalizing u with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.prod_cons, verticalRow, mbqcVerticalRound_run, sign]
    split <;> ring

private theorem cz_entry (x y : Bool × Bool) :
    controlled pauliZ x y = if x = y then sign x.1 x.2 else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [controlled, pauliZ, sign]

private theorem tensor_cz_entry {m : ℕ} (x y : Fin m → Bool × Bool) :
    rowTensor (fun _ : Fin m => controlled pauliZ) x y =
      if x = y then ∏ i, sign (x i).1 (x i).2 else 0 := by
  simp only [rowTensor, Matrix.of_apply, cz_entry]
  by_cases he : x = y
  · simp [he]
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem leading_le {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) : shifted.toNat ≤ rows := by
  cases shifted
  · exact Nat.zero_le rows
  · exact (by decide : 1 ≤ 2).trans hr

private theorem matchingWidth {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) :
    shifted.toNat + (brickworkPairs rows shifted.toNat * 2 + brickworkTrailing rows shifted.toNat) = rows :=
  brickworkRowLayout_width rows shifted.toNat (leading_le hr shifted)

def matchingRow {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (i : Fin (brickworkPairs rows shifted.toNat))
    (side : Bool) : Fin rows :=
  Fin.cast (matchingWidth hr shifted)
    (brickworkRowAddresses shifted.toNat (brickworkPairs rows shifted.toNat) (brickworkTrailing rows shifted.toNat)
      (.inl (i,side)))

theorem matchingRow_val {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (i : Fin (brickworkPairs rows shifted.toNat))
    (side : Bool) : (matchingRow hr shifted i side).val = shifted.toNat + 2*i.val + side.toNat :=
  brickworkRowAddresses_pair _ _ _ i side

private theorem vertical_matrix_apply {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (u : QState rows) (x : Qubits rows) :
    (realCopyVerticalOn hr shifted *ᵥ u) x =
      (∏ i, sign (x (matchingRow hr shifted i false)) (x (matchingRow hr shifted i true))) * u x := by
  let leading := shifted.toNat
  let pairs := brickworkPairs rows leading
  let trailing := brickworkTrailing rows leading
  let R := (Fin leading ⊕ Fin trailing) → Bool
  let e := (Equiv.arrowCongr (finCongr (matchingWidth hr shifted).symm) (Equiv.refl Bool)).trans
    (brickworkRowGrouping leading pairs trailing)
  have hPoint (y : Qubits rows) : realCopyVerticalOn hr shifted x y =
      if x = y then ∏ i, sign (x (matchingRow hr shifted i false)) (x (matchingRow hr shifted i true)) else 0 := by
    change ((rowTensor (fun _ : Fin pairs => controlled pauliZ) ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e) x y = _
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensor_cz_entry, Matrix.one_apply]
    by_cases he : x = y
    · subst y
      simp only [if_true, mul_one]
      apply Finset.prod_congr rfl
      intro i _
      rfl
    · rw [if_neg he]
      by_cases h1 : (e x).1 = (e y).1
      · have h2 : (e x).2 ≠ (e y).2 := fun h => he (e.injective (Prod.ext h1 h))
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  simp only [Matrix.mulVec,dotProduct,hPoint,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private def actualPair {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (i : Fin (brickworkPairs rows shifted.toNat)) : VerticalSweep.Pair rows column.val :=
  ⟨(matchingRow hr shifted i false).val,by
    have hLower := (matchingRow hr shifted i true).isLt
    rw [matchingRow_val] at hLower ⊢
    refine ⟨by simp at *; omega,?_⟩
    rw [hColumn]
    cases shifted <;> simp⟩

private theorem actualPair_upper {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (i : Fin (brickworkPairs rows shifted.toNat)) :
    VerticalSweep.upper (actualPair hr shifted column hColumn i) = matchingRow hr shifted i false := rfl

private theorem actualPair_lower {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (i : Fin (brickworkPairs rows shifted.toNat)) :
    VerticalSweep.lower (actualPair hr shifted column hColumn i) = matchingRow hr shifted i true := by
  apply Fin.ext
  change (matchingRow hr shifted i false).val+1 = (matchingRow hr shifted i true).val
  rw [matchingRow_val,matchingRow_val]
  rfl

/-- The native column's vertical schedule equals the abstract strip
matching in the original row order, also on entangled inputs. -/
theorem vertical_eq_matching {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat)) (u : QState rows) :
    vertical column u = realCopyVerticalOn hr shifted *ᵥ u := by
  let e : Fin (brickworkPairs rows shifted.toNat) ↪ VerticalSweep.Pair rows column.val :=
    ⟨actualPair hr shifted column hColumn,fun i j he => by
      have h := congrArg (fun p => p.val) he
      change (matchingRow hr shifted i false).val = (matchingRow hr shifted j false).val at h
      rw [matchingRow_val,matchingRow_val] at h
      exact Fin.ext (by omega)⟩
  have hPairs : (Finset.univ.map e) = (Column.pairs rows column.val).toFinset := by
    ext p
    simp only [Finset.mem_map, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro _
      exact Column.pairs_mem column.val p
    · intro _
      have hParity := p.property.2
      rw [hColumn, decide_eq_true_eq] at hParity
      obtain ⟨i,hi⟩ := brickworkRowLayout_find_pair rows p.val shifted.toNat p.property.1 (by cases shifted <;> decide) hParity
      refine ⟨i,Subtype.ext ?_⟩
      change (matchingRow hr shifted i false).val = p.val
      rw [matchingRow_val,hi]
      rfl
  funext x
  rw [vertical, vertical_product, vertical_matrix_apply]
  congr 1
  let f (p : VerticalSweep.Pair rows column.val) := sign (x (VerticalSweep.upper p)) (x (VerticalSweep.lower p))
  rw [← List.prod_toFinset f (Column.pairs_nodup rows column.val), ← hPairs, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg₂ (fun a b => sign (x a) (x b)) (actualPair_upper hr shifted column hColumn i)
    (actualPair_lower hr shifted column hColumn i)

/-- A column with no scheduled vertical CZ has the identity live-row map. -/
theorem vertical_eq_identity {rows cols : ℕ} (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = false) (u : QState rows) :
    vertical column u = u := by
  have hNil : Column.pairs rows column.val = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p _
    have h := p.property.2
    rw [hColumn] at h
    contradiction
  simp [vertical,hNil]

private def matchingAddress {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool) :
    ((Fin (brickworkPairs rows shifted.toNat) × Bool) ⊕ (Fin shifted.toNat ⊕
      Fin (brickworkTrailing rows shifted.toNat))) ≃ Fin rows :=
  (brickworkRowAddresses shifted.toNat (brickworkPairs rows shifted.toNat) (brickworkTrailing rows shifted.toNat)).trans
    (finCongr (matchingWidth hr shifted))

private theorem verticalKey_pointwise {rows : ℕ} (hr : 2 ≤ rows) (shifted : Bool)
    (key : Fin rows → RealCopyWireKey) (r : Fin rows) :
    let a := matchingAddress hr shifted
    realCopyVerticalOnKey hr shifted key r =
      match a.symm r with
      | .inl (i,b) =>
        let k := mbqcCZKeys (key (a (.inl (i,false)))) (key (a (.inl (i,true))))
        if b then k.2 else k.1
      | .inr _ => key r := by
  let w := matchingWidth hr shifted
  let original := brickworkRowAddresses shifted.toNat (brickworkPairs rows shifted.toNat)
    (brickworkTrailing rows shifted.toNat)
  have hAddress (i : _) : matchingAddress hr shifted i = Fin.cast w (original i) := by
    simp only [matchingAddress, Equiv.trans_apply, finCongr_apply, original]
  have hSymm : (matchingAddress hr shifted).symm r = original.symm (Fin.cast w.symm r) := by
    apply (matchingAddress hr shifted).injective
    rw [Equiv.apply_symm_apply, hAddress, Equiv.apply_symm_apply, Fin.cast_cast]
    rfl
  dsimp only
  rw [hSymm]
  split
  · rename_i i b he
    have h := realCopyVerticalOnKey_apply hr shifted key r
    dsimp only at h
    rw [he] at h
    simpa only [hAddress, mbqcCZKeys] using h
  · rename_i i he
    have h := realCopyVerticalOnKey_apply hr shifted key r
    dsimp only at h
    change original.symm (Fin.cast w.symm r) = .inr i at he
    rw [he] at h
    exact h

/-- The abstract strip transports exactly the verifier's simultaneous
vertical-mate keys, including the unmatched leading and trailing rows. -/
theorem verticalMatchingKeys_eq_replay {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) :
    realCopyVerticalOnKey hr shifted (fun r => B.enteringKey r.val column.val) =
      fun r => B.horizontalKey r.val column.val := by
  let a := matchingAddress hr shifted
  funext r
  have hKey := verticalKey_pointwise hr shifted (fun r => B.enteringKey r.val column.val) r
  change _ = (match a.symm r with
    | .inl (i,b) => if b then (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).2
        else (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).1
    | .inr _ => B.enteringKey r.val column.val) at hKey
  rw [hKey]
  cases he : a.symm r with
  | inl endpoint =>
    obtain ⟨i,b⟩ := endpoint
    have hrEq : r = matchingRow hr shifted i b := (a.apply_symm_apply r).symm.trans (congrArg a he)
    let p := actualPair hr shifted column hColumn i
    have hU : VerticalSweep.upper p = a (.inl (i,false)) := actualPair_upper hr shifted column hColumn i
    have hL : VerticalSweep.lower p = a (.inl (i,true)) := actualPair_lower hr shifted column hColumn i
    have hEq := B.horizontalKey_pair (hRows ▸ p.property.1) p.property.2
    have hEq' : (B.horizontalKey (VerticalSweep.upper p).val column.val,
          B.horizontalKey (VerticalSweep.lower p).val column.val) =
        mbqcCZKeys (B.enteringKey (VerticalSweep.upper p).val column.val)
          (B.enteringKey (VerticalSweep.lower p).val column.val) := hEq
    cases b
    · change (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).1 = _
      rw [hrEq, ← hU, ← hL]
      exact (congrArg Prod.fst hEq').symm
    · change (mbqcCZKeys (B.enteringKey (a (.inl (i,false))).val column.val)
          (B.enteringKey (a (.inl (i,true))).val column.val)).2 = _
      rw [hrEq, ← hU, ← hL]
      rw [← actualPair_lower hr shifted column hColumn i]
      exact (congrArg Prod.snd hEq').symm
  | inr endpoint =>
    have hUnmatched (p : VerticalSweep.Pair rows column.val) (_ : p ∈ Column.pairs rows column.val) :
        r ≠ VerticalSweep.upper p ∧ r ≠ VerticalSweep.lower p := by
      have hPar := p.property.2
      rw [hColumn, decide_eq_true_eq] at hPar
      obtain ⟨i,hI⟩ := brickworkRowLayout_find_pair rows p.val shifted.toNat p.property.1
        (by cases shifted <;> decide) hPar
      have hRows (b : Bool) : ∀ q : Fin rows, q.val = p.val+b.toNat → q = a (.inl (i,b)) := by
        intro q hq
        apply Fin.ext
        change q.val = (matchingRow hr shifted i b).val
        rw [hq,hI,matchingRow_val]
      have hNe (b : Bool) : r ≠ a (.inl (i,b)) := by
        intro h
        rw [h,Equiv.symm_apply_apply] at he
        contradiction
      exact ⟨fun h => hNe false (h.trans (hRows false _ (by simp [VerticalSweep.upper]))),
        fun h => hNe true (h.trans (hRows true _ (by simp [VerticalSweep.lower])))⟩
    rw [MBQCCopyReplay.horizontalKey, Column.unmatched_none B hRows column r hUnmatched]

/-- The literal matching transports the encrypted live register to
the verifier's exact post-vertical pad. -/
theorem vertical_transport {rows cols : ℕ} (hr : 2 ≤ rows) (shifted : Bool) (column : Fin cols)
    (hColumn : ∀ row, brickworkVertical row column.val = decide (row % 2 = shifted.toNat))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (u : QState rows) :
    let input (r : Fin rows) := B.enteringKey r.val column.val
    let output (r : Fin rows) := B.horizontalKey r.val column.val
    ∃ z : ℂ, ‖z‖ = 1 ∧ vertical column (realCopyRowPad input *ᵥ u) =
      z • ((realCopyRowPad output * realCopyVerticalOn hr shifted) *ᵥ u) := by
  let input (r : Fin rows) := B.enteringKey r.val column.val
  obtain ⟨z,hz,hTransport⟩ := (RealCopyBrickworkStep.vertical shifted).transport hr input
  refine ⟨z,?_,?_⟩
  · have hz' : ‖z‖ ^ 2 = 1 := by simpa only [RealCopyBrickworkStep.numMeasuredColumns, pow_zero] using hz
    rcases sq_eq_one_iff.mp hz' with h | h
    · exact h
    · have := norm_nonneg z
      linarith
  · simp only [RealCopyBrickworkStep.physical, RealCopyBrickworkStep.stepKey, RealCopyBrickworkStep.action,
      RealCopyBrickworkAction.logical] at hTransport
    rw [vertical_eq_matching hr shifted column hColumn, Matrix.mulVec_mulVec, hTransport, Matrix.smul_mulVec,
      verticalMatchingKeys_eq_replay hr shifted column hColumn B hRows]

end MBQCRealColumn

end

end QSampVerif
