import Theorems.Lem_QSampVerif_MBQCTrapHorizontalSweep
import Theorems.Lem_QSampVerif_MBQCTrapVerticalSweep

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCCopyReplay
open scoped Classical

noncomputable section

namespace Column

variable {rows cols n : ℕ}

def pairs (rows column : ℕ) : List (VerticalSweep.Pair rows column) :=
  let as := (List.range (rows-1)).filter (fun row => brickworkVertical row column)
  as.attach.map fun row =>
    ⟨row.val, by
      obtain ⟨hs,hv⟩ := List.mem_filter.mp row.property
      have hz := List.mem_range.mp hs
      exact ⟨by omega,hv⟩⟩

theorem pairs_mem (column : ℕ) (p : VerticalSweep.Pair rows column) : p ∈ pairs rows column := by
  let as := (List.range (rows-1)).filter (fun row => brickworkVertical row column)
  have h : p.val ∈ as := List.mem_filter.mpr ⟨List.mem_range.mpr (by have := p.property.1; omega),p.property.2⟩
  exact List.mem_map.mpr ⟨⟨p.val,h⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem pairs_values (rows column : ℕ) :
    (pairs rows column).map (fun p => p.val) = (List.range (rows-1)).filter (fun row => brickworkVertical row column) := by
  unfold pairs
  dsimp only
  rw [List.map_map]
  simpa only [Function.comp_def, id_eq, List.map_id] using
    (List.attach_map_val (f := id) (l := (List.range (rows-1)).filter (fun row => brickworkVertical row column)))

theorem pairs_nodup (rows column : ℕ) : (pairs rows column).Nodup := by
  apply List.Nodup.of_map (fun p => p.val)
  rw [pairs_values]
  exact (List.nodup_range).filter _

private theorem unmatched_none (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (column : Fin cols) (j : Fin rows)
    (h : ∀ p ∈ pairs rows column.val, j ≠ VerticalSweep.upper p ∧ j ≠ VerticalSweep.lower p) :
    verticalMate B.rows j.val column.val = none := by
  rw [hRows]
  unfold verticalMate
  split
  · rename_i hu
    obtain ⟨hj,hv⟩ := Bool.and_eq_true_iff.mp hu
    let p : VerticalSweep.Pair rows column.val := ⟨j.val,of_decide_eq_true hj,hv⟩
    exact False.elim ((h p (pairs_mem column.val p)).1 (Fin.ext rfl))
  · split
    · rename_i hl
      obtain ⟨hj,hv⟩ := Bool.and_eq_true_iff.mp hl
      have hPositive : 0 < j.val := of_decide_eq_true hj
      let p : VerticalSweep.Pair rows column.val := ⟨j.val-1,by have := j.isLt; omega,hv⟩
      exact False.elim ((h p (pairs_mem column.val p)).2 (Fin.ext (by change j.val = j.val-1+1; omega)))
    · rfl

def verticalKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  (pairs rows column.val).foldl (VerticalSweep.nextKets L B color column) ket

def verticalState (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (ψ : QState n) : QState n :=
  (pairs rows column.val).foldl (VerticalSweep.response L column) ψ

/-- Fold the native vertical matching in the literal public row order.
Every wire in the input column has the verifier's post-matching key. -/
theorem vertical_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (column : Fin cols) (ket : Fin n → Bool → ℂ)
    (hLive : ∀ row, ket (L.data (row,column)) = VerticalSweep.liveKet B color column row) :
    let k := verticalKets L B color column ket
    ∃ c : ℂ, ‖c‖ = 1 ∧ verticalState L column (wireProduct ket) = c • wireProduct k ∧
      (∀ row, k (L.data (row,column)) = VerticalSweep.matchedKet B color column row) ∧
      ∀ q : Fin n, (∀ row, q ≠ L.data (row,column)) → k q = ket q := by
  obtain ⟨c,hC,hState,hPair,hOutside⟩ := VerticalSweep.run_product L B hRows color column
    (pairs rows column.val) (pairs_nodup rows column.val) ket (fun p _ => ⟨hLive _,hLive _⟩)
  refine ⟨c,hC,hState,?_,fun q hq => hOutside q (fun p _ => ⟨hq _,hq _⟩)⟩
  intro row
  by_cases hMatched : ∃ p ∈ pairs rows column.val, row = VerticalSweep.upper p ∨ row = VerticalSweep.lower p
  · obtain ⟨p,hp,rfl | rfl⟩ := hMatched
    · exact (hPair p hp).1
    · exact (hPair p hp).2
  · have hUnmatched (p : VerticalSweep.Pair rows column.val) (hp : p ∈ pairs rows column.val) :
        row ≠ VerticalSweep.upper p ∧ row ≠ VerticalSweep.lower p :=
      ⟨fun h => hMatched ⟨p,hp,Or.inl h⟩,fun h => hMatched ⟨p,hp,Or.inr h⟩⟩
    have hSame : B.horizontalKey row.val column.val = B.enteringKey row.val column.val := by
      simp only [MBQCCopyReplay.horizontalKey, unmatched_none B hRows column row hUnmatched]
    have hUnchanged := hOutside (L.data (row,column)) (fun p hp =>
      ⟨fun h => (hUnmatched p hp).1 (congrArg Prod.fst (L.data.injective h)),
        fun h => (hUnmatched p hp).2 (congrArg Prod.fst (L.data.injective h))⟩)
    exact hUnchanged.trans ((hLive row).trans (by rw [VerticalSweep.liveKet, VerticalSweep.matchedKet, hSame]))

def initialKet (B : MBQCCopyReplay) (color : Bool) (row : Fin rows) (column : Fin cols) : Bool → ℂ :=
  encryptedVertex (B.initial row.val column.val) (checkedVertex color (row,column))

/-- Besides the current live column, all future data vertices and the
current and future workspaces still carry their initial amplitudes. -/
def Ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) : Prop :=
  (∀ row, ket (L.data (row,column)) = VerticalSweep.liveKet B color column row) ∧
    (∀ (row : Fin rows) (c : Fin cols), column < c → ket (L.data (row,c)) = initialKet B color row c) ∧
    ∀ (row : Fin rows) c (j : Fin 7), column ≤ c → ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ)

def nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  let k := verticalKets L B color column ket
  if h : column.val+1 < cols then
    (List.finRange rows).foldl (HorizontalSweep.nextKets L B color column h) k
  else k

def response (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (ψ : QState n) : QState n :=
  let φ := verticalState L column ψ
  if h : column.val+1 < cols then (List.finRange rows).foldl (HorizontalSweep.response L B column h) φ else φ

private theorem horizontal_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (hNext : column.val+1 < cols) (rs : List (Fin rows)) (a : ℂ) (φ : QState n) :
    rs.foldl (HorizontalSweep.response L B column hNext) (a • φ) =
      a • rs.foldl (HorizontalSweep.response L B column hNext) φ := by
  induction rs generalizing φ with
  | nil => rfl
  | cons j rs ih => simp only [List.foldl_cons, HorizontalSweep.response_smul, ih]

theorem response_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (a : ℂ) (φ : QState n) : response L B column (a • φ) = a • response L B column φ := by
  have hV (ps : List (VerticalSweep.Pair rows column.val)) (φ : QState n) :
      ps.foldl (VerticalSweep.response L column) (a • φ) = a • ps.foldl (VerticalSweep.response L column) φ := by
    induction ps generalizing φ with
    | nil => rfl
    | cons p ps ih =>
      have h : VerticalSweep.response L column (a • φ) p = a • VerticalSweep.response L column φ p := by
        simp only [VerticalSweep.response, ← nativeCircuitLinear_apply, map_smul]
      simp only [List.foldl_cons, h, ih]
  simp only [response, verticalState, hV]
  split
  · exact horizontal_smul L B column _ _ _ _
  · rfl

/-- A literal trap column transports the whole product branch to the
next live column and kills the branch if any of its checks reject. -/
theorem run_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (column : Fin cols) (ket : Fin n → Bool → ℂ)
    (hReady : Ready L B color column ket) :
    let next := nextKets L B color column ket
    ∃ c : ℂ, response L B column (wireProduct ket) = c • wireProduct next ∧
      (∀ (_ : column.val+1 < cols) (row : Fin rows), HorizontalSweep.accepted B column row = false → c = 0) ∧
      (∀ h : column.val+1 < cols, Ready L B color (HorizontalSweep.successor column h) next) ∧
      (¬ column.val+1 < cols → ∀ row, next (L.data (row,column)) = VerticalSweep.matchedKet B color column row) := by
  obtain ⟨hLive,hFuture,hWork⟩ := hReady
  let k := verticalKets L B color column ket
  obtain ⟨a,hA,hV,hCurrent,hOutside⟩ := vertical_product L B hRows color column ket hLive
  by_cases hNext : column.val+1 < cols
  · let nextCol := HorizontalSweep.successor column hNext
    have hLt : column < nextCol := by change column.val < column.val+1; omega
    have hReady₁ (row : Fin rows) : HorizontalSweep.ready L B color column hNext k row := by
      exact ⟨hCurrent row,
        (hOutside _ (fun j e => (ne_of_gt hLt) (congrArg Prod.snd (L.data.injective e)))).trans
          (hFuture row nextCol hLt),
        fun j => (hOutside _ (fun _ => (L.separate _ _).symm)).trans (hWork row column j le_rfl)⟩
    obtain ⟨b,hB,hHorizontal,hOutputs,hKeep⟩ := HorizontalSweep.run_product L B color hChoice column hNext
      (List.finRange rows) (List.nodup_finRange _) k (fun row _ => hReady₁ row)
    refine ⟨a*b,?_,fun _ row h => by rw [hB row (by simp) h,mul_zero],?_,fun hf => False.elim (hf hNext)⟩
    · simp only [response, nextKets, dif_pos hNext, hV, horizontal_smul]
      change a • (List.finRange rows).foldl (HorizontalSweep.response L B column hNext) (wireProduct k) = _
      rw [hHorizontal, smul_smul]
    · intro h
      simp only [nextKets, dif_pos hNext]
      refine ⟨fun row => hOutputs row (by simp),?_,?_⟩
      · intro row col hc
        have hc' : column < col := hLt.trans hc
        have hKeepData := hKeep (L.data (row,col)) (fun j _ => by
          refine ⟨?_,?_,?_⟩
          · intro he
            exact (ne_of_gt hc') (congrArg Prod.snd (L.data.injective he))
          · intro he
            exact (ne_of_gt hc) (congrArg Prod.snd (L.data.injective he))
          · change L.data (row,col) ∉ List.ofFn _
            rw [List.mem_ofFn]
            rintro ⟨l,he⟩
            exact L.separate _ _ he.symm)
        exact hKeepData.trans ((hOutside _ (fun j he => (ne_of_gt hc') (congrArg Prod.snd (L.data.injective he)))).trans
          (hFuture row col hc'))
      · intro row col j hc
        have hc' : column < col := hLt.trans_le hc
        have hKeepWork := hKeep (L.work ((row,col),j)) (fun u _ => by
          refine ⟨(L.separate _ _).symm,(L.separate _ _).symm,?_⟩
          change L.work ((row,col),j) ∉ List.ofFn _
          rw [List.mem_ofFn]
          rintro ⟨l,he⟩
          exact (ne_of_lt hc') (congrArg (fun p => p.1.2) (L.work.injective he)))
        exact hKeepWork.trans ((hOutside _ (fun _ => (L.separate _ _).symm)).trans
          (hWork row col j hc'.le))
  · refine ⟨a,?_,fun h => False.elim (hNext h),fun h => False.elim (hNext h),fun _ => ?_⟩
    · simpa only [response, nextKets, dif_neg hNext] using hV
    · simpa only [nextKets, dif_neg hNext] using hCurrent

end Column

end

end QSampVerif.TrapCopy
