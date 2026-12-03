import Theorems.Lem_QSampVerif_MBQCCopyReplay

set_option autoImplicit false

namespace QSampVerif.MBQCCopyReplay

/-- The state of a copy partway across a column keeps the already updated
successors for earlier rows, and the post-vertical keys for unmeasured rows. -/
def liveColumnKey (B : MBQCCopyReplay) (column nextRow row : ℕ) : MBQCPadWord.Key :=
  if row < nextRow then B.enteringKey row (column+1) else B.horizontalKey row column

private theorem horizontalKey_congr_entering (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (column : ℕ)
    (hEnter : ∀ r, B.enteringKey r column = C.enteringKey r column) (r : ℕ) :
    B.horizontalKey r column = C.horizontalKey r column := by
  unfold horizontalKey
  rw [hRows]
  split <;> simp only [hEnter]

/-- Starting a new column with the same live keys identifies every
subsequent key update, command, and per-edge check. Earlier initial pads
and earlier raw outcomes can vary between the replays. -/
theorem futureColumns_congr (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (column : ℕ)
    (hEnter : ∀ r, B.enteringKey r column = C.enteringKey r column)
    (hInitial : ∀ r c, column < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, column ≤ c → B.mask r c = C.mask r c)
    (hReport : ∀ r c, column ≤ c → B.report r c = C.report r c) :
    ∀ c ≥ column, ∀ r,
      B.enteringKey r c = C.enteringKey r c ∧
      B.horizontalKey r c = C.horizontalKey r c ∧
      B.horizontalMessage r c = C.horizontalMessage r c ∧
      mbqcHorizontalResult (B.choice.mode r c) (B.horizontalKey r c) (B.initial r (c+1))
        (B.mask r c) (B.report r c) =
      mbqcHorizontalResult (C.choice.mode r c) (C.horizontalKey r c) (C.initial r (c+1))
        (C.mask r c) (C.report r c) := by
  have hEnterAll (j : ℕ) : ∀ r, B.enteringKey r (column+j) = C.enteringKey r (column+j) := by
    induction j with
    | zero => simpa using hEnter
    | succ j ih =>
      intro r
      change B.enteringKey r (column+j+1) = C.enteringKey r (column+j+1)
      rw [B.enteringKey_horizontal,C.enteringKey_horizontal,horizontalKey_congr_entering B C hRows _ ih,
        hMode,hInitial r _ (by omega),hMask r _ (by omega),hReport r _ (by omega)]
  intro c hc r
  have hE (i : ℕ) : B.enteringKey i c = C.enteringKey i c := by
    simpa only [Nat.add_sub_of_le hc] using hEnterAll (c-column) i
  have hK := horizontalKey_congr_entering B C hRows c hE r
  refine ⟨hE r,hK,?_,?_⟩
  · unfold horizontalMessage
    rw [hK,hMode,hInitial r _ (by omega),hMask r _ hc]
  · rw [hK,hMode,hInitial r _ (by omega),hMask r _ hc,hReport r _ hc]

/-- The future replay depends only on the live state at the row cut,
the unread source keys, and the future mask and raw reply records. This
also identifies the actual terminal key used for pad downgrade. -/
theorem liveColumn_future_congr (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (column nextRow : ℕ)
    (hLive : ∀ r, B.liveColumnKey column nextRow r = C.liveColumnKey column nextRow r)
    (hInitial : ∀ r c, column < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.mask r c = C.mask r c)
    (hReport : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.report r c = C.report r c) :
    (∀ r ≥ nextRow,
      B.horizontalMessage r column = C.horizontalMessage r column ∧
      mbqcHorizontalResult (B.choice.mode r column) (B.horizontalKey r column) (B.initial r (column+1))
        (B.mask r column) (B.report r column) =
      mbqcHorizontalResult (C.choice.mode r column) (C.horizontalKey r column) (C.initial r (column+1))
        (C.mask r column) (C.report r column)) ∧
    (∀ c > column, ∀ r, B.horizontalMessage r c = C.horizontalMessage r c ∧
      mbqcHorizontalResult (B.choice.mode r c) (B.horizontalKey r c) (B.initial r (c+1))
        (B.mask r c) (B.report r c) =
      mbqcHorizontalResult (C.choice.mode r c) (C.horizontalKey r c) (C.initial r (c+1))
        (C.mask r c) (C.report r c)) ∧
    (∀ columns, column < columns-1 → ∀ r, B.outputKey columns r = C.outputKey columns r) := by
  have hCurrent (r : ℕ) (hr : nextRow ≤ r) :
      B.horizontalMessage r column = C.horizontalMessage r column ∧
      mbqcHorizontalResult (B.choice.mode r column) (B.horizontalKey r column) (B.initial r (column+1))
        (B.mask r column) (B.report r column) =
      mbqcHorizontalResult (C.choice.mode r column) (C.horizontalKey r column) (C.initial r (column+1))
        (C.mask r column) (C.report r column) := by
    have hK : B.horizontalKey r column = C.horizontalKey r column := by
      simpa only [liveColumnKey,if_neg (Nat.not_lt.mpr hr)] using hLive r
    have hM := hMask r column (Or.inr ⟨rfl,hr⟩)
    have hR := hReport r column (Or.inr ⟨rfl,hr⟩)
    constructor
    · unfold horizontalMessage
      rw [hK,hMode,hInitial r _ (by omega),hM]
    · rw [hK,hMode,hInitial r _ (by omega),hM,hR]
  have hNext (r : ℕ) : B.enteringKey r (column+1) = C.enteringKey r (column+1) := by
    by_cases hr : r < nextRow
    · simpa only [liveColumnKey,if_pos hr] using hLive r
    · rw [B.enteringKey_horizontal,C.enteringKey_horizontal,(hCurrent r (Nat.le_of_not_gt hr)).2]
  have hFuture := futureColumns_congr B C hRows hMode (column+1) hNext
    (fun r c h => hInitial r c (by omega)) (fun r c h => hMask r c (Or.inl (by omega)))
    (fun r c h => hReport r c (Or.inl (by omega)))
  refine ⟨hCurrent,?_,?_⟩
  · intro c hc r
    exact (hFuture c (by omega) r).2.2
  · intro columns hc r
    exact (hFuture (columns-1) (by omega) r).2.1

/-- Reading the next horizontal result overwrites exactly its live row
key, while the other live rows retain their previous ciphertext keys. -/
theorem liveColumnKey_succ (B : MBQCCopyReplay) (column row : ℕ) :
    B.liveColumnKey column (row+1) =
      Function.update (B.liveColumnKey column row) row
        (mbqcHorizontalResult (B.choice.mode row column) (B.horizontalKey row column) (B.initial row (column+1))
          (B.mask row column) (B.report row column)).1 := by
  funext r
  by_cases h : r = row
  · subst r
    rw [Function.update_self,liveColumnKey,if_pos (Nat.lt_succ_self row),B.enteringKey_horizontal]
  · have hr : r < row+1 ↔ r < row := by omega
    rw [Function.update_of_ne h]
    simp only [liveColumnKey,hr]

private def priorSite (column nextRow : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.2 < column ∨ (p.2 = column ∧ p.1 < nextRow))

private def checkedHorizontalSites (rows columns : ℕ) : List (ℕ × ℕ) :=
  (List.range (columns-1)).flatMap fun c => (List.range rows).map fun r => (r,c)

private def horizontalPass (B : MBQCCopyReplay) (p : ℕ × ℕ) : Bool :=
  (mbqcHorizontalResult (B.choice.mode p.1 p.2) (B.horizontalKey p.1 p.2)
    (B.initial p.1 (p.2+1)) (B.mask p.1 p.2) (B.report p.1 p.2)).2

/-- The prefix's complete trap decision is stored in a single Boolean
alongside the live keys. Future key transport never reads retired pads. -/
def liveColumnAccept (B : MBQCCopyReplay) (columns column nextRow : ℕ) : Bool :=
  ((checkedHorizontalSites B.rows columns).filter (priorSite column nextRow)).all B.horizontalPass

private theorem all_filter_partition {A : Type*} (xs : List A) (p f : A → Bool) :
    xs.all f = ((xs.filter p).all f && (xs.filter fun x => !p x).all f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp [List.all_cons,h,ih,Bool.and_assoc,Bool.and_left_comm]

/-- The verifier's total copy check is unchanged when the live state and
prefix check agree and both runs use the same future keys and replies. -/
theorem liveColumn_accepts_congr (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (columns column nextRow : ℕ)
    (hLive : ∀ r, B.liveColumnKey column nextRow r = C.liveColumnKey column nextRow r)
    (hPrior : B.liveColumnAccept columns column nextRow = C.liveColumnAccept columns column nextRow)
    (hInitial : ∀ r c, column < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.mask r c = C.mask r c)
    (hReport : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.report r c = C.report r c) :
    B.accepts columns = C.accepts columns := by
  let sites := checkedHorizontalSites B.rows columns
  let past := priorSite column nextRow
  have hB : B.accepts columns = (B.liveColumnAccept columns column nextRow &&
      (sites.filter (fun p => !past p)).all B.horizontalPass) :=
    all_filter_partition sites past B.horizontalPass
  have hC : C.accepts columns = (C.liveColumnAccept columns column nextRow &&
      (sites.filter (fun p => !past p)).all C.horizontalPass) := by
    dsimp only [sites]
    rw [hRows]
    exact all_filter_partition _ past C.horizontalPass
  rw [hB,hC,hPrior]
  congr 1
  have hFuture := liveColumn_future_congr B C hRows hMode column nextRow hLive hInitial hMask hReport
  have he (p : ℕ × ℕ) (hp : p ∈ sites.filter (fun p => !past p)) : B.horizontalPass p = C.horizontalPass p := by
    have hAfter : ¬ (p.2 < column ∨ (p.2 = column ∧ p.1 < nextRow)) := by
      intro hThen
      have hpast : past p = true := decide_eq_true hThen
      have h := (List.mem_filter.mp hp).2
      simp [hpast] at h
    rcases lt_trichotomy column p.2 with h | h | h
    · exact congrArg Prod.snd (hFuture.2.1 p.2 h p.1).2
    · subst h
      exact congrArg Prod.snd (hFuture.1 p.1 (by omega)).2
    · exact False.elim (hAfter (Or.inl h))
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h p hp
  · rw [← he p hp]
    exact h p hp
  · rw [he p hp]
    exact h p hp

end QSampVerif.MBQCCopyReplay
