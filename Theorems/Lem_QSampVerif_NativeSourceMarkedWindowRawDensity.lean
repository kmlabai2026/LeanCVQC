import Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity
import Theorems.Lem_QSampVerif_NativeSourceTapeOriginalSchedule
import Theorems.Lem_QSampVerif_NativeSourceGrowingWindowOrder
import Theorems.Lem_QSampVerif_NativeSourceRawDensityChronology

set_option autoImplicit false
set_option maxRecDepth 10300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

private theorem linearSlot_transport {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    {k a b : ℕ} (h : a = b) (L : V k →ₗ[ℝ] V a) (x : V k) :
    (⟨b,(cast (congrArg (fun j => V k →ₗ[ℝ] V j) h) L) x⟩ : Sigma V) = ⟨a,L x⟩ := by
  subst b
  rfl

private theorem windowDensity_cast {V : ℕ → Type*} {a b : ℕ} (e : a = b) {x : V a} {y : V b}
    (h : (⟨b,y⟩ : Sigma V) = ⟨a,x⟩) : y = cast (congrArg V e) x := by
  subst b
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem windowDensity_cast_index {V : ℕ → Type*} {a b : ℕ} (e : a = b) (x : V a) :
    (⟨b,cast (congrArg V e) x⟩ : Sigma V) = ⟨a,x⟩ := by
  subst b
  rfl

/-- The fixed native window channel at a literal clock slot, placed on
the input and output chart appropriate to that slot's actual keep flag. -/
noncomputable def nativeSourceWindowSlotLinearOn {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (windows : RSPKeepWindows) (rank : ℕ → ℕ)
    (grow : ∀ i : Fin windows.tagged.length, rank (i.val+1) = rank i.val + (windows.tagged.get i).2.toNat)
    (U : ∀ k, ℕ → V k →ₗ[ℝ] V k) (R : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (i : Fin windows.tagged.length) : V (rank i.val) →ₗ[ℝ] V (rank (i.val+1)) :=
  let k := rank i.val
  let tag := windows.tagged.get i
  if h : tag.2 = true then
    let e : k+1 = rank (i.val+1) := by
      rw [grow i,show (windows.tagged.get i).2 = true from h]
      rfl
    cast (congrArg (fun j => V k →ₗ[ℝ] V j) e) (R k tag.1)
  else
    let e : k = rank (i.val+1) := by
      rw [grow i,show (windows.tagged.get i).2 = false from Bool.eq_false_of_not_eq_true h]
      simp only [Bool.toNat_false,Nat.add_zero]
      rfl
    cast (congrArg (fun j => V k →ₗ[ℝ] V j) e) (U k tag.1)

theorem nativeSourceWindowSlotLinearOn_eq_tagged {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (windows : RSPKeepWindows) (rank : ℕ → ℕ)
    (grow : ∀ i : Fin windows.tagged.length, rank (i.val+1) = rank i.val + (windows.tagged.get i).2.toNat)
    (U : ∀ k, ℕ → V k →ₗ[ℝ] V k) (R : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (i : Fin windows.tagged.length) (x : V (rank i.val)) :
    let k := rank i.val
    let record := windows.tagged.get i
    (⟨rank (i.val+1),nativeSourceWindowSlotLinearOn windows rank grow U R i x⟩ : Sigma V) =
      (if record.2 then ⟨k+1,R k record.1 x⟩ else ⟨k,U k record.1 x⟩) := by
  intro k record
  unfold nativeSourceWindowSlotLinearOn
  by_cases h : record.2 = true
  · have hg : (windows.tagged.get i).2 = true := h
    simp only [dif_pos hg,if_pos h]
    have hr : k+1 = rank (i.val+1) := by
      rw [grow i,hg]
      rfl
    exact linearSlot_transport hr (R k record.1) x
  · have hg : ¬(windows.tagged.get i).2 = true := h
    simp only [dif_neg hg,if_neg h]
    have hr : k = rank (i.val+1) := by
      rw [grow i,Bool.eq_false_of_not_eq_true hg]
      simp only [Bool.toNat_false,Nat.add_zero]
      rfl
    exact linearSlot_transport hr (U k record.1) x

noncomputable abbrev nativeSourceWindowSlotLinear {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (windows : RSPKeepWindows) :=
  nativeSourceWindowSlotLinearOn (V := V) windows (nativeSourceAttemptRank windows) (nativeSourceAttemptRank_succ windows)

theorem nativeSourceWindowSlotLinear_eq_tagged {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (windows : RSPKeepWindows) (U : ∀ k, ℕ → V k →ₗ[ℝ] V k) (R : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (i : Fin windows.tagged.length) (x : V (nativeSourceAttemptRank windows i.val)) :
    let k := nativeSourceAttemptRank windows i.val
    let record := windows.tagged.get i
    (⟨nativeSourceAttemptRank windows (i.val+1),nativeSourceWindowSlotLinear windows U R i x⟩ : Sigma V) =
      (if record.2 then ⟨k+1,R k record.1 x⟩ else ⟨k,U k record.1 x⟩) :=
  nativeSourceWindowSlotLinearOn_eq_tagged windows _ _ U R i x

/-- An unretained slot uses the original fixed channel on its current
chart, with only a proof retyping of the output rank. -/
theorem nativeSourceWindowSlotLinearOn_stationary {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (windows : RSPKeepWindows) (rank : ℕ → ℕ)
    (grow : ∀ i : Fin windows.tagged.length, rank (i.val+1) = rank i.val + (windows.tagged.get i).2.toNat)
    (U : ∀ k, ℕ → V k →ₗ[ℝ] V k) (R : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = false)
    (e : rank i.val = rank (i.val+1)) (x : V (rank i.val)) :
    nativeSourceWindowSlotLinearOn windows rank grow U R i x = cast (congrArg V e) (U (rank i.val) (windows.tagged.get i).1 x) := by
  have hSum := nativeSourceWindowSlotLinearOn_eq_tagged windows rank grow U R i x
  change (⟨rank (i.val+1),nativeSourceWindowSlotLinearOn windows rank grow U R i x⟩ : Sigma V) =
    (if (windows.tagged.get i).2 then ⟨rank i.val+1,R (rank i.val) (windows.tagged.get i).1 x⟩ else
      ⟨rank i.val,U (rank i.val) (windows.tagged.get i).1 x⟩) at hSum
  simp only [h,Bool.false_eq_true,if_false] at hSum
  exact windowDensity_cast e hSum

/-- A retained slot applies the native retained channel before the
corresponding proof retyping of its grown chart. -/
theorem nativeSourceWindowSlotLinearOn_growing {V : ℕ → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (windows : RSPKeepWindows) (rank : ℕ → ℕ)
    (grow : ∀ i : Fin windows.tagged.length, rank (i.val+1) = rank i.val + (windows.tagged.get i).2.toNat)
    (U : ∀ k, ℕ → V k →ₗ[ℝ] V k) (R : ∀ k, ℕ → V k →ₗ[ℝ] V (k+1))
    (i : Fin windows.tagged.length) (h : (windows.tagged.get i).2 = true)
    (e : rank i.val+1 = rank (i.val+1)) (x : V (rank i.val)) :
    nativeSourceWindowSlotLinearOn windows rank grow U R i x = cast (congrArg V e) (R (rank i.val) (windows.tagged.get i).1 x) := by
  have hSum := nativeSourceWindowSlotLinearOn_eq_tagged windows rank grow U R i x
  change (⟨rank (i.val+1),nativeSourceWindowSlotLinearOn windows rank grow U R i x⟩ : Sigma V) =
    (if (windows.tagged.get i).2 then ⟨rank i.val+1,R (rank i.val) (windows.tagged.get i).1 x⟩ else
      ⟨rank i.val,U (rank i.val) (windows.tagged.get i).1 x⟩) at hSum
  simp only [h,if_true] at hSum
  exact windowDensity_cast e hSum

/-- Compose original native windows on a chart with the same per-slot
growth. Every local raw sum retains its exact public records. -/
theorem nativeSourceWindowDensity_onRank_of_raw {P : Prover} {Raw : ℕ → Type} [∀ j, Fintype (Raw j)]
    (windows : RSPKeepWindows) (rank : ℕ → ℕ) (initialRank : rank 0 = 0)
    (finalRank : rank windows.tagged.length = windows.before.length)
    (grow : ∀ i : Fin windows.tagged.length, rank (i.val+1) = rank i.val + (windows.tagged.get i).2.toNat)
    (init : QState (nativeSourceWidth P.n (rank 0)))
    (U : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n k)
    (R : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1))
    (append : ∀ j, List NativeSourcePublicRecord → Raw j → List NativeSourcePublicRecord) (weight : ∀ j, Raw j → ℝ)
    (next : ∀ j, Raw j → QState (nativeSourceWidth P.n (rank j)) → QState (nativeSourceWidth P.n (rank (j+1)))) :
    let K := windows.before.length
    let N := windows.tagged.length
    let seed : NativeSourcePublicState P.n (rank 0) := Finsupp.single [] (Matrix.vecMulVec init (star init))
    let initial : NativeSourcePublicState P.n 0 := cast (congrArg (NativeSourcePublicState P.n) initialRank) seed
    let result := nativeAttemptWindow (U K) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n) initial K
        (fun i => (R i.val (windows.before.get i).2).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)))
    (∀ i : Fin N, ∀ history (ψ : QState (nativeSourceWidth P.n (rank i.val))),
      nativeSourceWindowSlotLinearOn windows rank grow U R i (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
        ∑ r : Raw i.val, weight i.val r • Finsupp.single (append i.val history r)
          (Matrix.vecMulVec (next i.val r ψ) (star (next i.val r ψ)))) →
    result = cast (congrArg (NativeSourcePublicState P.n) finalRank)
      (∑ p : NativeArenaHistory Raw N, nativeRawHistoryWeight weight N p •
        Finsupp.single (nativeRawHistoryLog append [] N p)
          (Matrix.vecMulVec (nativeArenaHistoryKet next init N p) (star (nativeArenaHistoryKet next init N p)))) := by
  intro K N seed initial result hRaw
  let V := NativeSourcePublicState P.n
  let D (j : ℕ) : V (rank j) →ₗ[ℝ] V (rank (j+1)) :=
    if hj : j < N then nativeSourceWindowSlotLinearOn windows rank grow U R ⟨j,hj⟩ else 0
  let emit (s : Sigma V) (tag : ℕ × Bool) : Sigma V :=
    if tag.2 then ⟨s.1+1,R s.1 tag.1 s.2⟩ else ⟨s.1,U s.1 tag.1 s.2⟩
  have hWindow : (⟨K,result⟩ : Sigma V) = windows.tagged.foldl emit ⟨0,initial⟩ :=
    nativeSourceGrowingWindowOrder windows initial U R
  let whole := dependentChronologicalApply (fun j => V (rank j)) seed N (fun j => D j.val)
  have hClock : (⟨rank N,whole⟩ : Sigma V) = windows.tagged.foldl emit ⟨0,initial⟩ := by
    rw [show (⟨0,initial⟩ : Sigma V) = ⟨rank 0,seed⟩ from windowDensity_cast_index initialRank seed]
    apply dependentChronologicalApply_tagged windows.tagged rank seed (fun i => D i.val) emit
    intro i x
    have h := nativeSourceWindowSlotLinearOn_eq_tagged windows rank grow U R i x
    have hi : i.val < N := i.isLt
    simp only [D,dif_pos hi]
    exact h.symm
  have hD (j : ℕ) (hj : j < N) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth P.n (rank j))) :
      D j (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
        ∑ r : Raw j, weight j r • Finsupp.single (append j history r)
          (Matrix.vecMulVec (next j r ψ) (star (next j r ψ))) := by
    simp only [D,dif_pos hj]
    exact hRaw ⟨j,hj⟩ history ψ
  have hChron := nativeSourceRawDensityChronology ([] : List NativeSourcePublicRecord) init append weight next D N hD
  change whole = _ at hChron
  have hCast : result = cast (congrArg V finalRank) whole := windowDensity_cast finalRank (hWindow.trans hClock.symm)
  rw [hCast,hChron]

/-- Compose the original native windows as channels over the literal
attempt clock once every one-slot transfer is identified on its pure
raw branches. -/
theorem nativeSourceWindowDensity_of_raw {P : Prover} {Raw : ℕ → Type} [∀ j, Fintype (Raw j)]
    (windows : RSPKeepWindows) (init : QState P.n)
    (U : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n k)
    (R : ∀ k, ℕ → NativeSourcePublicState P.n k →ₗ[ℝ] NativeSourcePublicState P.n (k+1))
    (append : ∀ j, List NativeSourcePublicRecord → Raw j → List NativeSourcePublicRecord) (weight : ∀ j, Raw j → ℝ)
    (next : ∀ j, Raw j → QState (nativeSourceWidth P.n (nativeSourceAttemptRank windows j)) →
      QState (nativeSourceWidth P.n (nativeSourceAttemptRank windows (j+1)))) :
    let K := windows.before.length
    let N := windows.tagged.length
    let rank := nativeSourceAttemptRank windows
    let initial : NativeSourcePublicState P.n 0 := Finsupp.single [] (Matrix.vecMulVec init (star init))
    let result := nativeAttemptWindow (U K) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n) initial K
        (fun i => (R i.val (windows.before.get i).2).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)))
    (∀ i : Fin N, ∀ history (ψ : QState (nativeSourceWidth P.n (rank i.val))),
      nativeSourceWindowSlotLinear windows U R i (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
        ∑ r : Raw i.val, weight i.val r • Finsupp.single (append i.val history r)
          (Matrix.vecMulVec (next i.val r ψ) (star (next i.val r ψ)))) →
    result = cast (congrArg (NativeSourcePublicState P.n) (nativeSourceAttemptRank_final windows))
      (∑ p : NativeArenaHistory Raw N, nativeRawHistoryWeight weight N p •
        Finsupp.single (nativeRawHistoryLog append [] N p)
          (Matrix.vecMulVec (nativeArenaHistoryKet next init N p) (star (nativeArenaHistoryKet next init N p)))) :=
  nativeSourceWindowDensity_onRank_of_raw (P := P) windows (nativeSourceAttemptRank windows) rfl
    (nativeSourceAttemptRank_final windows) (nativeSourceAttemptRank_succ windows) init U R append weight next

end QSampVerif.HNTest.NativeLabel
