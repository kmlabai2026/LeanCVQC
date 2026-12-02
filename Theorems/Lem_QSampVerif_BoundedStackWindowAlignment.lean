import Theorems.Lem_QSampVerif_BoundedStackLocality

set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2

variable {K Λ σ : Type} {Γ : K → Type} {cap₁ cap₂ : ℕ}

/-- The correspondence preserves the boundaries that a finite stack operation can
observe, as well as each addressed cell's value. -/
def CellsAgree (A : Bank Γ cap₁) (B : Bank Γ cap₂) (i j : ℕ) : Prop :=
  (i < cap₁ ↔ j < cap₂) ∧ (i = 0 ↔ j = 0) ∧
    ∀ k, readCell (A k) i = readCell (B k) j

/-- Two positions have aligned prefix and surrounding window. Positions near
zero have the same index, and positions farther away can differ. -/
structure WindowsAgree (A : Bank Γ cap₁) (B : Bank Γ cap₂) (radius p q : ℕ) : Prop where
  centers : p = q ∨ (radius ≤ p ∧ radius ≤ q)
  prefixCells : ∀ i, i < radius → CellsAgree A B i i
  windowCells : ∀ i, i ≤ 2 * radius → CellsAgree A B (p - radius + i) (q - radius + i)

private theorem WindowsAgree.mono {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r R p q : ℕ}
    (h : WindowsAgree A B R p q) (hr : r ≤ R) : WindowsAgree A B r p q where
  centers := h.centers.imp_right fun hEq => ⟨hr.trans hEq.1, hr.trans hEq.2⟩
  prefixCells i hi := h.prefixCells i (hi.trans_le hr)
  windowCells i hi := by
    rcases h.centers with hNear | ⟨hp, hq⟩
    · subst q
      let k := p - r + i - (p - R)
      have hIndex : p - R + k = p - r + i := by dsimp [k]; omega
      have hk : k ≤ 2 * R := by dsimp [k]; omega
      simpa only [hIndex] using h.windowCells k hk
    · have hIndexP : p - R + (R - r + i) = p - r + i := by omega
      have hIndexQ : q - R + (R - r + i) = q - r + i := by omega
      simpa only [hIndexP, hIndexQ] using h.windowCells (R - r + i) (by omega)

private theorem WindowsAgree.before {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q i : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (hi : i ≤ 2 * r) :
    CellsAgree A B ((p - r + i) - 1) ((q - r + i) - 1) := by
  rcases h.centers with hNear | ⟨hp, hq⟩
  · subst q
    let k := (p - r + i) - 1 - (p - (r + 1))
    have hIndex : p - (r + 1) + k = (p - r + i) - 1 := by dsimp [k]; omega
    have hk : k ≤ 2 * (r + 1) := by dsimp [k]; omega
    simpa only [hIndex] using h.windowCells k hk
  · have hIndexP : p - (r + 1) + i = (p - r + i) - 1 := by omega
    have hIndexQ : q - (r + 1) + i = (q - r + i) - 1 := by omega
    simpa only [hIndexP, hIndexQ] using h.windowCells i (by omega)

private theorem WindowsAgree.after {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q i : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (hi : i ≤ 2 * r) :
    CellsAgree A B (p - r + i + 1) (q - r + i + 1) := by
  rcases h.centers with hNear | ⟨hp, hq⟩
  · subst q
    let k := p - r + i + 1 - (p - (r + 1))
    have hIndex : p - (r + 1) + k = p - r + i + 1 := by dsimp [k]; omega
    have hk : k ≤ 2 * (r + 1) := by dsimp [k]; omega
    simpa only [hIndex] using h.windowCells k hk
  · have hIndexP : p - (r + 1) + (i + 2) = p - r + i + 1 := by omega
    have hIndexQ : q - (r + 1) + (i + 2) = q - r + i + 1 := by omega
    simpa only [hIndexP, hIndexQ] using h.windowCells (i + 2) (by omega)

private theorem WindowsAgree.atCenter {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q : ℕ}
    (h : WindowsAgree A B r p q) : CellsAgree A B p q := by
  rcases h.centers with hNear | ⟨hp, hq⟩
  · subst q
    have hi : p - r + min p r = p := by omega
    simpa only [hi] using h.windowCells (min p r) (by omega)
  · have hi : p - r + r = p := Nat.sub_add_cancel hp
    have hj : q - r + r = q := Nat.sub_add_cancel hq
    simpa only [hi, hj] using h.windowCells r (by omega)

variable [DecidableEq K]

private theorem CellsAgree.push {A : Bank Γ cap₁} {B : Bank Γ cap₂} {i j : ℕ}
    (h : CellsAgree A B i j) (hPrev : CellsAgree A B (i - 1) (j - 1)) (k : K) (a : Γ k) :
    CellsAgree (Function.update A k (pushCell a (A k))) (Function.update B k (pushCell a (B k))) i j := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro l
  by_cases hl : l = k
  · subst l
    simp only [Function.update_self]
    by_cases hi : i < cap₁
    · have hj := h.1.mp hi
      rw [readCell, readCell, dif_pos hi, dif_pos hj]
      change (if i = 0 then some a else readCell (A k) (i - 1)) =
        (if j = 0 then some a else readCell (B k) (j - 1))
      by_cases h0 : i = 0
      · rw [if_pos h0, if_pos (h.2.1.mp h0)]
      · rw [if_neg h0, if_neg (fun hj0 => h0 (h.2.1.mpr hj0))]
        exact hPrev.2.2 k
    · have hj := fun hj => hi (h.1.mpr hj)
      simp only [readCell, dif_neg hi, dif_neg hj]
  · simpa only [Function.update_of_ne hl] using h.2.2 l

private theorem CellsAgree.pop {A : Bank Γ cap₁} {B : Bank Γ cap₂} {i j : ℕ}
    (h : CellsAgree A B i j) (hNext : CellsAgree A B (i + 1) (j + 1)) (k : K) :
    CellsAgree (Function.update A k (popCell (A k))) (Function.update B k (popCell (B k))) i j := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro l
  by_cases hl : l = k
  · subst l
    simp only [Function.update_self]
    by_cases hi : i < cap₁
    · have hj := h.1.mp hi
      rw [readCell, readCell, dif_pos hi, dif_pos hj]
      exact hNext.2.2 k
    · have hj := fun hj => hi (h.1.mpr hj)
      simp only [readCell, dif_neg hi, dif_neg hj]
  · simpa only [Function.update_of_ne hl] using h.2.2 l

private theorem WindowsAgree.push {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (k : K) (a : Γ k) :
    WindowsAgree (Function.update A k (pushCell a (A k))) (Function.update B k (pushCell a (B k))) r p q := by
  have hR := h.mono (Nat.le_succ r)
  exact ⟨hR.centers, fun i hi => (hR.prefixCells i hi).push (h.prefixCells (i - 1) (by omega)) k a,
    fun i hi => (hR.windowCells i hi).push (h.before hi) k a⟩

private theorem WindowsAgree.pop {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (k : K) :
    WindowsAgree (Function.update A k (popCell (A k))) (Function.update B k (popCell (B k))) r p q := by
  have hR := h.mono (Nat.le_succ r)
  exact ⟨hR.centers, fun i hi => (hR.prefixCells i hi).pop (h.prefixCells (i + 1) (by omega)) k,
    fun i hi => (hR.windowCells i hi).pop (h.after hi) k⟩

/-- The output of one machine statement at a requested cell only uses the
aligned input prefix and window, even across different capacities. -/
theorem runStmt_aligned (s : Stmt Γ Λ σ) (v : σ) (A : Bank Γ cap₁) (B : Bank Γ cap₂) (p q : ℕ)
    (h : WindowsAgree A B (readDepth s) p q) :
    let a := runStmt s v A
    let b := runStmt s v B
    a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) p = readCell (b.bank k) q := by
  induction s generalizing v A B with
  | push k f s ih =>
    exact ih v _ _ (h.push k (f v))
  | peek k f s ih =>
    have hv := (h.prefixCells 0 (Nat.zero_lt_succ _)).2.2 k
    simp only [runStmt, hv]
    exact ih _ _ _ (h.mono (Nat.le_succ _))
  | pop k f s ih =>
    have hv := (h.prefixCells 0 (Nat.zero_lt_succ _)).2.2 k
    simp only [runStmt, hv]
    exact ih _ _ _ (h.pop k)
  | load f s ih => exact ih (f v) A B h
  | branch f s₁ s₂ ih₁ ih₂ =>
    cases he : f v with
    | true => simpa only [runStmt, he, Bool.cond_true] using ih₁ v A B (h.mono (le_max_left _ _))
    | false => simpa only [runStmt, he, Bool.cond_false] using ih₂ v A B (h.mono (le_max_right _ _))
  | goto _ | halt =>
    exact ⟨rfl, rfl, h.atCenter.2.2⟩

/-- Finite representatives for all windows of a fixed radius. -/
abbrev WindowClass (radius : ℕ) := Fin (4 * radius + 3) × Fin (2 * radius + 2)

/-- Keep positions near the bottom unchanged and cap their capacity. For
positions farther from zero, encode only the visible distance to the top. -/
def windowClass (radius cap pos : ℕ) : WindowClass radius :=
  if h : pos < 2 * radius + 1 then
    (⟨min cap (4 * radius + 2), by omega⟩, ⟨pos, by omega⟩)
  else
    (⟨2 * radius + 1 + min (cap - pos) (radius + 1), by omega⟩,
      ⟨2 * radius + 1, by omega⟩)

private theorem range_map_add_nodup (n j : ℕ) :
    ((List.range n).map (j + ·)).Nodup := by
  exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

private theorem relevantCells_idx_prefix (radius pos i : ℕ) (hi : i < radius) :
    (relevantCells radius pos).idxOf i = i := by
  rw [relevantCells, List.idxOf_append_of_mem (List.mem_range.mpr hi)]
  have h := List.nodup_range (n := radius) |>.idxOf_getElem i (by simpa using hi)
  simpa only [List.getElem_range] using h

private theorem relevantCells_idx_far (radius pos i : ℕ) (hp : 2 * radius + 1 ≤ pos)
    (hi : i ≤ 2 * radius) :
    (relevantCells radius pos).idxOf (pos - radius + i) = radius + i := by
  have hn : pos - radius + i ∉ List.range radius := by
    rw [List.mem_range]
    omega
  rw [relevantCells, List.idxOf_append_of_notMem hn, List.length_range]
  have hx := (range_map_add_nodup (2 * radius + 1) (pos - radius)).idxOf_getElem i (by
    simp
    omega)
  simpa only [List.getElem_map, List.getElem_range] using congrArg (radius + ·) hx

omit [DecidableEq K] in
private theorem extendWindow_read_aligned
    (radius p q i j : ℕ) (W : Window Γ radius)
    (hCap : i < cap₁ ↔ j < cap₂) (hZero : i = 0 ↔ j = 0)
    (hi : i ∈ relevantCells radius p) (hj : j ∈ relevantCells radius q)
    (hIndex : (relevantCells radius p).idxOf i = (relevantCells radius q).idxOf j) :
    CellsAgree (extendWindow radius p W : Bank Γ cap₁) (extendWindow radius q W : Bank Γ cap₂) i j := by
  refine ⟨hCap, hZero, fun k => ?_⟩
  by_cases hIn : i < cap₁
  · have hjIn := hCap.mp hIn
    simp only [readCell, dif_pos hIn, dif_pos hjIn, extendWindow, dif_pos hi, dif_pos hj]
    congr 1
    apply Fin.ext
    exact hIndex
  · have hjIn := fun hjIn => hIn (hCap.mpr hjIn)
    simp only [readCell, dif_neg hIn, dif_neg hjIn]

omit [DecidableEq K] in
private theorem extendWindow_class_aligned (radius cap pos : ℕ) (W : Window Γ radius)
    (hPos : pos = 0 ∨ pos < cap) :
    let c := windowClass radius cap pos
    WindowsAgree (extendWindow radius pos W : Bank Γ cap)
      (extendWindow radius c.2 W : Bank Γ c.1) radius pos c.2 := by
  dsimp only
  by_cases hNear : pos < 2 * radius + 1
  · rw [show windowClass radius cap pos =
        (⟨min cap (4 * radius + 2), by omega⟩, ⟨pos, by omega⟩) from by simp [windowClass, hNear]]
    have cmp : ∀ i, i < 4 * radius + 2 → (i < cap ↔ i < min cap (4 * radius + 2)) := by
      intro i hi
      omega
    refine ⟨Or.inl rfl, fun i hi => ?_, fun i hi => ?_⟩
    · have hm : i ∈ relevantCells radius pos := by
        simp only [relevantCells, List.mem_append, List.mem_range]
        exact .inl hi
      exact extendWindow_read_aligned radius pos pos i i W (cmp i (by omega)) Iff.rfl hm hm rfl
    · let j := pos - radius + i
      have hm : j ∈ relevantCells radius pos := by
        simp only [relevantCells, List.mem_append, List.mem_map, List.mem_range]
        exact .inr ⟨i, by omega, rfl⟩
      exact extendWindow_read_aligned radius pos pos j j W (cmp j (by dsimp [j]; omega))
        Iff.rfl hm hm rfl
  · rw [show windowClass radius cap pos =
        (⟨2 * radius + 1 + min (cap - pos) (radius + 1), by omega⟩,
          ⟨2 * radius + 1, by omega⟩) from by simp [windowClass, hNear]]
    have hp : 2 * radius + 1 ≤ pos := by omega
    have hc : pos < cap := hPos.resolve_left (by omega)
    let q := 2 * radius + 1
    have hq : 2 * radius + 1 ≤ q := le_rfl
    let d := q + min (cap - pos) (radius + 1)
    change WindowsAgree (extendWindow radius pos W : Bank Γ cap)
      (extendWindow radius q W : Bank Γ d) radius pos q
    refine ⟨.inr ⟨by omega, by omega⟩, fun i hi => ?_, fun i hi => ?_⟩
    · have hm : ∀ p, i ∈ relevantCells radius p := by
        intro p
        simp only [relevantCells, List.mem_append, List.mem_range]
        exact .inl hi
      apply extendWindow_read_aligned radius pos q i i W (by dsimp [d]; omega) Iff.rfl (hm pos) (hm q)
      rw [relevantCells_idx_prefix _ _ _ hi, relevantCells_idx_prefix _ _ _ hi]
    · have hm : ∀ p, p - radius + i ∈ relevantCells radius p := by
        intro p
        simp only [relevantCells, List.mem_append, List.mem_map, List.mem_range]
        exact .inr ⟨i, by omega, rfl⟩
      have hCap : pos - radius + i < cap ↔ q - radius + i < d := by
        dsimp [d]
        omega
      have hZero : pos - radius + i = 0 ↔ q - radius + i = 0 := by omega
      have hIndex : (relevantCells radius pos).idxOf (pos - radius + i) =
          (relevantCells radius q).idxOf (q - radius + i) := by
        rw [relevantCells_idx_far _ _ _ hp hi, relevantCells_idx_far _ _ _ hq hi]
      exact extendWindow_read_aligned radius pos q (pos - radius + i) (q - radius + i) W
        hCap hZero (hm pos) (hm q) hIndex

/-- Every local transition table can be selected from a finite collection indexed
by the stack operation's maximum window radius, for all capacities. -/
theorem windowStep_eq_class [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ)
    (label : Option Λ) (state : σ) (W : Window Γ (maxReadDepth M))
    (hPos : pos = 0 ∨ pos < cap) :
    let c := windowClass (maxReadDepth M) cap pos
    windowStep M cap pos label state W = windowStep M c.1 c.2 label state W := by
  have hAligned := extendWindow_class_aligned (maxReadDepth M) cap pos W hPos
  dsimp only at hAligned ⊢
  cases label with
  | none => exact Prod.ext rfl (Prod.ext rfl (funext hAligned.atCenter.2.2))
  | some l =>
    have hDepth : readDepth (M l) ≤ maxReadDepth M :=
      Finset.le_sup (f := readDepth ∘ M) (Finset.mem_univ l)
    have h := runStmt_aligned (M l) state _ _ _ _ (hAligned.mono hDepth)
    exact Prod.ext h.1 (Prod.ext h.2.1 (funext h.2.2))

end QSampVerif.BoundedStackExecution
