import Theorems.Lem_QSampVerif_CCZDeferredReadPlan

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

universe u w

private abbrev ReadWord (m : ℕ) := Fin m → ZMod 2
private abbrev ReadMasks (m : ℕ) := ReadWord m × ReadWord m

/-- The last register index of a consecutive chronological interval. -/
def physicalReadPathEnd (start : ℕ) : ℕ → ℕ
  | 0 => start
  | h + 1 => physicalReadPathEnd (start + 1) h

theorem physicalReadPathEnd_eq_add (start h : ℕ) : physicalReadPathEnd start h = start + h := by
  induction h generalizing start with
  | zero => rfl
  | succ h ih => simp only [physicalReadPathEnd, ih, Nat.add_assoc, Nat.add_comm 1 h]

/-- The actual matrix row selected by the original raw report and the fixed
accepted hidden measurement label at this cut. -/
noncomputable def selectedPhysicalReadKraus {m : ℕ} {A B C : Type u} {R : Type w} [Fintype A]
    (round : UseFreshRound C A B R m) (p : ReadMasks m) (y : ReadWord m) : Matrix B C ℂ :=
  (Distillation.retainedPaddedBranch round.attack y p * round.prepare).submatrix
    (fun b => (round.raw,b)) id

/-- Keeping the measured word makes the accepted hidden index unique. The
literal density instrument of such a cut is the deferred path Kraus row when
strict decoding succeeds, with exact zero on rejection. -/
theorem acceptingPhysicalRoundAt_selectedKraus {m : ℕ} {A B C : Type u}
    [Fintype A] [Fintype C]
    (a : UseFreshRound C A B (ReadWord m) m)
    (M : Matrix (ReadWord m × B) (ReadWord m × A) ℂ) (hM : a.attack = keepMeasuredWord M)
    (p : ReadMasks m) (ρ : Matrix C C ℂ) :
    Distillation.acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw p ρ =
      if a.raw + p.1 ∈ a.accept a.raw then
        let K : Matrix B C ℂ := selectedPhysicalReadKraus a p (a.raw + p.1)
        K * ρ * Kᴴ
      else 0 := by
  rw [hM, acceptingPhysicalRoundAt_keepMeasuredWord]
  by_cases hAcc : a.raw + p.1 ∈ a.accept a.raw
  · rw [if_pos hAcc, if_pos hAcc]
    let y := a.raw + p.1
    have hWord : y + p.1 = a.raw := by
      have hp : p.1 + p.1 = 0 := funext fun i => (by decide : ∀ b : ZMod 2, b + b = 0) (p.1 i)
      change a.raw + p.1 + p.1 = _
      rw [add_assoc, hp, add_zero]
    have hK : selectedPhysicalReadKraus a p y = Distillation.retainedPaddedBranch M y p * a.prepare := by
      unfold selectedPhysicalReadKraus
      rw [hM]
      ext b c
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [retainedPaddedBranch_keepMeasuredWord, if_pos hWord]
      rfl
    change _ = selectedPhysicalReadKraus a p y * ρ * (selectedPhysicalReadKraus a p y)ᴴ
    rw [hK]
  · rw [if_neg hAcc, if_neg hAcc]

/-- Compile a fixed raw-view physical decoder path to a circuit retaining all
consumed measurement outputs. The live and private register dimensions may
change on every read. -/
noncomputable def deferredPhysicalReadPath {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, ReadMasks (m i)) (y : ∀ i, ReadWord (m i)) (start : ℕ) (h : ℕ) :
    DeferredReadPlan (V (physicalReadPathEnd start h)) (V start) :=
  match h with
  | 0 => .done (1 : Matrix (V start) (V start) ℂ)
  | remaining + 1 =>
    let a := round start
    .read (deferredPhysicalRead a.prepare a.attack (p start)) (physicalReadEffect (p start) (y start) a.raw)
      (deferredPhysicalReadPath m round p y (start + 1) remaining)
termination_by h

/-- Compose the actual raw branch matrices in their physical chronological
order, with all classical choices already fixed by the retained view. -/
noncomputable def physicalReadPathKraus {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, ReadMasks (m i)) (y : ∀ i, ReadWord (m i)) (start : ℕ) (h : ℕ) :
    Matrix (V (physicalReadPathEnd start h)) (V start) ℂ :=
  match h with
  | 0 => (1 : Matrix (V start) (V start) ℂ)
  | remaining + 1 => physicalReadPathKraus m round p y (start + 1) remaining *
      selectedPhysicalReadKraus (round start) (p start) (y start)
termination_by h

private theorem deferredPhysicalReadPath_chronological {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, ReadMasks (m i)) (y : ∀ i, ReadWord (m i)) (start h : ℕ) :
    (deferredPhysicalReadPath m round p y start h).chronological = physicalReadPathKraus m round p y start h := by
  induction h generalizing start with
  | zero =>
    rw [deferredPhysicalReadPath, physicalReadPathKraus]
    rfl
  | succ h ih =>
    rw [deferredPhysicalReadPath, physicalReadPathKraus]
    let a := round start
    let P := deferredPhysicalReadPath m round p y (start + 1) h
    let K := selectedPhysicalReadKraus a (p start) (y start)
    change (DeferredReadPlan.read (deferredPhysicalRead a.prepare a.attack (p start))
      (physicalReadEffect (p start) (y start) a.raw) P).chronological =
          physicalReadPathKraus m round p y (start + 1) h * K
    calc
      _ = P.chronological * K := chronological_deferredPhysicalRead (m := m start)
        a.prepare a.attack (p start) (y start) a.raw P
      _ = _ := congrArg (· * K) (ih (start + 1))

/-- Selecting the original report path on the deferred physical circuit gives
exactly the chronological product of the corresponding branch Kraus maps.
For Section 10 one can use this at all 826 reads of the fixed public view. -/
theorem deferredPhysicalReadPath_eq_kraus {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, ReadMasks (m i)) (y : ∀ i, ReadWord (m i)) (start h : ℕ) :
    let P := deferredPhysicalReadPath m round p y start h
    DeferredReadPlan.readSlice (A := V (physicalReadPathEnd start h)) P.readEffect * P.deferred =
      physicalReadPathKraus m round p y start h := by
  exact (DeferredReadPlan.readSlice_mul_deferred _).trans
    (deferredPhysicalReadPath_chronological m round p y start h)

/-- Run the actual accepted density update at every stage of one raw view. -/
noncomputable def physicalReadPathDensity {V A : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (ReadWord (m i)) (m i))
    (p : ∀ i, ReadMasks (m i)) (start h : ℕ) (ρ : Matrix (V start) (V start) ℂ) :
    Matrix (V (physicalReadPathEnd start h)) (V (physicalReadPathEnd start h)) ℂ :=
  match h with
  | 0 => ρ
  | remaining + 1 =>
    let a := round start
    physicalReadPathDensity m round p (start + 1) remaining
      (Distillation.acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (p start) ρ)
termination_by h

/-- A successful fixed-pad raw view of an arbitrary compatible ciphertext
operator is exactly the conjugation by the chronological native Kraus product.
Every term is selected by the unique hidden word decoded from the original raw
report and its own pad. -/
theorem physicalReadPathDensity_eq_kraus {V A : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (ReadWord (m i)) (m i))
    (p : ∀ i, ReadMasks (m i))
    (M : ∀ i, Matrix (ReadWord (m i) × V (i + 1)) (ReadWord (m i) × A i) ℂ)
    (hAttack : ∀ i, (round i).attack = keepMeasuredWord (M i))
    (start h : ℕ) (ρ : Matrix (V start) (V start) ℂ)
    (hAccept : ∀ i, start ≤ i → i < start + h → (round i).raw + (p i).1 ∈ (round i).accept (round i).raw) :
    let K := physicalReadPathKraus m round p (fun i => (round i).raw + (p i).1) start h
    physicalReadPathDensity m round p start h ρ = K * ρ * Kᴴ := by
  dsimp only
  induction h generalizing start with
  | zero =>
    rw [physicalReadPathDensity, physicalReadPathKraus]
    change ρ = (1 : Matrix (V start) (V start) ℂ) * ρ * (1 : Matrix (V start) (V start) ℂ)ᴴ
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  | succ h ih =>
    rw [physicalReadPathDensity, physicalReadPathKraus]
    let a := round start
    let K := selectedPhysicalReadKraus a (p start) (a.raw + (p start).1)
    let L := physicalReadPathKraus m round p (fun i => (round i).raw + (p i).1) (start + 1) h
    have hNow : a.raw + (p start).1 ∈ a.accept a.raw := hAccept start (Nat.le_refl _) (by omega)
    have hTail : ∀ i, start + 1 ≤ i → i < start + 1 + h →
        (round i).raw + (p i).1 ∈ (round i).accept (round i).raw := by
      intro i hi hj
      exact hAccept i (by omega) (by omega)
    change physicalReadPathDensity m round p (start + 1) h
      (Distillation.acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (p start) ρ) =
        (L * K) * ρ * (L * K)ᴴ
    rw [acceptingPhysicalRoundAt_selectedKraus a (M start) (hAttack start), if_pos hNow]
    rw [ih (start + 1) _ hTail]
    simp only [K, L, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end QSampVerif.CCZInjection
