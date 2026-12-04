import Theorems.Lem_QSampVerif_NativeArenaChronologicalHistory
import Theorems.Lem_QSampVerif_NativeSourceStoppedChronology

set_option autoImplicit false
set_option maxRecDepth 9200
set_option maxHeartbeats 2450000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

/-- Accumulate the chronological raw-path log. The log may forget
private refinements once their contribution to the live state is fixed. -/
def nativeRawHistoryLog {R : ℕ → Type} {Log : Type*} (append : ∀ j, Log → R j → Log) (initial : Log) :
    ∀ t, NativeArenaHistory R t → Log
  | 0, _ => initial
  | j+1, p => append j (nativeRawHistoryLog append initial j p.1) p.2

/-- Coefficients of the raw path multiply in original chronological
order. In particular, a rejected local side gives the path zero weight. -/
noncomputable def nativeRawHistoryWeight {R : ℕ → Type} (w : ∀ j, R j → ℝ) :
    ∀ t, NativeArenaHistory R t → ℝ
  | 0, _ => 1
  | j+1, p => nativeRawHistoryWeight w j p.1 * w j p.2

/-- Identify a chronological pair history with its independently drawn
per-attempt advice array and its original unmodified report history. -/
def nativeRawHistoryAdviceEquiv (Advice R : ℕ → Type) :
    ∀ t, NativeArenaHistory (fun i => Advice i × R i) t ≃ (∀ i : Fin t, Advice i.val) × NativeArenaHistory R t
  | 0 =>
    { toFun := fun _ => ((fun i => Fin.elim0 i),())
      invFun := fun _ => ()
      left_inv := fun p => Subsingleton.elim _ _
      right_inv := fun p => Prod.ext (funext (fun i => Fin.elim0 i)) (Subsingleton.elim _ _) }
  | j+1 =>
    let e := nativeRawHistoryAdviceEquiv Advice R j
    let toLast := Fin.snocEquiv (fun i : Fin (j+1) => Advice i.val)
    { toFun := fun p => (toLast (p.2.1,(e p.1).1),(e p.1).2,p.2.2)
      invFun := fun p => (e.symm ((toLast.symm p.1).2,p.2.1),(toLast.symm p.1).1,p.2.2)
      left_inv := by
        intro p
        simp only [Equiv.symm_apply_apply]
        exact Prod.ext (e.symm_apply_apply p.1) rfl
      right_inv := by
        intro p
        simp only [Equiv.apply_symm_apply]
        exact Prod.ext (toLast.apply_symm_apply p.1) rfl }

theorem nativeRawHistoryWeight_advice {Advice R : ℕ → Type} (w : ∀ j, Advice j → ℝ) (v : ∀ j, R j → ℝ)
    (t : ℕ) (p : NativeArenaHistory (fun i => Advice i × R i) t) :
    let q := nativeRawHistoryAdviceEquiv Advice R t p
    nativeRawHistoryWeight (fun j r => w j r.1 * v j r.2) t p =
      (∏ i : Fin t, w i.val (q.1 i)) * nativeRawHistoryWeight v t q.2 := by
  dsimp only
  induction t with
  | zero => simp [nativeRawHistoryWeight]
  | succ j ih =>
    simp only [nativeRawHistoryAdviceEquiv,Equiv.coe_fn_mk,nativeRawHistoryWeight,Fin.snocEquiv_apply]
    rw [ih p.1,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
    ring

/-- A chronological raw history with the independent advice embedded
in each branch acts exactly like the original report history with that
whole advice tape fixed. -/
theorem nativeRawHistoryKet_advice {Advice R : ℕ → Type} {live : ℕ → ℕ}
    (next : ∀ j, Advice j → R j → QState (live j) → QState (live (j+1)))
    (fixed : ∀ j, R j → QState (live j) → QState (live (j+1))) (init : QState (live 0))
    (t : ℕ) (p : NativeArenaHistory (fun i => Advice i × R i) t) :
    let q := nativeRawHistoryAdviceEquiv Advice R t p
    (∀ i : Fin t, next i.val (q.1 i) = fixed i.val) →
      nativeArenaHistoryKet (fun j r => next j r.1 r.2) init t p = nativeArenaHistoryKet fixed init t q.2 := by
  induction t with
  | zero => intro q _; rfl
  | succ j ih =>
    dsimp only
    intro agree
    let earlier := nativeRawHistoryAdviceEquiv Advice R j p.1
    have hEarlier (i : Fin j) : next i.val (earlier.1 i) = fixed i.val := by
      have h := agree i.castSucc
      simpa only [nativeRawHistoryAdviceEquiv,Equiv.coe_fn_mk,Fin.snocEquiv_apply,Fin.snoc_castSucc,Fin.val_castSucc] using h
    have hLast : next j p.2.1 = fixed j := by
      have h := agree (Fin.last j)
      simpa only [nativeRawHistoryAdviceEquiv,Equiv.coe_fn_mk,Fin.snocEquiv_apply,Fin.snoc_last,Fin.val_last] using h
    change next j p.2.1 p.2.2 (nativeArenaHistoryKet (fun k r => next k r.1 r.2) init j p.1) =
      fixed j p.2.2 (nativeArenaHistoryKet fixed init j earlier.2)
    rw [hLast,ih p.1 hEarlier]

/-- The original chronological record list is the pointwise projection
of all earlier raw outcomes in their original order. -/
theorem nativeRawHistoryLog_append_record {R : ℕ → Type} {A : Type*} (record : ∀ j, R j → A)
    (t : ℕ) (p : NativeArenaHistory R t) :
    nativeRawHistoryLog (fun j hist r => hist ++ [record j r]) [] t p =
      List.ofFn (fun i : Fin t => record i.val (nativeArenaHistoryGet t p i.val i.isLt)) := by
  induction t with
  | zero => rfl
  | succ j ih =>
    simp only [nativeRawHistoryLog,ih p.1,List.ofFn_succ_last]
    congr 1
    · apply congrArg List.ofFn
      funext i
      have hj : i.val ≠ j := Nat.ne_of_lt i.isLt
      simp only [Fin.val_castSucc,nativeArenaHistoryGet,dif_neg hj]
    · simp only [Fin.val_last,nativeArenaHistoryGet,dif_pos trivial]

/-- The product of local side guards is the indicator that every
chronologically recorded branch passed its own local guard. -/
theorem nativeRawHistoryWeight_indicator {R : ℕ → Type} (allow : ∀ j, R j → Bool)
    (t : ℕ) (p : NativeArenaHistory R t) :
    nativeRawHistoryWeight (fun j r => if allow j r then 1 else 0) t p =
      if ∀ i : Fin t, allow i.val (nativeArenaHistoryGet t p i.val i.isLt) = true then 1 else 0 := by
  induction t with
  | zero => simp [nativeRawHistoryWeight]
  | succ j ih =>
    let before := ∀ i : Fin j, allow i.val (nativeArenaHistoryGet j p.1 i.val i.isLt) = true
    let all := ∀ i : Fin (j+1), allow i.val (nativeArenaHistoryGet (j+1) p i.val i.isLt) = true
    have hAll : all ↔ before ∧ allow j p.2 = true := by
      constructor
      · intro h
        constructor
        · intro i
          have hEarlier := h i.castSucc
          simpa only [Fin.val_castSucc,nativeArenaHistoryGet,dif_neg (Nat.ne_of_lt i.isLt)] using hEarlier
        · have hLast := h (Fin.last j)
          simpa only [Fin.val_last,nativeArenaHistoryGet,dif_pos trivial] using hLast
      · rintro ⟨hEarlier,hLast⟩ i
        by_cases hi : i.val = j
        · have he : i = Fin.last j := Fin.ext hi
          subst i
          simpa only [Fin.val_last,nativeArenaHistoryGet,dif_pos trivial] using hLast
        · have hj : i.val < j := by omega
          simpa only [nativeArenaHistoryGet,dif_neg hi] using hEarlier ⟨i.val,hj⟩
    change nativeRawHistoryWeight (fun k r => if allow k r then 1 else 0) j p.1 *
      (if allow j p.2 then 1 else 0) = if all then 1 else 0
    rw [ih p.1]
    change (if before then 1 else 0) * (if allow j p.2 then 1 else 0) = if all then 1 else 0
    by_cases hBefore : before
    · by_cases hLast : allow j p.2 = true
      · simp only [if_pos hBefore,if_pos hLast,if_pos (hAll.mpr ⟨hBefore,hLast⟩),one_mul]
      · simp only [if_pos hBefore,if_neg hLast,if_neg (fun h => hLast (hAll.mp h).2),mul_zero]
    · simp only [if_neg hBefore,if_neg (fun h => hBefore (hAll.mp h).1),zero_mul]

private abbrev RawHistoryDensity (Log : Type*) (width : ℕ) := Log →₀ Matrix (Qubits width) (Qubits width) ℂ

/-- If each one-slot channel sums the same weighted original raw branches,
the composed chronological channel is their exact logged raw density.
The branch dimensions can change with the original retained rank. -/
theorem nativeSourceRawDensityChronology {R : ℕ → Type} [∀ j, Fintype (R j)] {Log : Type*} {live : ℕ → ℕ}
    (initLog : Log) (initKet : QState (live 0))
    (append : ∀ j, Log → R j → Log) (w : ∀ j, R j → ℝ)
    (next : ∀ j, R j → QState (live j) → QState (live (j+1)))
    (D : ∀ j, RawHistoryDensity Log (live j) →ₗ[ℝ] RawHistoryDensity Log (live (j+1)))
    (N : ℕ) (hD : ∀ j < N, ∀ (h : Log) (ψ : QState (live j)),
      D j (Finsupp.single h (Matrix.vecMulVec ψ (star ψ))) =
        ∑ r : R j, w j r • Finsupp.single (append j h r) (Matrix.vecMulVec (next j r ψ) (star (next j r ψ)))) :
    dependentChronologicalApply (fun j => RawHistoryDensity Log (live j))
      (Finsupp.single initLog (Matrix.vecMulVec initKet (star initKet))) N (fun j => D j.val) =
      ∑ p : NativeArenaHistory R N, nativeRawHistoryWeight w N p •
        Finsupp.single (nativeRawHistoryLog append initLog N p)
          (Matrix.vecMulVec (nativeArenaHistoryKet next initKet N p) (star (nativeArenaHistoryKet next initKet N p))) := by
  induction N with
  | zero =>
    rw [Fintype.sum_unique]
    change _ = (1 : ℝ) • _
    rw [one_smul]
    rfl
  | succ j ih =>
    let path (p : NativeArenaHistory R j) := nativeArenaHistoryKet next initKet j p
    let old (p : NativeArenaHistory R j) := nativeRawHistoryLog append initLog j p
    let weight (p : NativeArenaHistory R j) := nativeRawHistoryWeight w j p
    rw [dependentChronologicalApply_succ]
    change D j (dependentChronologicalApply (fun k => RawHistoryDensity Log (live k))
      (Finsupp.single initLog (Matrix.vecMulVec initKet (star initKet))) j (fun i => D i.val)) = _
    rw [ih (fun i hi => hD i (Nat.lt_succ_of_lt hi)),map_sum]
    let term (p : NativeArenaHistory R j × R j) :=
      (weight p.1 * w j p.2) • Finsupp.single (append j (old p.1) p.2)
        (Matrix.vecMulVec (next j p.2 (path p.1)) (star (next j p.2 (path p.1))))
    change _ = ∑ p : NativeArenaHistory R j × R j, term p
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    change D j (weight p • Finsupp.single (old p) (Matrix.vecMulVec (path p) (star (path p)))) = _
    rw [map_smul,hD j (Nat.lt_succ_self j),Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _ => smul_smul (weight p) (w j r) _)

end QSampVerif.HNTest.NativeLabel
