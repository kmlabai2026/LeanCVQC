import Theorems.Lem_QSampVerif_MBQCRealPauliRecord
import Theorems.Lem_QSampVerif_MBQCRealTrajectory

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.MBQCRealTrajectory

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

variable {rows cols : ℕ}

/-- The fixed measured Pauli branch of one real brickwork column, with
its private decoded register still carried by the branch coordinates. -/
def pauliRecordedColumn (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : Fin rows → Fin cols → Bool) (c : Fin cols) (u : QState rows) : QState rows :=
  let afterCZ := verticalMatrix hr c.val *ᵥ u
  if c.val+1 < cols then (List.finRange rows).foldl
      (fun v r => realPauliRowResponse (angle r.val c.val) (flip r c) (sign r c) (decoded r c) r v) afterCZ
  else afterCZ

def pauliLogicalColumn (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip : Fin rows → Fin cols → Bool) (c : Fin cols) (u : QState rows) : QState rows :=
  let afterCZ := verticalMatrix hr c.val *ᵥ u
  if c.val+1 < cols then (rowTensor (fun r : Fin rows =>
      pauliX ^ (flip r c).toNat * (hadamard * gateT ^ (angle r.val c.val).val))) *ᵥ afterCZ
  else afterCZ

def pauliRecordedColumnScalar (flip sign decoded : Fin rows → Fin cols → Bool) (c : Fin cols) : ℂ :=
  if c.val+1 < cols then ∏ r, realPauliRowScalar (flip r c) (sign r c) (decoded r c) else 1

/-- The real column has the intended gates and only the logical X faults
of the isolated measured Paulis. All remaining phases multiply a common
private outcome vector. -/
theorem pauliRecordedColumn_factor (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : Fin rows → Fin cols → Bool) (c : Fin cols) (u : QState rows) :
    pauliRecordedColumn hr angle flip sign decoded c u =
      pauliRecordedColumnScalar flip sign decoded c • pauliLogicalColumn hr angle flip c u := by
  unfold pauliRecordedColumn pauliRecordedColumnScalar pauliLogicalColumn
  by_cases h : c.val+1 < cols
  · simp only [h,if_true]
    rw [realPauliHorizontalSweep_factor, allRows_eq_rowTensor]
    have hProd (f : Fin rows → ℂ) : ((List.finRange rows).map f).prod = ∏ r, f r := by
      simpa only [List.toFinset_finRange] using (List.prod_toFinset f (List.nodup_finRange rows)).symm
    rw [hProd]
  · simp [h]

private theorem pauliLogicalColumn_smul (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip : Fin rows → Fin cols → Bool) (c : Fin cols) (a : ℂ) (u : QState rows) :
    pauliLogicalColumn hr angle flip c (a • u) = a • pauliLogicalColumn hr angle flip c u := by
  unfold pauliLogicalColumn
  split_ifs <;> simp only [Matrix.mulVec_smul]

/-- Runs are chronological over exactly the native columns. Any fixed
record has a scalar independent of its input state, and the scalar's
Pauli phases stay paired until the record is traced out. -/
theorem pauliRecordedSweep_factor (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign decoded : Fin rows → Fin cols → Bool) (cs : List (Fin cols)) (u : QState rows) :
    cs.foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) u =
      (cs.map (pauliRecordedColumnScalar flip sign decoded)).prod •
        cs.foldl (fun v c => pauliLogicalColumn hr angle flip c v) u := by
  have hScale (xs : List (Fin cols)) (a : ℂ) (v : QState rows) :
      xs.foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) (a • v) =
        a • xs.foldl (fun v c => pauliRecordedColumn hr angle flip sign decoded c v) v := by
    induction xs generalizing v with
    | nil => rfl
    | cons c xs ih =>
      rw [List.foldl_cons,List.foldl_cons,pauliRecordedColumn_factor,pauliRecordedColumn_factor,
        pauliLogicalColumn_smul,smul_comm (pauliRecordedColumnScalar flip sign decoded c),ih]
  induction cs generalizing u with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,List.foldl_cons, List.map_cons,List.prod_cons,pauliRecordedColumn_factor,hScale,ih,smul_smul]

/-- A fixed Pauli history with no measured X component gives exactly the
original logical real-copy output on every decoded record. -/
theorem pauliRecordedSweep_noFlip (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (sign decoded : Fin rows → Fin cols → Bool) (u : QState rows) :
    (List.finRange cols).foldl (fun v c => pauliRecordedColumn hr angle (fun _ _ => false) sign decoded c v) u =
      ((List.finRange cols).map (pauliRecordedColumnScalar (fun _ _ => false) sign decoded)).prod •
        logicalOutput hr angle cols u := by
  rw [pauliRecordedSweep_factor]
  congr 1
  unfold logicalOutput
  congr 1
  funext v c
  simp only [pauliLogicalColumn,logicalColumn,Bool.toNat_false,pow_zero,Matrix.one_mul,realCopyLogicalHorizontal,brickworkStep]

private abbrev Measured (rows last : ℕ) := Fin rows × Fin last

private def actualDecoded {last : ℕ} (d : Measured rows last → Bool) (r : Fin rows) (c : Fin (last+1)) : Bool :=
  if h : c.val < last then d (r,⟨c.val,h⟩) else false

private def realPauliCopyScalar {last : ℕ} (flip sign : Fin rows → Fin (last+1) → Bool)
    (d : Measured rows last → Bool) : ℂ :=
  ∏ p : Measured rows last, realPauliRowScalar (flip p.1 p.2.castSucc) (sign p.1 p.2.castSucc) (d p)

/-- The complete normalized private decoded record for the real-copy
brickwork contains exactly the horizontally consumed vertices. -/
def realPauliCopyRecord {last : ℕ} (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (flip sign : Fin rows → Fin (last+1) → Bool) (u : QState rows) :
    ((Measured rows last → Bool) × Qubits rows) → ℂ :=
  fun p => ((List.finRange (last+1)).foldl (fun v c => pauliRecordedColumn hr angle flip sign (actualDecoded p.1) c v) u) p.2

private theorem actualDecoded_castSucc {last : ℕ} (d : Measured rows last → Bool) (r : Fin rows) (c : Fin last) :
    actualDecoded d r c.castSucc = d (r,c) :=
  dif_pos c.isLt

private theorem realPauliCopyScalar_eq_history {last : ℕ} (flip sign : Fin rows → Fin (last+1) → Bool)
    (d : Measured rows last → Bool) :
    ((List.finRange (last+1)).map (pauliRecordedColumnScalar flip sign (actualDecoded d))).prod =
      realPauliCopyScalar flip sign d := by
  rw [← List.prod_toFinset _ (List.nodup_finRange (last+1))]
  simp only [List.toFinset_finRange,Fin.prod_univ_castSucc,pauliRecordedColumnScalar]
  have h : ¬ (Fin.last last).val+1 < last+1 := by simp
  rw [if_neg h,mul_one]
  rw [realPauliCopyScalar,Fintype.prod_prod_type,Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro c _
  have h : c.castSucc.val+1 < last+1 := by simpa only [Fin.val_castSucc,Nat.add_lt_add_iff_right] using c.isLt
  simp only [if_pos h, actualDecoded_castSucc]

/-- Each common Pauli history gives unit total decoded record mass,
including all record-dependent phases, after the final column. -/
theorem realPauliCopyScalar_normalized {last : ℕ} (flip sign : Fin rows → Fin (last+1) → Bool) :
    ∑ d : Measured rows last → Bool, ‖realPauliCopyScalar flip sign d‖ ^ 2 = 1 := by
  simp only [realPauliCopyScalar,norm_prod,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (p : Measured rows last) (b : Bool) =>
    ‖realPauliRowScalar (flip p.1 p.2.castSucc) (sign p.1 p.2.castSucc) b‖ ^ 2)]
  simp only [norm_realPauliRowScalar_sq,Fintype.sum_bool, show (1/2 : ℝ)+(1/2)=1 by norm_num,Finset.prod_const_one]

/-- Tracing the actual coherent decoded record gives the exact original
real-copy output when the fixed measured Paulis are all harmless for
traps. This identity preserves a cross term, not just a self density. -/
theorem realPauliCopyRecord_noFlip_cross {last : ℕ} (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8)
    (sign : Fin rows → Fin (last+1) → Bool) (u v : QState rows) :
    let w := logicalOutput hr angle (last+1) u
    let z := logicalOutput hr angle (last+1) v
    let x := realPauliCopyRecord hr angle (fun _ _ => false) sign u
    let y := realPauliCopyRecord hr angle (fun _ _ => false) sign v
    traceExtracted (Matrix.vecMulVec x (star y)) = Matrix.vecMulVec w (star z) := by
  intro w z x y
  let σ (d : Measured rows last → Bool) := realPauliCopyScalar (fun _ _ => false) sign d
  have hx (d : Measured rows last → Bool) (p : Qubits rows) : x (d,p) = σ d * w p := by
    have h := congrFun (pauliRecordedSweep_noFlip hr angle sign (actualDecoded d) u) p
    rwa [realPauliCopyScalar_eq_history] at h
  have hy (d : Measured rows last → Bool) (p : Qubits rows) : y (d,p) = σ d * z p := by
    have h := congrFun (pauliRecordedSweep_noFlip hr angle sign (actualDecoded d) v) p
    rwa [realPauliCopyScalar_eq_history] at h
  have hNorm : (∑ d : Measured rows last → Bool, σ d * star (σ d)) = 1 := by
    simp only [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_sum]
    rw [realPauliCopyScalar_normalized,Complex.ofReal_one]
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,hx,hy,star_mul]
  calc
    _ = ∑ d, (σ d * star (σ d)) * (w a * star (z b)) := by
      apply Finset.sum_congr rfl
      intro _ _
      ring
    _ = _ := by rw [← Finset.sum_mul,hNorm,one_mul]

end

end QSampVerif.MBQCRealTrajectory
