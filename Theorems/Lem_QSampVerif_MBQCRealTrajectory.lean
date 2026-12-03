import Theorems.Lem_QSampVerif_MBQCRealVerticalMatrix
import Theorems.Lem_QSampVerif_MBQCTrapTrajectory

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord MBQCCopyReplay
open TrapCopy
open scoped Matrix Classical

noncomputable section

namespace MBQCRealTrajectory

variable {rows cols n : ℕ}

def verticalMode (column : ℕ) : Option Bool :=
  if column % 8 = 2 ∨ column % 8 = 4 then some false
  else if column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0 then some true
  else none

theorem verticalMode_spec (column row : ℕ) :
    brickworkVertical row column =
      match verticalMode column with | none => false | some shifted => decide (row%2 = shifted.toNat) := by
  unfold verticalMode brickworkVertical
  by_cases hEven : column % 8 = 2 ∨ column % 8 = 4
  · have hOdd : ¬ (column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0) := by omega
    simp only [if_pos hEven, Bool.toNat_false]
    by_cases h : row % 2 = 0 <;> simp [h,hEven,hOdd]
  · by_cases hOdd : column % 8 = 6 ∨ column % 8 = 0 ∧ column ≠ 0
    · simp only [if_neg hEven,if_pos hOdd,Bool.toNat_true]
      by_cases h : row % 2 = 0
      · simp [h,hEven]
      · have he : row % 2 = 1 := by omega
        simp [hOdd,he]
    · simp only [if_neg hEven,if_neg hOdd]
      split <;> simp [hEven,hOdd]

def verticalMatrix (hr : 2 ≤ rows) (c : ℕ) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  match verticalMode c with | none => 1 | some b => realCopyVerticalOn hr b

private theorem vertical_all (hr : 2 ≤ rows) (c : Fin cols) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (u : QState rows) :
    let before (r : Fin rows) := B.enteringKey r.val c.val
    let after (r : Fin rows) := B.horizontalKey r.val c.val
    ∃ a : ℂ, ‖a‖ = 1 ∧ MBQCRealColumn.vertical c (realCopyRowPad before *ᵥ u) =
      a • (realCopyRowPad after *ᵥ (verticalMatrix hr c.val *ᵥ u)) := by
  cases h : verticalMode c.val with
  | none =>
    have hN (row : ℕ) : brickworkVertical row c.val = false := by simpa only [h] using verticalMode_spec c.val row
    refine ⟨1,norm_one,?_⟩
    have hKey (r : Fin rows) : B.horizontalKey r.val c.val = B.enteringKey r.val c.val := by
      have hUnmatched (p : VerticalSweep.Pair rows c.val) (_ : p ∈ Column.pairs rows c.val) :
          r ≠ VerticalSweep.upper p ∧ r ≠ VerticalSweep.lower p := by
        have hs := p.property.2
        rw [hN] at hs
        contradiction
      rw [MBQCCopyReplay.horizontalKey, Column.unmatched_none B hRows c r hUnmatched]
    simp only [MBQCRealColumn.vertical_eq_identity c hN, verticalMatrix, h, Matrix.one_mulVec, one_smul, hKey]
  | some b =>
    have hB (row : ℕ) : brickworkVertical row c.val = decide (row % 2 = b.toNat) := by
      simpa only [h] using verticalMode_spec c.val row
    obtain ⟨a,ha,hRun⟩ := MBQCRealColumn.vertical_transport hr b c hB B hRows u
    refine ⟨a,ha,?_⟩
    simpa only [verticalMatrix,h,Matrix.mulVec_mulVec] using hRun

def activeAfter (c : Fin cols) : Fin cols :=
  if h : c.val+1 < cols then HorizontalSweep.successor c h else c

def keysAfter (B : MBQCCopyReplay) (c : Fin cols) (r : Fin rows) : RealCopyWireKey :=
  if c.val+1 < cols then B.enteringKey r.val (c.val+1) else B.horizontalKey r.val c.val

def logicalColumn (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8) (c : Fin cols) (u : QState rows) : QState rows :=
  let v := verticalMatrix hr c.val *ᵥ u
  if c.val+1 < cols then realCopyLogicalHorizontal (fun r => angle r.val c.val) *ᵥ v else v

def ketAfter (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (c : Fin cols)
    (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  if h : c.val+1 < cols then MBQCRealColumn.horizontalKets L B c h ket else ket

def freshKet (B : MBQCCopyReplay) (r : Fin rows) (c : Fin cols) : Bool → ℂ :=
  padXT (B.initial r.val c.val).1 (B.initial r.val c.val).2 *ᵥ equatorialState 0

def Ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (c : Fin cols) (ket : Fin n → Bool → ℂ) : Prop :=
  (∀ r j, c < j → ket (L.data (r,j)) = freshKet B r j) ∧
    ∀ r j (w : Fin 7), c ≤ j → ket (L.work ((r,j),w)) = Pi.single false (1 : ℂ)

private theorem state_smul (e : Fin rows ↪ Fin n) (a : ℂ) (u : QState rows) (ket : Fin n → Bool → ℂ) :
    MBQCRegister.state e (a • u) ket = a • MBQCRegister.state e u ket := by
  funext x
  simp only [MBQCRegister.state,Pi.smul_apply,smul_eq_mul,mul_assoc]

private theorem horizontal_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (c : Fin cols)
    (h : c.val+1 < cols) (rs : List (Fin rows)) (a : ℂ) (u : QState n) :
    rs.foldl (HorizontalSweep.response L B c h) (a • u) =
      a • rs.foldl (HorizontalSweep.response L B c h) u := by
  induction rs generalizing u with
  | nil => rfl
  | cons r rs ih => simp only [List.foldl_cons,HorizontalSweep.response_smul,ih]

/-- The actual edge operations for one real column, including all
literal raw reports. The active register, next Pauli-X/T pad, and
still-unused physical workspaces are all identified. -/
theorem run_column (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (c : Fin cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B c ket) :
    let start := realCopyRowPad (fun r => B.enteringKey r.val c.val) *ᵥ u
    let final := realCopyRowPad (keysAfter B c) *ᵥ logicalColumn hr angle c u
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ (if c.val+1 < cols then 1 else 0) ∧
      Column.response L B c (MBQCRegister.state (MBQCNativeTerminal.address L c) start ket) =
        MBQCRegister.state (MBQCNativeTerminal.address L (activeAfter c)) (a • final) (ketAfter L B c ket) ∧
      Ready L B (activeAfter c) (ketAfter L B c ket) := by
  obtain ⟨a,ha,hV⟩ := vertical_all hr c B hRows u
  let v := verticalMatrix hr c.val *ᵥ u
  by_cases hNext : c.val+1 < cols
  · let new := HorizontalSweep.successor c hNext
    have hKey : keysAfter B c = fun r : Fin rows => B.enteringKey r.val (c.val+1) := by
      funext r
      exact if_pos hNext
    have hLt : c < new := by change c.val < c.val+1; omega
    have hHReady (r : Fin rows) : MBQCRealHorizontal.Ready L B angle c hNext ket r :=
      ⟨hReady.1 r new hLt,fun j => hReady.2 r c j le_rfl⟩
    obtain ⟨b,hb,hRun⟩ := MBQCRealColumn.run_horizontal_transport L B angle hChoice c hNext ket v hHReady
    refine ⟨a*b,by rw [norm_mul,mul_pow,ha,one_pow,one_mul,hb,if_pos hNext,pow_one],?_,?_⟩
    · simp only [Column.response, dif_pos hNext, MBQCRealColumn.run_vertical, hV, state_smul,
        horizontal_smul, activeAfter, logicalColumn, ketAfter, if_pos hNext]
      change a • (List.finRange rows).foldl (HorizontalSweep.response L B c hNext)
        (MBQCRegister.state (MBQCNativeTerminal.address L c)
          (realCopyRowPad (fun r => B.horizontalKey r.val c.val) *ᵥ v) ket) = _
      rw [hRun,state_smul,smul_smul,hKey]
      simp only [← Matrix.mulVec_mulVec]
      rfl
    · simp only [activeAfter, ketAfter, dif_pos hNext]
      refine ⟨?_,?_⟩
      · intro r j hj
        have hFar : c < j := hLt.trans hj
        refine (MBQCRealColumn.horizontalKets_untouched L B c hNext _ ket ?_ (fun i w => L.separate _ _)).trans
          (hReady.1 r j hFar)
        intro k he
        exact (ne_of_gt hFar) (congrArg Prod.snd (L.data.injective he))
      · intro r j w hj
        have hFar : c < j := hLt.trans_le hj
        refine (MBQCRealColumn.horizontalKets_untouched L B c hNext _ ket (fun _ => (L.separate _ _).symm) ?_).trans
          (hReady.2 r j w hFar.le)
        intro i b he
        exact (ne_of_gt hFar) (congrArg (fun p => p.1.2) (L.work.injective he))
  · have hKey : keysAfter B c = fun r : Fin rows => B.horizontalKey r.val c.val := by
      funext r
      exact if_neg hNext
    refine ⟨a,by simp [ha,hNext],?_,?_⟩
    · simp only [Column.response, dif_neg hNext, MBQCRealColumn.run_vertical, hV, activeAfter,
        logicalColumn, ketAfter, if_neg hNext, hKey]
    · simpa only [activeAfter, ketAfter, dif_neg hNext] using hReady

private theorem take_succ (k : ℕ) (hk : k < cols) :
    (List.finRange cols).take (k+1) = (List.finRange cols).take k ++ [⟨k,hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_finRange]
  rfl

def logicalOutput (hr : 2 ≤ rows) (angle : ℕ → ℕ → ZMod 8) (cols : ℕ) (u : QState rows) : QState rows :=
  (List.finRange cols).foldl (fun v c => logicalColumn hr angle c v) u

def finalKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ket : Fin n → Bool → ℂ) :
    Fin n → Bool → ℂ :=
  (List.finRange cols).foldl (fun state c => ketAfter L B c state) ket

private theorem run_prefix (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (hCols : 0 < cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B ⟨0,hCols⟩ ket)
    (k : ℕ) (hk : k < cols) :
    let current : Fin cols := ⟨k,hk⟩
    let cs := (List.finRange cols).take k
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,hCols⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let plain := cs.foldl (fun v c => logicalColumn hr angle c v) u
    let residual := cs.foldl (fun state c => ketAfter L B c state) ket
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ k ∧
      cs.foldl (fun ψ c => Column.response L B c ψ) start =
        MBQCRegister.state (MBQCNativeTerminal.address L current)
          (a • (realCopyRowPad (fun r => B.enteringKey r.val current.val) *ᵥ plain)) residual ∧
      Ready L B current residual := by
  induction k with
  | zero =>
    refine ⟨1,by simp,?_,hReady⟩
    simp only [List.take_zero,List.foldl_nil,one_smul,MBQCCopyReplay.enteringKey]
  | succ k ih =>
    have hk' : k < cols := Nat.lt_of_succ_lt hk
    let c : Fin cols := ⟨k,hk'⟩
    let cs := (List.finRange cols).take k
    let plain := cs.foldl (fun v c => logicalColumn hr angle c v) u
    let residual := cs.foldl (fun state c => ketAfter L B c state) ket
    obtain ⟨a,ha,hState,hReadyNow⟩ := ih hk'
    obtain ⟨b,hb,hCol,hReadyAfter⟩ := run_column L hr B hRows angle hChoice c residual plain hReadyNow
    have hNext : c.val+1 < cols := hk
    have hActive : activeAfter c = (⟨k+1,hk⟩ : Fin cols) := by
      unfold activeAfter
      rw [dif_pos hNext]
      rfl
    have hKey : keysAfter B c = fun r : Fin rows => B.enteringKey r.val (k+1) := by
      funext r
      unfold keysAfter
      rw [if_pos hNext]
    refine ⟨a*b,?_,?_,?_⟩
    · rw [if_pos hNext, pow_one] at hb
      rw [norm_mul,mul_pow,ha,hb,pow_succ]
    · simp only [take_succ k hk', List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hState, state_smul, Column.response_smul, hCol, ← state_smul, smul_smul, hActive, hKey]
    · simp only [take_succ k hk',List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [hActive] at hReadyAfter
      exact hReadyAfter

/-- The entire native real-copy edge sequence gives the exact padded
logical column evolution at the ordered final wires. Every outgoing
horizontal column contributes the fixed squared factor 2^(-rows). -/
theorem run_edges (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (hCols : 0 < cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B ⟨0,hCols⟩ ket) :
    let last : Fin cols := ⟨cols-1,by omega⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,hCols⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let expected := logicalOutput hr angle cols u
    let keys (r : Fin rows) := B.outputKey cols r.val
    ∃ a : ℂ, ‖a‖ ^ 2 = ((2 : ℝ) ^ rows)⁻¹ ^ (cols-1) ∧
      (brickworkEdges rows cols).foldl (TrapCopy.edgeResponse L B) start =
        MBQCRegister.state (MBQCNativeTerminal.address L last)
          (a • (realCopyRowPad keys *ᵥ expected)) (finalKets L B ket) ∧
      Ready L B last (finalKets L B ket) := by
  let i := cols-1
  have hi : i < cols := by unfold i; omega
  let c : Fin cols := ⟨i,hi⟩
  let cs := (List.finRange cols).take i
  let plain := cs.foldl (fun v c => logicalColumn hr angle c v) u
  let residual := cs.foldl (fun state c => ketAfter L B c state) ket
  obtain ⟨a,ha,hState,hReadyNow⟩ := run_prefix L hr B hRows angle hChoice hCols ket u hReady i hi
  obtain ⟨b,hb,hCol,hReadyAfter⟩ := run_column L hr B hRows angle hChoice c residual plain hReadyNow
  have hLast : ¬ c.val+1 < cols := by change ¬cols-1+1 < cols; omega
  have hActive : activeAfter c = c := by unfold activeAfter; rw [dif_neg hLast]
  have hKey : keysAfter B c = fun r : Fin rows => B.outputKey cols r.val := by
    funext r
    simp only [keysAfter,if_neg hLast,MBQCCopyReplay.outputKey,c,i]
  have hSucc : i+1 = cols := by unfold i; omega
  have hList : List.finRange cols = cs ++ [c] := by
    rw [← take_succ i hi, hSucc, List.take_of_length_le (by simp)]
  refine ⟨a*b,?_,?_,?_⟩
  · rw [if_neg hLast, pow_zero] at hb
    rw [norm_mul,mul_pow,ha,hb,mul_one]
  · rw [TrapCopy.brickwork_response_eq]
    simp only [logicalOutput, finalKets]
    rw [hList]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hState,state_smul,Column.response_smul,hCol,← state_smul,smul_smul,hActive,hKey]
  · change Ready L B c (finalKets L B ket)
    unfold finalKets
    rw [hList]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hActive] at hReadyAfter
    exact hReadyAfter

/-- A real-copy branch followed by the actual terminal downgrade has
the row-ordered Pauli-encrypted output dyad. -/
theorem run_outputMarginal (L : MBQCQuantumGrid rows cols n) (hr : 2 ≤ rows)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (angle : ℕ → ℕ → ZMod 8) (hChoice : B.choice = .real angle)
    (hCols : 0 < cols) (ket : Fin n → Bool → ℂ) (u : QState rows) (hReady : Ready L B ⟨0,hCols⟩ ket)
    (hNorm : bornWeight (logicalOutput hr angle cols u) = 1) :
    let last : Fin cols := ⟨cols-1,by omega⟩
    let start := MBQCRegister.state (MBQCNativeTerminal.address L ⟨0,hCols⟩)
      (realCopyRowPad (fun r => B.initial r.val 0) *ᵥ u) ket
    let keys (r : Fin rows) := B.outputKey cols r.val
    let measured := (brickworkEdges rows cols).foldl (TrapCopy.edgeResponse L B) start
    let done := (List.finRange rows).foldl (MBQCNativeTerminal.response L last keys) measured
    let result := terminalPauli keys *ᵥ logicalOutput hr angle cols u
    HNTest.NativeMeasurement.referenceMarginal (MBQCNativeTerminal.address L last)
        (Matrix.vecMulVec done (star done)) = (bornWeight done : ℂ) • Matrix.vecMulVec result (star result) := by
  let c : Fin cols := ⟨cols-1,by omega⟩
  let keys (r : Fin rows) := B.outputKey cols r.val
  obtain ⟨a,_,hRun,hReadyFinal⟩ := run_edges L hr B hRows angle hChoice hCols ket u hReady
  dsimp only
  rw [hRun]
  exact MBQCNativeTerminal.run_outputMarginal L c keys (finalKets L B ket) (logicalOutput hr angle cols u)
    hNorm a (fun r j => hReadyFinal.2 r c j le_rfl)

end MBQCRealTrajectory

end

end QSampVerif
