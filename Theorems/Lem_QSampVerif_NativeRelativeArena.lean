import Theorems.Lem_QSampVerif_NativeReportOnlySchedule
import Theorems.Lem_QSampVerif_NativeAdaptiveScheduleCompiler

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open NativeTapeTemplate

/-- Only the original steps within the verifier's actual remaining
horizon require workspace or copied reply cells. -/
def boundedRelativeProver (P : Prover) (start rounds : ℕ) : Prover :=
  ⟨P.n,(P.steps.drop start).take rounds⟩

theorem boundedRelativeProver_step (P : Prover) (start rounds i : ℕ) (hi : i < rounds) :
    (boundedRelativeProver P start rounds).steps[i]? = P.steps[start+i]? := by
  change ((P.steps.drop start).take rounds)[i]? = _
  rw [List.getElem?_take,if_pos hi,List.getElem?_drop]

theorem boundedRelativeProver_steps_le (P : Prover) (start rounds : ℕ) :
    (boundedRelativeProver P start rounds).steps.length ≤ rounds := by simp [boundedRelativeProver]

/-- Truncation does not change any remaining physical operation the
original verifier can actually reach. -/
theorem runFrom_boundedRelativeProver (A : ClassicalParty) (P : Prover) (z : Option Str)
    (start rounds i k : ℕ) (hi : i+k ≤ rounds) (history : Transcript) (ψ : QState P.n) :
    runFrom A (boundedRelativeProver P start rounds) z i k history ψ = runFrom A P z (start+i) k history ψ := by
  induction k generalizing i history ψ with
  | zero => rfl
  | succ k ih =>
    have hstep := boundedRelativeProver_step P start rounds i (by omega)
    simp only [runFrom,hstep]
    congr 1
    apply Finset.sum_congr rfl
    intro coins _
    have hRest : i+1+k ≤ rounds := by omega
    cases h : P.steps[start+i]? with
    | none => exact ih (i+1) hRest _ _
    | some s =>
      apply Finset.sum_congr rfl
      intro reply _
      exact ih (i+1) hRest _ _

namespace AdaptiveArena

/-- A contiguous bank for each literal round's ordered raw reports. -/
def replyPrefix (P : Prover) (i : ℕ) : ℕ := ((P.steps.take i).map fun s => s.outW.length).sum

theorem replyPrefix_mono (P : Prover) : Monotone (replyPrefix P) := by
  intro i j hij
  unfold replyPrefix
  have hp : (P.steps.take i).map (fun s => s.outW.length) <+: (P.steps.take j).map (fun s => s.outW.length) := by
    apply List.IsPrefix.map
    have h : (P.steps.take j).take i = P.steps.take i := by rw [List.take_take,Nat.min_eq_left hij]
    exact h ▸ List.take_prefix i (P.steps.take j)
  obtain ⟨suffix,hEq⟩ := hp
  rw [← hEq,List.sum_append]
  exact Nat.le_add_right ..

theorem replyPrefix_succ (P : Prover) (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s) :
    replyPrefix P (i+1) = replyPrefix P i+s.outW.length := by
  obtain ⟨hs,heq⟩ := List.getElem?_eq_some_iff.mp hi
  unfold replyPrefix
  rw [List.take_succ_eq_append_getElem hs,heq,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

/-- All original reply slots fit in the size of the bounded prover. -/
theorem replyPrefix_le_size (P : Prover) (i : ℕ) : replyPrefix P i ≤ P.size := by
  have hMon : replyPrefix P i ≤ replyPrefix P P.steps.length := by
    have hp : (P.steps.take i).map (fun s => s.outW.length) <+: P.steps.map (fun s => s.outW.length) := by
      apply List.IsPrefix.map
      exact List.take_prefix ..
    obtain ⟨suffix,hEq⟩ := hp
    unfold replyPrefix
    rw [List.take_length,← hEq,List.sum_append]
    exact Nat.le_add_right ..
  apply hMon.trans
  unfold replyPrefix Prover.size
  rw [List.take_length]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  induction P.steps with
  | nil => simp
  | cons s steps ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Space before any changing stack machine work includes only the
private initial label/Bell record and the ordered copied report banks. -/
def recordWidth (P : Prover) (header : ℕ) : ℕ := header + replyPrefix P P.steps.length

def tapeWidth (P : Prover) (header block : ℕ) : ℕ := recordWidth P header + (P.steps.length+1)*block

/-- Read-only report addresses start after the fixed header. -/
def reportTape (P : Prover) (header : ℕ) : AdaptiveRawTape P (recordWidth P header) where
  dst := fun i s hi => ⟨fun j => ⟨header+replyPrefix P i+j.val, by
      have hEnd : i+1 ≤ P.steps.length := (List.getElem?_eq_some_iff.mp hi).choose
      have hMon := replyPrefix_mono P hEnd
      rw [replyPrefix_succ P i s hi] at hMon
      unfold recordWidth
      omega⟩,fun j k eq => Fin.ext (by
      have he := congrArg Fin.val eq
      change header+replyPrefix P i+j.val = header+replyPrefix P i+k.val at he
      omega)⟩
  apart := by
    intro i j s t hi hj hDiff a b eq
    have he := congrArg Fin.val eq
    change header+replyPrefix P i+a.val = header+replyPrefix P j+b.val at he
    rcases Nat.lt_or_gt_of_ne hDiff with h | h
    · have hp := replyPrefix_mono P h
      rw [replyPrefix_succ P i s hi] at hp
      omega
    · have hp := replyPrefix_mono P h
      rw [replyPrefix_succ P j t hj] at hp
      omega

/-- Lift the record panel without changing the layout of its raw slots. -/
def liftTape {P : Prover} {n m : ℕ} (source : Fin n ↪ Fin m) (D : AdaptiveRawTape P n) : AdaptiveRawTape P m where
  dst i s hi := (D.dst i s hi).trans source
  apart i j s t hi hj hn p q he := D.apart i j s t hi hj hn p q (source.injective he)

/-- The immutable header and protected old reports occupy the first
interval. Further bounded-machine work sits strictly beyond it. -/
def recordSource (P : Prover) (header block : ℕ) : Fin (recordWidth P header) ↪ Fin (tapeWidth P header block) :=
  Fin.castLEEmb (Nat.le_add_right ..)

def fullReportTape (P : Prover) (header block : ℕ) : AdaptiveRawTape P (tapeWidth P header block) :=
  liftTape (recordSource P header block) (reportTape P header)

/-- One uniform block per present round, plus a terminal work block.
Omitted rounds need no working cells, even if the clock keeps advancing. -/
def stageBase (P : Prover) (header block i : ℕ) : ℕ :=
  recordWidth P header+(min i P.steps.length)*block

private theorem stageBase_ge_records (P : Prover) (header block i : ℕ) :
    recordWidth P header ≤ stageBase P header block i := Nat.le_add_right ..

def stageSlot (P : Prover) (header block i : ℕ) : Fin block ↪ Fin (tapeWidth P header block) where
  toFun j := ⟨stageBase P header block i+j.val,by
    have hMul := Nat.mul_le_mul_right block (Nat.min_le_right i P.steps.length)
    unfold stageBase tapeWidth
    rw [Nat.add_mul,one_mul]
    omega⟩
  inj' j k he := Fin.ext (by
    have hb := congrArg Fin.val he
    change stageBase P header block i+j.val=stageBase P header block i+k.val at hb
    omega)

/-- Each classical machine reads the protected record panel and writes
only its work interval within its own chronological block. -/
def stageLayout (P : Prover) (header work scratch i : ℕ) :
    ProgramLayout (tapeWidth P header (work+scratch)) (recordWidth P header) work where
  source := recordSource P header (work+scratch)
  work := (Fin.castAddEmb scratch).trans (stageSlot P header (work+scratch) i)
  disjoint := by
    intro j p h
    have he := congrArg Fin.val h
    change j.val = stageBase P header (work+scratch) i+p.val at he
    have hBase := stageBase_ge_records P header (work+scratch) i
    omega

def stageScratch (P : Prover) (header work scratch i slots : ℕ) (h : slots+4 ≤ scratch) :
    Fin (slots+4) ↪ Fin (tapeWidth P header (work+scratch)) :=
  ((Fin.castLEEmb h).trans (Fin.natAddEmb work)).trans (stageSlot P header (work+scratch) i)

/-- The next raw record and all later records and work blocks must still
be clean. Past work may retain a reversible machine's local history. -/
def blank (P : Prover) (header block i : ℕ) : Set (Fin (tapeWidth P header block)) :=
  {p | (header+replyPrefix P i ≤ p.val ∧ p.val < recordWidth P header) ∨ stageBase P header block i ≤ p.val}

theorem stageWork_blank (P : Prover) (header work scratch i : ℕ) (j : Fin work) :
    (stageLayout P header work scratch i).work j ∈ blank P header (work+scratch) i :=
  Or.inr (Nat.le_add_right ..)

theorem stageScratch_blank (P : Prover) (header work scratch i slots : ℕ) (h : slots+4 ≤ scratch) (j : Fin (slots+4)) :
    stageScratch P header work scratch i slots h j ∈ blank P header (work+scratch) i :=
  Or.inr (Nat.le_add_right ..)

theorem stageScratch_off_work (P : Prover) (header work scratch i slots : ℕ) (h : slots+4 ≤ scratch)
    (j : Fin (slots+4)) : stageScratch P header work scratch i slots h j ∉ Set.range (stageLayout P header work scratch i).work := by
  rintro ⟨k,hk⟩
  have hEq := congrArg Fin.val hk
  change stageBase P header (work+scratch) i+k.val = stageBase P header (work+scratch) i+(work+j.val) at hEq
  omega

theorem dst_lt_records (P : Prover) (header block i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (j : Fin s.outW.length) : ((fullReportTape P header block).dst i s hi j).val < recordWidth P header :=
  ((reportTape P header).dst i s hi j).isLt

theorem dst_off_work (P : Prover) (header work scratch i j : ℕ) (s : RoundStep P.n) (hj : P.steps[j]? = some s)
    (p : Fin s.outW.length) : (fullReportTape P header (work+scratch)).dst j s hj p ∉ Set.range (stageLayout P header work scratch i).work := by
  rintro ⟨q,hq⟩
  have he := congrArg Fin.val hq
  change stageBase P header (work+scratch) i+q.val = _ at he
  have hLt := dst_lt_records P header (work+scratch) j s hj p
  have hGe := stageBase_ge_records P header (work+scratch) i
  omega

theorem dst_blank (P : Prover) (header block i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (p : Fin s.outW.length) : (fullReportTape P header block).dst i s hi p ∈ blank P header block i :=
  Or.inl ⟨Nat.le_add_right ..,dst_lt_records P header block i s hi p⟩

theorem blank_future (P : Prover) (header work scratch i j : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (hij : i < j) (p : Fin (tapeWidth P header (work+scratch))) (hp : p ∈ blank P header (work+scratch) j) :
    p ∉ Set.range (stageLayout P header work scratch i).work ∧
    p ∉ Set.range ((fullReportTape P header (work+scratch)).dst i s hi) := by
  let B := work+scratch
  have hi' : i < P.steps.length := (List.getElem?_eq_some_iff.mp hi).choose
  have hBase : stageBase P header B i+B ≤ stageBase P header B j := by
    have hMono := Nat.mul_le_mul_right B (Nat.le_min.mpr ⟨show i+1 ≤ j from hij,show i+1 ≤ P.steps.length from hi'⟩)
    unfold stageBase
    rw [Nat.min_eq_left hi'.le]
    rw [Nat.add_mul,one_mul] at hMono
    omega
  have hRecord := replyPrefix_mono P (show i+1 ≤ j from hij)
  rw [replyPrefix_succ P i s hi] at hRecord
  have hBound := stageBase_ge_records P header B j
  constructor
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change stageBase P header B i+q.val = _ at he
    have hRecordBase := stageBase_ge_records P header B i
    rcases hp with ⟨_,bp⟩ | bp
    · omega
    · change stageBase P header B j ≤ p.val at bp
      have hqB : q.val < B := Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right ..)
      omega
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change header+replyPrefix P i+q.val = _ at he
    have hRecordEnd := dst_lt_records P header B i s hi q
    have hp' : (fullReportTape P header B).dst i s hi q = p := hq
    rw [hp'] at hRecordEnd
    rcases hp with ⟨bp,_⟩ | bp
    · omega
    · change stageBase P header B j ≤ p.val at bp
      omega

/-- The protected header is outside every stage work box and raw reply
bank. The verifier's secret source key never needs a header slot. -/
theorem header_off_stage (P : Prover) (header work scratch i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (p : Fin (tapeWidth P header (work+scratch))) (hp : p.val < header) :
    p ∉ Set.range (stageLayout P header work scratch i).work ∧
    p ∉ Set.range ((fullReportTape P header (work+scratch)).dst i s hi) := by
  have h1 : header ≤ recordWidth P header := Nat.le_add_right ..
  have h2 := stageBase_ge_records P header (work+scratch) i
  constructor
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change stageBase P header (work+scratch) i+q.val = _ at he
    omega
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change header+replyPrefix P i+q.val = _ at he
    omega

/-- The native terminal controller uses the final allocated work block,
including when some trailing original prover rounds were omitted. -/
def terminalLayout (P : Prover) (header block work : ℕ) (h : work ≤ block) :
    ProgramLayout (tapeWidth P header block) (recordWidth P header) work where
  source := recordSource P header block
  work := (Fin.castLEEmb h).trans (stageSlot P header block P.steps.length)
  disjoint := by
    intro i j he
    have hEq := congrArg Fin.val he
    change i.val = stageBase P header block P.steps.length+j.val at hEq
    have hGe := stageBase_ge_records P header block P.steps.length
    omega

theorem terminalWork_blank (P : Prover) (header block work rounds : ℕ) (h : work ≤ block)
    (hRounds : P.steps.length ≤ rounds) (j : Fin work) :
    (terminalLayout P header block work h).work j ∈ blank P header block rounds := by
  apply Or.inr
  change stageBase P header block rounds ≤ stageBase P header block P.steps.length+j.val
  unfold stageBase
  rw [Nat.min_eq_right hRounds,min_self]
  exact Nat.le_add_right ..

theorem terminalWork_off_records (P : Prover) (header block work : ℕ) (h : work ≤ block)
    (p : Fin (tapeWidth P header block)) (hp : p.val < recordWidth P header) :
    p ∉ Set.range (terminalLayout P header block work h).work := by
  rintro ⟨j,hj⟩
  have he := congrArg Fin.val hj
  change stageBase P header block P.steps.length+j.val = p.val at he
  have hGe := stageBase_ge_records P header block P.steps.length
  omega

end AdaptiveArena
end QSampVerif.NativeFixedTranscript
