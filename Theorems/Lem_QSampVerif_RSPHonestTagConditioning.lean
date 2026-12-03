import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit
import Theorems.Lem_QSampVerif_RSPHonestTagSelection
import Theorems.Lem_QSampVerif_RSPHonestTagSlices

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

noncomputable section

variable {r : ℕ} (d : HonestRSPSchedule r)
variable {S : QFHEScheme} {κ L bits : ℕ}

abbrev HonestRSPSchedule.AttemptDraw (S : QFHEScheme) (κ L : ℕ) :=
  RSPAttemptCipherCoins S κ L × d.AttemptOutcome

def HonestRSPSchedule.attemptDrawTape
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) : Str :=
  List.ofFn ((rspCoinTapeSections S κ L bits d.attempts).symm (setup, fun i => (a i).1))

def HonestRSPSchedule.attemptDrawCoins
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) :
    ℕ → RSPAttemptCoins S κ L bits :=
  fun i => rspAttemptCoinsAt S κ L bits i (d.attemptDrawTape (L := L) setup a)

def HonestRSPSchedule.attemptDrawReplies (a : Fin d.attempts → d.AttemptDraw S κ L) : ℕ → Str × Str :=
  fun i => (rawAttemptReplies d (fun j => (a j).2)).getD i ([], [])

theorem HonestRSPSchedule.attemptDrawCoins_at
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (i : Fin d.attempts) :
    d.attemptDrawCoins (L := L) setup a i.val = rspAttemptCoinsFromSections (setup i) (a i).1 := by
  let e := rspCoinTapeSections S κ L bits d.attempts
  let fields := (setup, fun i => (a i).1)
  have h := rspCoinTapeSections_parse S κ L bits d.attempts (e.symm fields) i
  change rspAttemptCoinsFromSections ((e (e.symm fields)).1 i) ((e (e.symm fields)).2 i) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem HonestRSPSchedule.attemptDrawReplies_at (a : Fin d.attempts → d.AttemptDraw S κ L) (i : Fin d.attempts) :
    d.attemptDrawReplies a i.val = (List.ofFn (a i).2.1, List.ofFn (a i).2.2) :=
  rawAttemptReplies_get d (fun j => (a j).2) i

def HonestRSPSchedule.attemptSetupChoice (C₀ depth K : ℕ) (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (i : ℕ) : Bool :=
  if hi : i < d.attempts then rspChoosePreparation C₀ K depth (setup ⟨i, hi⟩).1.1.1 else false

theorem HonestRSPSchedule.attemptDrawChoice_at (C₀ depth K : ℕ)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (i : Fin d.attempts) :
    rspIndexedChoice C₀ K depth (d.attemptDrawCoins (L := L) setup a) i.val =
      d.attemptSetupChoice C₀ depth K setup i.val := by
  unfold rspIndexedChoice HonestRSPSchedule.attemptSetupChoice
  rw [d.attemptDrawCoins_at setup a i, dif_pos i.isLt]
  rfl

/-- A fixed setup fixes every retained address. This remains true when all
cryptographic tapes and physical reports are resampled. -/
theorem HonestRSPSchedule.attemptDrawKeptIndices_eq (C₀ depth K : ℕ)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) :
    rspKeptIndices (rspIndexedChoice C₀ K depth (d.attemptDrawCoins (L := L) setup a)) K d.attempts =
      rspKeptIndices (d.attemptSetupChoice C₀ depth K setup) K d.attempts := by
  apply rspKeptIndices_congr
  intro i hi
  exact d.attemptDrawChoice_at C₀ depth K setup a ⟨i, hi⟩

/-- The actual source query depends on the fixed setup and its earlier
retention decisions alone. -/
theorem HonestRSPSchedule.attemptDrawRequest_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (a b : Fin d.attempts → d.AttemptDraw S κ L) (i : Fin d.attempts) :
    rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup a) i.val =
      rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup b) i.val := by
  let choose := rspIndexedChoice C₀ modes.length depth (d.attemptDrawCoins (L := L) setup a)
  let other := rspIndexedChoice C₀ modes.length depth (d.attemptDrawCoins (L := L) setup b)
  have hChoice (j : ℕ) (hj : j < i.val) : choose j = other j :=
    (d.attemptDrawChoice_at C₀ depth modes.length setup a ⟨j, hj.trans i.isLt⟩).trans
      (d.attemptDrawChoice_at C₀ depth modes.length setup b ⟨j, hj.trans i.isLt⟩).symm
  have hCount : rspKeptIndices choose modes.length i.val = rspKeptIndices other modes.length i.val :=
    rspKeptIndices_congr choose other modes.length i.val hChoice
  change rspAttemptRequestAtCount C₀ depth modes (rspKeptIndices choose modes.length i.val).length
    (d.attemptDrawCoins (L := L) setup a i.val) =
      rspAttemptRequestAtCount C₀ depth modes (rspKeptIndices other modes.length i.val).length
        (d.attemptDrawCoins (L := L) setup b i.val)
  rw [hCount, d.attemptDrawCoins_at setup a i, d.attemptDrawCoins_at setup b i]
  rfl

def HonestRSPSchedule.attemptDrawState (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (i : Fin d.attempts) : QState d.attempt.n :=
  d.attemptState (rspIndexedMessage S κ L bits C₀ depth modes (d.attemptDrawTape (L := L) setup a))
    (fun j => (a j).2) i (zeroState d.attempt.n)

/-- The actual attempt state uses only that attempt's chosen cryptographic
coins and report. Other kept or test outcomes may be varied arbitrarily. -/
theorem HonestRSPSchedule.attemptDrawState_eq (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (a b : Fin d.attempts → d.AttemptDraw S κ L) (i : Fin d.attempts) (h : a i = b i) :
    d.attemptDrawState (L := L) C₀ depth modes setup a i = d.attemptDrawState (L := L) C₀ depth modes setup b i := by
  let req := rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup a) i.val
  let other := rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup b) i.val
  have hReq : req = other := d.attemptDrawRequest_eq C₀ depth modes setup a b i
  have hCoins : d.attemptDrawCoins (L := L) setup a i.val = d.attemptDrawCoins (L := L) setup b i.val := by
    rw [d.attemptDrawCoins_at setup a i, d.attemptDrawCoins_at setup b i, h]
  let msg (x : Fin d.attempts → d.AttemptDraw S κ L) :=
    rspIndexedMessage S κ L bits C₀ depth modes (d.attemptDrawTape (L := L) setup x)
  have hEven (x : Fin d.attempts → d.AttemptDraw S κ L) : msg x (2 * i.val) =
      rspAttemptFirstPacket (rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup x) i.val)
        (d.attemptDrawCoins (L := L) setup x i.val) := by
    have hMod : (2 * i.val) % 2 = 0 := by omega
    have hDiv : (2 * i.val) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, if_true]
    rfl
  have hOdd (x : Fin d.attempts → d.AttemptDraw S κ L) : msg x (2 * i.val + 1) =
      (rspIndexedRequest C₀ depth modes (d.attemptDrawCoins (L := L) setup x) i.val).secondMessage := by
    have hMod : (2 * i.val + 1) % 2 = 1 := by omega
    have hDiv : (2 * i.val + 1) / 2 = i.val := by omega
    simp only [msg, rspIndexedMessage, hMod, hDiv, one_ne_zero, if_false]
    rfl
  change d.attemptState (msg a) (fun j => (a j).2) i (zeroState d.attempt.n) =
    d.attemptState (msg b) (fun j => (b j).2) i (zeroState d.attempt.n)
  unfold HonestRSPSchedule.attemptState
  rw [hEven, hEven, hOdd, hOdd, show rspIndexedRequest C₀ depth modes
    (d.attemptDrawCoins (L := L) setup a) i.val = _ from hReq, hCoins]
  exact congrArg (fun x : d.AttemptDraw S κ L => response (some (d.localStep 1)) other.secondMessage
    (response (some (d.localStep 0)) (rspAttemptFirstPacket other (d.attemptDrawCoins (L := L) setup b i.val))
      (zeroState d.attempt.n) x.2.1) x.2.2) h

def HonestRSPSchedule.attemptDrawLog (C₀ depth : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) : RSPAttemptLog :=
  rspIndexedLog decode C₀ depth modes (d.attemptDrawCoins (L := L) setup a) (d.attemptDrawReplies a) d.attempts

theorem HonestRSPSchedule.attemptDrawLog_retained_length (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L) :
    (d.attemptDrawLog (L := L) C₀ depth modes decode setup a).retained.length =
      (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length := by
  simp only [HonestRSPSchedule.attemptDrawLog, rspIndexedLog, List.length_reverse, List.length_map]
  exact congrArg List.length (d.attemptDrawKeptIndices_eq C₀ depth modes.length setup a)

section Retained

variable [NeZero r]

/-- The public order of kept banks after fixing the independent setup fields. -/
def HonestRSPSchedule.setupKept (C₀ depth K : ℕ) (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth K setup) K d.attempts).length) :
    RSPTagVertex r ↪ Fin d.attempts where
  toFun v :=
    let i := rspTagVertexOrder r v
    let choice := d.attemptSetupChoice C₀ depth K setup
    let rows := rspKeptIndices choice K d.attempts
    have hi := i.isLt.trans_le hKeep
    ⟨rows[i.val]'hi, (rspKeptIndices_rank choice K d.attempts i.val hi).1⟩
  inj' v w h := by
    let i := rspTagVertexOrder r v
    let j := rspTagVertexOrder r w
    let choice := d.attemptSetupChoice C₀ depth K setup
    let rows := rspKeptIndices choice K d.attempts
    have hi := i.isLt.trans_le hKeep
    have hj := j.isLt.trans_le hKeep
    have he : rows[i.val]'hi = rows[j.val]'hj := congrArg Fin.val h
    have hn : rows.Nodup := ((List.nodup_range).filter choice).take
    have hFin := (List.nodup_iff_injective_get.mp hn) (show rows.get ⟨i.val, hi⟩ = rows.get ⟨j.val, hj⟩ from he)
    have hVals := congrArg (fun u : Fin rows.length => u.val) hFin
    exact (rspTagVertexOrder r).injective (Fin.ext hVals)

theorem HonestRSPSchedule.setupKept_isPrep (C₀ depth K : ℕ) (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth K setup) K d.attempts).length)
    (v : RSPTagVertex r) :
    d.attemptSetupChoice C₀ depth K setup (d.setupKept C₀ depth K setup hKeep v).val = true :=
  (rspKeptIndices_rank _ _ _ (rspTagVertexOrder r v).val ((rspTagVertexOrder r v).isLt.trans_le hKeep)).2.1

theorem HonestRSPSchedule.attemptDrawTagChosen_eq_setup (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length) :
    let log := d.attemptDrawLog (L := L) C₀ depth modes decode setup a
    let hl := rspIndexedLog_retained_banks C₀ depth modes decode (d.attemptDrawCoins (L := L) setup a)
      (d.attemptDrawReplies a) d.attempts
    let hLen := d.attemptDrawLog_retained_length C₀ depth modes decode setup a
    rspTagChosenAttempts r log (hLen.symm ▸ hKeep) hl.1 hl.2 = d.setupKept C₀ depth modes.length setup hKeep := by
  let log := d.attemptDrawLog (L := L) C₀ depth modes decode setup a
  have hLen := d.attemptDrawLog_retained_length C₀ depth modes decode setup a
  have hLog : r * r ≤ log.retained.length := hLen.symm ▸ hKeep
  dsimp only
  apply Function.Embedding.ext
  intro v
  apply Fin.ext
  let i := rspTagVertexOrder r v
  let rows := rspKeptIndices (rspIndexedChoice C₀ modes.length depth (d.attemptDrawCoins (L := L) setup a)) modes.length d.attempts
  let fixed := rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts
  have hi : i.val < rows.length := i.isLt.trans_le
    (by simpa only [log, HonestRSPSchedule.attemptDrawLog, rspIndexedLog, List.length_reverse, List.length_map] using hLog)
  have hj : i.val < fixed.length := i.isLt.trans_le hKeep
  change (keptAtTagVertex r log hLog v).attempt = fixed[i.val]'hj
  have hRow := congrArg RSPRetainedPreparation.attempt (rspIndexedLog_keptRow C₀ depth modes decode
    (d.attemptDrawCoins (L := L) setup a) (d.attemptDrawReplies a) d.attempts hLog v).2
  change (keptAtTagVertex r log hLog v).attempt = rows[i.val]'hi at hRow
  rw [hRow]
  have hRows : rows = fixed := d.attemptDrawKeptIndices_eq C₀ depth modes.length setup a
  let x : {l : List ℕ // i.val < l.length} := ⟨rows, hi⟩
  let y : {l : List ℕ // i.val < l.length} := ⟨fixed, hj⟩
  exact congrArg (fun t : {l : List ℕ // i.val < l.length} => t.val[i.val]'t.2) (show x = y from Subtype.ext hRows)

/-- The basis pattern at a retained vertex is determined by the chronological
rank and the two preparation fields of its setup block. -/
def HonestRSPSchedule.setupKeptAxes (C₀ depth : ℕ) (modes : List RSPComputationMode)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (v : RSPTagVertex r) : Fin 9 → Axis :=
  let p := setup (d.setupKept C₀ depth modes.length setup hKeep v)
  rspPreparationAxes (modes.getD (rspTagVertexOrder r v).val .computational)
    (bitsEquivFin 2 p.2) (sampleRSPTagAxes bits p.1.2)

/-- The replayed kept row is the preparation request determined by setup and
the exact native decrypted first response of that attempt. -/
theorem HonestRSPSchedule.attemptDrawKeptRow_eq_setup (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits) (a : Fin d.attempts → d.AttemptDraw S κ L)
    (hKeep : r * r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length d.attempts).length)
    (v : RSPTagVertex r) :
    let log := d.attemptDrawLog C₀ depth modes decode setup a
    let hLen := d.attemptDrawLog_retained_length C₀ depth modes decode setup a
    let attempt := d.setupKept C₀ depth modes.length setup hKeep v
    let axes := d.setupKeptAxes C₀ depth modes setup hKeep v
    let seed : RSPAttemptCoins S κ L bits := rspAttemptCoinsFromSections (setup attempt) (a attempt).1
    let lab := rspAttemptDecode decode (.prepare axes) seed (List.ofFn (a attempt).2.1)
    rspIndexedRequest C₀ depth modes (d.attemptDrawCoins setup a) attempt.val = .prepare axes ∧
      keptAtTagVertex r log (hLen.symm ▸ hKeep) v = ⟨attempt.val, axes, fun j => lab.getD j.val false⟩ := by
  let log := d.attemptDrawLog C₀ depth modes decode setup a
  let coins := d.attemptDrawCoins setup a
  let replies := d.attemptDrawReplies a
  let keep := d.setupKept C₀ depth modes.length setup hKeep
  let axes := d.setupKeptAxes C₀ depth modes setup hKeep v
  have hKeepLog : r * r ≤ log.retained.length :=
    (d.attemptDrawLog_retained_length C₀ depth modes decode setup a).symm ▸ hKeep
  have hRow := rspIndexedLog_keptRow C₀ depth modes decode coins replies d.attempts hKeepLog v
  dsimp only at hRow
  have hChoose := d.attemptDrawTagChosen_eq_setup C₀ depth modes decode setup a hKeep
  dsimp only at hChoose
  have hVal : (keptAtTagVertex r log hKeepLog v).attempt = (keep v).val :=
    congrArg (fun e : RSPTagVertex r ↪ Fin d.attempts => (e v).val) hChoose
  have hLeft := hRow.1
  have hRight := hRow.2
  have hAttempt := (congrArg RSPRetainedPreparation.attempt hRight).symm.trans hVal
  dsimp only at hAttempt
  simp only [hAttempt] at hLeft hRight
  rw [show coins (keep v).val = _ from d.attemptDrawCoins_at setup a (keep v)] at hLeft hRight
  rw [show replies (keep v).val = _ from d.attemptDrawReplies_at a (keep v)] at hRight
  exact ⟨hLeft, hRight⟩

end Retained

/-- With setup held fixed, the checks depend only on actual test draws. -/
theorem HonestRSPSchedule.attemptDrawChecks_congr (C₀ depth : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (setup : Fin d.attempts → RSPAttemptSetupCoins bits)
    (a b : Fin d.attempts → d.AttemptDraw S κ L)
    (hTests : ∀ i : Fin d.attempts, d.attemptSetupChoice C₀ depth modes.length setup i.val = false → a i = b i)
    (hCal : 0 < rspCalibrationNumerator C₀ modes.length depth) :
    rspAttemptChecks C₀ depth modes.length (d.attemptDrawLog (L := L) C₀ depth modes decode setup a) =
      rspAttemptChecks C₀ depth modes.length (d.attemptDrawLog (L := L) C₀ depth modes decode setup b) := by
  refine rspIndexedChecks_eq_of_tests C₀ depth modes decode
    (d.attemptDrawCoins (L := L) setup a) (d.attemptDrawCoins (L := L) setup b)
    (d.attemptDrawReplies a) (d.attemptDrawReplies b) d.attempts ?_ ?_ hCal
  · intro i hi
    exact (d.attemptDrawChoice_at (L := L) C₀ depth modes.length setup a ⟨i, hi⟩).trans
      (d.attemptDrawChoice_at (L := L) C₀ depth modes.length setup b ⟨i, hi⟩).symm
  · intro i hi h
    let j : Fin d.attempts := ⟨i, hi⟩
    have hCoin := (d.attemptDrawChoice_at (L := L) C₀ depth modes.length setup a j).symm.trans h
    have hDraw := hTests j hCoin
    refine ⟨?_, ?_⟩
    · exact (d.attemptDrawCoins_at (L := L) setup a j).trans
        ((congrArg (fun x : d.AttemptDraw S κ L => rspAttemptCoinsFromSections (setup j) x.1) hDraw).trans
          (d.attemptDrawCoins_at (L := L) setup b j).symm)
    · exact (d.attemptDrawReplies_at a j).trans
        ((congrArg (fun x : d.AttemptDraw S κ L => (List.ofFn x.2.1, List.ofFn x.2.2)) hDraw).trans
          (d.attemptDrawReplies_at b j).symm)

end

end QSampVerif.HNTest.NativeMeasurement
