import Theorems.Lem_QSampVerif_NativeAdaptiveRecordedPath
import Theorems.Lem_QSampVerif_RSPRetainedHandoff

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open NativeRoundSerializer
open scoped Matrix Classical

noncomputable section

private def recordOperator {n : ℕ} (r : RoundRecord n) : Matrix (Qubits n) (Qubits n) ℂ :=
  match r.1 with
  | none => 1
  | some step => reportRows (step.responseMatrix r.2.1) (fun x => decide (step.outW.map x = r.2.2))

private theorem recordOperator_mulVec {n : ℕ} (r : RoundRecord n) (ψ : QState n) :
    recordOperator r *ᵥ ψ = replayRecord ψ r := by
  obtain ⟨s,msg,raw⟩ := r
  cases s with
  | none => exact Matrix.one_mulVec ψ
  | some step =>
    funext x
    change (reportRows (step.responseMatrix msg) (fun y => decide (step.outW.map y = raw)) *ᵥ ψ) x = _
    rw [reportRows_mulVec]
    simp only [decide_eq_true_eq,step.responseMatrix_mulVec,replayRecord,rawResponse]

/-- A fixed raw report path acts by its chronological operator product. -/
def recordedPathOperator {n : ℕ} : List (RoundRecord n) → Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | r :: rest => recordedPathOperator rest * recordOperator r

theorem recordedPathOperator_mulVec {n : ℕ} (records : List (RoundRecord n)) (ψ : QState n) :
    recordedPathOperator records *ᵥ ψ = records.foldl replayRecord ψ := by
  induction records generalizing ψ with
  | nil => exact Matrix.one_mulVec ψ
  | cons record rest ih =>
    rw [recordedPathOperator,← Matrix.mulVec_mulVec,recordOperator_mulVec,List.foldl_cons,ih]

/-- The original compact copy record acts linearly on the incoming active
data density, preserving the spectator trace and each original report. -/
theorem referenceMarginal_replayRecords {n m : ℕ} (e : Fin n ↪ Fin m) (records : List (RoundRecord n))
    (ψ : QState m) :
    let post := (records.map (remapRecord e)).foldl replayRecord ψ
    let K := recordedPathOperator records
    referenceMarginal e (Matrix.vecMulVec post (star post)) =
      K * referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) * Kᴴ := by
  intro post K
  let chart := wireSubsetBasisEquiv e
  let fiber (φ : QState m) (s : {j : Fin m // j ∉ Set.range e} → Bool) : QState n := fun x => φ (chart.symm (x,s))
  have hDecompose (φ : QState m) : referenceMarginal e (Matrix.vecMulVec φ (star φ)) =
      ∑ s, Matrix.vecMulVec (fiber φ s) (star (fiber φ s)) := by
    ext x y
    simp only [referenceMarginal,Matrix.of_apply,Matrix.vecMulVec_apply,Matrix.sum_apply,Pi.star_apply,fiber,chart]
  have hPost (s : {j : Fin m // j ∉ Set.range e} → Bool) : fiber post s = K *ᵥ fiber ψ s := by
    rw [recordedPathOperator_mulVec]
    exact replayRecords_remap_fiber e records ψ s
  rw [hDecompose,hDecompose,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [hPost,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

abbrev placedTail {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m)) : Prover :=
  ⟨m,front ++ (remapProver P e).steps⟩

private theorem placedTail_step {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m)) (i : ℕ) :
    (placedTail P e front).steps[front.length+i]? = P.steps[i]?.map (remapStep e) := by
  change (front ++ P.steps.map (remapStep e))[front.length+i]? = _
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.getElem?_map]

private def remapOutcome {n m : ℕ} (e : Fin n ↪ Fin m) (s : Option (RoundStep n)) :
    Outcome s ≃ Outcome (s.map (remapStep e)) :=
  match s with
  | none => Equiv.refl Unit
  | some s => outcomeRemap e s

private theorem remapOutcome_reply {n m : ℕ} (e : Fin n ↪ Fin m) (s : Option (RoundStep n)) (a : Outcome s) :
    reply (s.map (remapStep e)) (remapOutcome e s a) = reply s a := by
  cases s with
  | none => rfl
  | some s => exact outcomeRemap_word e s a

/-- Reindex a compact native path into the literal placed path following a
fixed prefix. The raw reports use their original readout order. -/
def placedTailPath {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m)) :
    (i k : ℕ) → Path P i k ≃ Path (placedTail P e front) (front.length+i) k
  | _,0 => Equiv.refl Unit
  | i,k+1 =>
    (remapOutcome e P.steps[i]?).trans (Equiv.cast (congrArg Outcome (placedTail_step P e front i).symm)) |>.prodCongr
      (placedTailPath P e front (i+1) k |>.trans (Equiv.cast (congrArg (fun n => Path (placedTail P e front) n k)
        (Nat.add_assoc front.length i 1).symm)))

theorem placedTailPath_records {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m))
    (next : Transcript → Str) (i k : ℕ) (a : Path P i k) (tr : Transcript) :
    adaptiveRecords (placedTail P e front) next (front.length+i) k (placedTailPath P e front i k a) tr =
      (adaptiveRecords P next i k a tr).map (remapRecord e) := by
  induction k generalizing i tr with
  | zero => rfl
  | succ k ih =>
    obtain ⟨first,rest⟩ := a
    let s := P.steps[i]?
    let q := placedTail P e front
    let h := placedTail_step P e front i
    have hWord : reply q.steps[front.length+i]? (Equiv.cast (congrArg Outcome h.symm) (remapOutcome e s first)) = reply s first := by
      have hCast {a b : Option (RoundStep m)} (he : a = b) (x : Outcome b) :
          reply a (Equiv.cast (congrArg Outcome he.symm) x) = reply b x := by cases he; rfl
      exact (hCast h (remapOutcome e s first)).trans (remapOutcome_reply e s first)
    have hTail (u v : ℕ) (he : u = v) (b : Path q u k) (p : Transcript) :
        adaptiveRecords q next v k (Equiv.cast (congrArg (fun n => Path q n k) he) b) p =
          adaptiveRecords q next u k b p := by cases he; rfl
    let first' := Equiv.cast (congrArg Outcome h.symm) (remapOutcome e s first)
    let rest' := Equiv.cast (congrArg (fun n => Path q n k) (Nat.add_assoc front.length i 1).symm)
      (placedTailPath P e front (i+1) k rest)
    change (q.steps[front.length+i]?,(next tr,reply q.steps[front.length+i]? first')) ::
      adaptiveRecords q next (front.length+i+1) k rest' (tr++[(next tr,reply q.steps[front.length+i]? first')]) =
      (s.map (remapStep e),(next tr,reply s first)) ::
        (adaptiveRecords P next (i+1) k rest (tr++[(next tr,reply s first)])).map (remapRecord e)
    rw [show reply q.steps[front.length+i]? first' = reply s first from hWord]
    dsimp only [rest']
    rw [hTail _ _ (Nat.add_assoc front.length i 1).symm,ih,h]

/-- The physical path following an earlier native prefix induces exactly
the compact copied-path density update. The proof uses the actual replies
at each copied round and leaves all earlier state coordinates as spectators. -/
theorem referenceMarginal_placedTailPath {m : ℕ} (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m))
    (next : Transcript → Str) (i k : ℕ) (a : Path P i k) (tr : Transcript) (ψ : QState m) :
    let physical := adaptivePath (placedTail P e front) next (front.length+i) k (placedTailPath P e front i k a) tr ψ
    let K := recordedPathOperator (adaptiveRecords P next i k a tr)
    referenceMarginal e (Matrix.vecMulVec physical.2 (star physical.2)) =
      K * referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) * Kᴴ := by
  rw [adaptivePath_eq_replay,placedTailPath_records]
  exact referenceMarginal_replayRecords e (adaptiveRecords P next i k a tr) ψ

end

end QSampVerif.HNTest.NativeMeasurement
