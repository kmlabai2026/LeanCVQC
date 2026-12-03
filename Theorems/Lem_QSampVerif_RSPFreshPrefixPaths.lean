import Theorems.Lem_QSampVerif_RSPHonestTagPaths
import Theorems.Lem_QSampVerif_RSPMBQCRoutedBranchTransfer

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement NativeRoundSerializer
open scoped Classical

noncomputable section

/-- Expand the literal initial attempt paths on the original core even
when the actual prover has a fresh suffix and a later continuation.
The branch carries the same raw transcript and original state lifted
into the larger prover's workspace. -/
theorem runFrom_prefix_paths_appendZero (P : Prover) (scratch : ℕ)
    (steps : List (RoundStep (P.n+scratch)))
    (next : Transcript → Str) (accept : Transcript → Bool) (message : ℕ → Str) (cutoff : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (hProgram : ∀ j < cutoff,
      steps[j]? = P.steps[j]?.map (remapStep (Fin.castLEEmb (Nat.le_add_right P.n scratch))))
    (i k remaining : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i+k ≤ cutoff) (ψ : QState P.n) :
    let Q : Prover := ⟨P.n+scratch,steps⟩
    let lift (u : QState P.n) : QState Q.n := appendZeroState u scratch
    runFrom (party next accept) Q (some [true]) i (k+remaining) tr (lift ψ) =
      ∑ a : Path P i k, runFrom (party next accept) Q (some [true]) (i+k) remaining
        (tr ++ pathTranscript P message i k a) (lift (pathState P message i k a ψ)) := by
  intro Q lift
  let e := Fin.castLEEmb (Nat.le_add_right P.n scratch)
  have hLift (s : RoundStep P.n) (msg : Str) (a : Qubits s.outW.length) (u : QState P.n) :
      response (some (remapStep e s)) msg (lift u) (outcomeRemap e s a) = lift (response (some s) msg u a) :=
    remapStep_reply_appendZero scratch s msg a u
  induction k generalizing i tr ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (party next accept) Q (some [true]) (i+0) remaining (tr ++ []) (lift ψ)
    simp
  | succ k ih =>
    have hNext : next tr = message i := (hFixed tr (by omega)).trans (congrArg message hLen)
    have hProg : Q.steps[i]? = P.steps[i]?.map (remapStep e) := hProgram i (by omega)
    rw [show k+1+remaining = (k+remaining)+1 by omega]
    let f (msg raw : Str) (u : QState Q.n) := runFrom (party next accept) Q (some [true]) (i+1) (k+remaining)
      (tr ++ [(msg,raw)]) u
    have hCoin (x : ℝ) : (∑ _ : Qubits 0, x) = x := by simp
    change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match Q.steps[i]? with
      | none => f (next tr) [] (lift ψ)
      | some s => ∑ a : Qubits s.outW.length, f (next tr) (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) (lift ψ))))) = _
    simp only [pow_zero,inv_one,one_mul,hCoin,hProg,hNext]
    trans (∑ a : Outcome P.steps[i]?, f (message i) (reply P.steps[i]? a) (lift (response P.steps[i]? (message i) ψ a)))
    · generalize h : P.steps[i]? = s
      cases s with
      | none =>
        change f (message i) [] (lift ψ) = ∑ _ : Unit, f (message i) [] (lift ψ)
        simp
      | some s =>
        let b := outcomeRemap e s
        let term (a : Qubits (remapStep e s).outW.length) :=
          f (message i) (List.ofFn a) (response (some (remapStep e s)) (message i) (lift ψ) a)
        change (∑ a, term a) = _
        rw [← b.sum_comp term]
        apply Finset.sum_congr rfl
        intro a _
        change f (message i) (List.ofFn (b a)) (response (some (remapStep e s)) (message i) (lift ψ) (b a)) =
          f (message i) (List.ofFn a) (lift (response (some s) (message i) ψ a))
        rw [outcomeRemap_word e s a,hLift s (message i) a ψ]
    · change _ = ∑ a : Outcome P.steps[i]? × Path P (i+1) k,
        runFrom (party next accept) Q (some [true]) (i+(k+1)) remaining
          (tr ++ ((message i,reply P.steps[i]? a.1) :: pathTranscript P message (i+1) k a.2))
          (lift (pathState P message (i+1) k a.2 (response P.steps[i]? (message i) ψ a.1)))
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      have hLen' : (tr ++ [(message i,reply P.steps[i]? a)]).length = i+1 := by simp [hLen]
      have h := ih (i+1) (tr ++ [(message i,reply P.steps[i]? a)]) hLen' (by omega)
        (response P.steps[i]? (message i) ψ a)
      simpa only [f,List.append_assoc,List.singleton_append,show i+1+k = i+(k+1) by omega] using h

end

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

theorem appendZeroState_zeroState (n scratch : ℕ) : appendZeroState (zeroState n) scratch = zeroState (n+scratch) := by
  funext x
  have hParts : x ∘ Fin.castAdd scratch = (fun _ => false) ∧ x ∘ Fin.natAdd n = (fun _ => false) ↔ x = (fun _ => false) := by
    constructor
    · rintro ⟨hL,hR⟩
      funext j
      induction j using Fin.addCases
      · exact congrFun hL _
      · exact congrFun hR _
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩
  unfold appendZeroState zeroState
  by_cases h : x = fun _ => false
  · rw [if_pos h,if_pos ((hParts.mpr h).1),if_pos ((hParts.mpr h).2),mul_one]
  · rw [if_neg h]
    by_cases hFirst : x ∘ Fin.castAdd scratch = fun _ => false
    · rw [if_pos hFirst,if_neg (fun hSecond => h (hParts.mp ⟨hFirst,hSecond⟩)),mul_zero]
    · rw [if_neg hFirst,zero_mul]

/-- The full QPT preparation prover has exactly the original source
prefix path expansion. Later MBQC rounds start on the corresponding
branches with all added workspace qubits still at zero. -/
theorem runFrom_appendPlacedMBQC_prefix (P : Prover) (data : ℕ) (copies : List MBQCDimensions)
    (fit : data+mbqcVertexCount copies ≤ P.n) (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (cutoff : ℕ) (hLength : cutoff ≤ P.steps.length)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (i k remaining : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i+k ≤ cutoff) (ψ : QState P.n) :
    let Q := appendPlacedMBQC P data copies fit
    let scratch := mbqcVertexCount copies*7
    runFrom (party next accept) Q (some [true]) i (k+remaining) tr (appendZeroState ψ scratch) =
      ∑ a : Path P i k, runFrom (party next accept) Q (some [true]) (i+k) remaining
        (tr ++ pathTranscript P message i k a) (appendZeroState (pathState P message i k a ψ) scratch) := by
  intro Q scratch
  refine runFrom_prefix_paths_appendZero P scratch Q.steps next accept message cutoff hFixed ?_ i k remaining tr hLen hCut ψ
  intro j hj
  change (P.steps.map (remapStep (Fin.castLEEmb (Nat.le_add_right P.n scratch))) ++ _)[j]? = _
  have hJ : j < P.steps.length := hj.trans_le hLength
  rw [List.getElem?_append_left (by simpa only [List.length_map] using hJ),List.getElem?_map]

/-- Expand the actual full honest preparation prover into its original
source outcomes. The following routed tag and MBQC stage receives each
real fixed-tape attempt product with the same raw transcript. -/
theorem HonestRSPSchedule.routedMBQC_prefix_outcomes {r : ℕ} (A : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (A.tm.Γ k)] (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data)
    (next : Transcript → Str) (accept : Transcript → Bool) (message : ℕ → Str)
    (hFixed : ∀ tr : Transcript, tr.length < 2*d.attempts → next tr = message tr.length) (remaining : ℕ) :
    let P := d.prover A
    let Q := routedSourceMBQCProver A d copies hData
    let scratch := mbqcVertexCount copies*7
    runParty (party next accept) Q (2*d.attempts+remaining) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let tr := pathTranscript P message 0 (2*d.attempts) (d.sourcePaths A a)
        let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
        runFrom (party next accept) Q (some [true]) (2*d.attempts) remaining tr
          (appendZeroState (d.bankState A states) scratch) := by
  intro P Q scratch
  let N := d.attempts
  have hLen : 2*N ≤ P.steps.length := by
    change 2*N ≤ (d.sourceSteps A ++ [d.tag.step A]).length
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    exact Nat.le_add_right _ _
  let f (path : Path P 0 (2*N)) := runFrom (party next accept) Q (some [true]) (2*N) remaining
    (pathTranscript P message 0 (2*N) path) (appendZeroState (pathState P message 0 (2*N) path (zeroState P.n)) scratch)
  let fit : routedComputationBase A d+mbqcVertexCount copies ≤ P.n := routedComputationBase_fits A d copies hData
  have hRun := runFrom_appendPlacedMBQC_prefix P (routedComputationBase A d) copies fit
    next accept message (2*N) hLen hFixed 0 (2*N) remaining [] rfl (Nat.zero_add _ ▸ le_rfl) (zeroState P.n)
  change runFrom (party next accept) Q (some [true]) 0 (2*N+remaining) [] (zeroState Q.n) = _
  have hInit : zeroState Q.n = appendZeroState (zeroState P.n) scratch := (appendZeroState_zeroState P.n scratch).symm
  rw [hInit]
  have hSum : runFrom (party next accept) Q (some [true]) 0 (2*N+remaining) [] (appendZeroState (zeroState P.n) scratch) = ∑ a, f a := by
    dsimp only [Q,f,scratch,routedSourceMBQCProver]
    simpa only [Nat.zero_add,List.nil_append] using hRun
  rw [hSum,← (d.sourcePaths A).sum_comp f]
  apply Finset.sum_congr rfl
  intro a _
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  have hState : pathState P message 0 (2*N) (d.sourcePaths A a) (zeroState P.n) = d.bankState A states := by
    have hStart : zeroState P.n = d.bankState A (fun _ => zeroState d.attempt.n) := (d.bankState_zero A).symm
    rw [hStart]
    change pathState (d.prover A) message (2*0) (2*N)
      (d.sourcePath A a 0 N (by omega)) (d.bankState A (fun _ => zeroState d.attempt.n)) = _
    have h := d.sourcePath_state A message a 0 N (by omega) (fun _ => zeroState d.attempt.n)
    refine h.trans ?_
    apply congrArg (d.bankState A)
    funext i
    have hi : 0 ≤ i.val ∧ i.val < 0+N := by simpa only [Nat.zero_le,Nat.zero_add,true_and,N] using i.isLt
    rw [if_pos hi]
  change f (d.sourcePaths A a) = _
  unfold f
  rw [hState]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.HNTest

open QAlgorithms.Complexity

/-- After the literal Bell answer, the front's source flag is exactly
the original counter decision and the private tag comparison. -/
theorem rspVerifierAccepted_appendBell {r : ℕ} [NeZero r] (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (tag : Str)
    (hLen : raw.length = 2*rspAttemptCount C₀ modes.length d) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw ++ [tag]) =
      (rspAttemptChecks C₀ d modes.length log && rspTagReplyAccepted r log tag) := by
  intro log
  let N := rspAttemptCount C₀ modes.length d
  have hTake : (raw ++ [tag]).take (2*N) = raw := by rw [← hLen,List.take_append_length]
  have hTag : (raw ++ [tag]).getD (2*N) [] = tag := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hFull : (raw ++ [tag]).length = 2*N+1 := by rw [List.length_append,List.length_singleton,hLen]
  unfold rspVerifierAccepted
  change (decide ((raw ++ [tag]).length = 2*N+1) &&
    rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[tag]).take (2*N))) &&
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[tag]).take (2*N)))
      ((raw++[tag]).getD (2*N) [])) = _
  simp only [hFull,decide_true,Bool.true_and,hTake,hTag]
  rfl

end QSampVerif.HNTest
