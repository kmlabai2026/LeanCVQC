import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceCross
import Theorems.Lem_QSampVerif_ProtocolNativeGraphCommonSeedKeys

set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem guarded_sum {I : Type*} [Fintype I] (b : Prop) [Decidable b] (f : I → ℂ) :
    (if b then ∑ i, f i else 0) = ∑ i, if b then f i else 0 := by
  by_cases h : b <;> simp [h]

private theorem originalBellRaw_seedSum {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (c : ℂ) (allow : A → Prop) (passes : B → Prop) (read : A → B → D → ℂ) :
    c * (∑ a, if allow a then ∑ b, if passes b then ∑ d, read a b d else 0 else 0) =
      ∑ b, if passes b then ∑ d, c * ∑ a, if allow a then read a b d else 0 else 0 := by
  simp only [guarded_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases hA : allow a <;> by_cases hB : passes b <;> simp only [hA,hB,if_true,if_false,mul_zero]

/-- Move the uniform original graph seed average inside the actual Bell,
source-arm, spectator, edge and terminal raw response sums. Each successful
Bell branch uses the common original response operator, and the raw
rejected Bell replies have zero output. -/
theorem protocolNativeGraphSourceBellReadout_seedAverage {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (w : Seed plans → Str × Transcript) (log : Seed plans → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ)
    (K L : Seed plans → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (allow : Seed plans → Prop) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let step := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let m := mbqcPlanVertices plans
    let next (s : Seed plans) := retainedNext plans (List.ofFn s.1) (List.ofFn s.2) front x
    let originalNext s := retainedNext plans (rspMBQCKeyList (log s) m (mbqcKeyTape (w s).1 bits m))
      (mbqcMaskTape (w s).1 bits m) front x
    let side (F : Seed plans → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
        (f : B → ℂ) (s : Seed plans) (a : Outcome step) (i : I) (j : T) : MBQCOriginalRosterCoherentSide P.n plans R 0 :=
      ⟨responseKraus step msg a * F s i,(fun u => f (E u).1 * U (E u).2 j),fun _ _ => (0,0)⟩
    (∀ s, originalRSPGraphSeed plans (log s) (w s).1 bits = s) →
    (∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog) →
    (∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) →
    (Fintype.card (Seed plans) : ℂ)⁻¹ * (∑ s : Seed plans, if allow s then
      protocolNativeGraphSourceBellReadout front prior V P lam C (w s).1 stop r (w s).2 (log s) decode o plans
        (originalNext s) (originalRSPGraphSeed plans (log s) (w s).1 bits) E ψ φ U aux (K s) (L s)
      else 0) =
    ∑ a : Outcome step, if rspTagReplyAccepted r priorLog ((reply step a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path P start e, ∑ terminal : Path P (start+e) t,
        (Fintype.card (Seed plans) : ℂ)⁻¹ * ∑ s : Seed plans, if allow s then
          let tail := adaptiveResourceHistory P (next s) start (e+t) (appendPath P start e t edge terminal) []
          protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
            ((w s).2++[(msg,reply step a)]++tail) decode
            (mbqcOriginalRosterSeedCoherentDensity P plans R front x start edge terminal aux (side K ψ s a i j) (side L φ s a i j) s) o
        else 0
      else 0 := by
  intro x cap step msg start e t m next originalNext side hSeed hMessage hAccepted
  have hNext (s : Seed plans) : originalNext s = next s := by
    obtain ⟨hKeys,hMask⟩ := originalRSPGraphSeed_words_of_realized plans (log s) (w s).1 bits s (hSeed s)
    unfold originalNext next
    rw [hKeys,hMask]
  simp only [hNext,hSeed,protocolNativeGraphSourceBellReadout,protocolNativeGraphSourceCrossReadout]
  simp only [hMessage,hAccepted]
  let raw (s : Seed plans) (a : Outcome step) (z : I × T × Path P start e × Path P (start+e) t) :=
    let tail := adaptiveResourceHistory P (next s) start (e+t) (appendPath P start e t z.2.2.1 z.2.2.2) []
    protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
      ((w s).2++[(msg,reply step a)]++tail) decode
      (mbqcOriginalRosterSeedCoherentDensity P plans R front x start z.2.2.1 z.2.2.2 aux
        (side K ψ s a z.1 z.2.1) (side L φ s a z.1 z.2.1) s) o
  have h := originalBellRaw_seedSum (Fintype.card (Seed plans) : ℂ)⁻¹ allow
    (fun a : Outcome step => rspTagReplyAccepted r priorLog ((reply step a).take cap) = true) raw
  simpa only [Fintype.sum_prod_type,raw] using h

end

end QSampVerif.HNTest.NativeMeasurement
