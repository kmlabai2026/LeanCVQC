import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutFrontSplit
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSeedKraus

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 13500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Classical Matrix

noncomputable section

/-- Apply the exact original target continuation after replacing the
front path by its checked retained replay and local preparation guard.
The front output is still evaluated on the actual complete prefix. -/
theorem protocolNativeTargetCutOutput_frontFromReplay {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start count : ℕ) (history : Transcript) (next : Transcript → Str) (pass : Transcript → Bool)
    (decode : Str → Option O) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O)
    (hClock : front.rounds (commonInput lam C) = start+count) :
    let x := commonInput lam C
    let actual tr := (V.next (V.view x tape tr)).take (V.msgBound x)
    let tail (a : Path P start count) := adaptiveResourceHistory P next start count a []
    let K (a : Path P start count) := adaptivePathKraus P next start count a []
    (∀ a : Path P start count,
      adaptiveResourceHistory P actual start count a history = history++tail a ∧
      adaptivePathKraus P actual start count a history = K a ∧
      (pass (tail a) = false → (front.output (front.view x tape (history++tail a))).isSome = false)) →
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ o =
      ∑ a : Path P start count, protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x)
        (history++tail a) decode (if pass (tail a) then K a * ρ * (K a)ᴴ else 0) o := by
  intro x actual tail K replay
  have time : front.rounds x-start = count := by rw [hClock,Nat.add_sub_cancel_left]
  let pathCast := Equiv.cast (congrArg (Path P start) time.symm)
  rw [protocolNativeTargetCutOutput_frontSplit]
  let native (a : Path P start (front.rounds x-start)) :=
    let row := adaptiveResourceHistory P actual start (front.rounds x-start) a history
    let A := adaptivePathKraus P actual start (front.rounds x-start) a history
    protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x) row decode (A * ρ * Aᴴ) o
  change (∑ a, native a) = _
  rw [← pathCast.sum_comp native]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  obtain ⟨ht,hK,hReject⟩ := replay a
  have transport (n m : ℕ) (h : n = m) (path : Path P start n) :
      let p := Equiv.cast (congrArg (Path P start) h) path
      adaptiveResourceHistory P actual start m p history = adaptiveResourceHistory P actual start n path history ∧
      adaptivePathKraus P actual start m p history = adaptivePathKraus P actual start n path history := by
    subst m
    exact ⟨rfl,rfl⟩
  obtain ⟨hHist,hOp⟩ := transport count (front.rounds x-start) time.symm a
  unfold native
  rw [hHist,hOp,ht,hK]
  by_cases ha : pass (tail a) = true
  · rw [if_pos ha]
  · simp only [if_neg ha,map_zero,Pi.zero_apply]
    exact protocolNativeTargetCutOutput_frontRejected front prior V P lam C tape (history++tail a) decode _ o
      (hReject (Bool.eq_false_iff.mpr ha))

private abbrev Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The actual prepared cut reads the native source-arm dyad through
its original fixed seed graph and terminal paths. This uses the same
paired graph-readout matrices that enter the Fourier average. -/
theorem protocolNativeTargetCutOutput_graphSeed {O S : Type*} [Fintype O] [DecidableEq O]
    [Fintype S] [DecidableEq S]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (start : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (aux : Matrix S S ℂ) (u v : MBQCOriginalRosterCoherentSide P.n plans S 0) (seed : Seed plans)
    (hClock : front.rounds (commonInput lam C) = start+(mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum)) :
    let x := commonInput lam C
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let count := e+t
    let actual tr := (V.next (V.view x tape tr)).take (V.msgBound x)
    let keys := List.ofFn seed.1
    let mask := List.ofFn seed.2
    let next := retainedNext plans keys mask front x
    let tail (a : Path P start count) := adaptiveResourceHistory P next start count a []
    let K (a : Path P start count) := adaptivePathKraus P next start count a []
    let check := validateCopies plans 0 keys mask front x
    let book := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
    (∀ a : Path P start count,
      adaptiveResourceHistory P actual start count a history = history++tail a ∧
      adaptivePathKraus P actual start count a history = K a ∧
      (check (tail a) = false → (front.output (front.view x tape (history++tail a))).isSome = false)) →
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode
       (Matrix.vecMulVec (u.ket book aux) (star (v.ket book aux))) o =
      ∑ a : Path P start e, ∑ b : Path P (start+e) t,
        protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x)
          (history++tail (appendPath P start e t a b)) decode
          (mbqcOriginalRosterSeedCoherentDensity P plans S front x start a b aux u v seed) o := by
  intro x e t count actual keys mask next tail K check book replay
  let ρ := Matrix.vecMulVec (u.ket book aux) (star (v.ket book aux))
  have he := protocolNativeTargetCutOutput_frontFromReplay front prior V P lam C tape start count history next check
    decode ρ o hClock replay
  let value (a : Path P start count) := protocolNativeTargetCutOutput front prior V P lam C tape (front.rounds x)
    (history++tail a) decode (if check (tail a) then K a * ρ * (K a)ᴴ else 0) o
  change _ = ∑ a : Path P start e, ∑ b : Path P (start+e) t, _
  change _ = ∑ a : Path P start count, value a at he
  rw [he,← (appendPathEquiv P start e t).sum_comp value,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [appendPathEquiv_apply]
  unfold value
  rw [mbqcOriginalRosterSeedCoherentDensity_kraus]

end

end QSampVerif.HNTest.NativeMeasurement
