import Theorems.Lem_QSampVerif_ProtocolNativeTargetCutPolarization
import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut

set_option autoImplicit false
set_option maxHeartbeats 2950000
set_option maxRecDepth 11100
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical Matrix

/-- A single original disclosure round has the same full transcript and
physical response whenever two private tapes send the same disclosure. -/
theorem adaptiveDisclosure_eq_of_message (P : Prover) (left right : Transcript → Str)
    (start : ℕ) (history : Transcript) (a : Path P start 1) (h : left history = right history) :
    adaptiveResourceHistory P left start 1 a history = adaptiveResourceHistory P right start 1 a history ∧
      adaptivePathKraus P left start 1 a history = adaptivePathKraus P right start 1 a history := by
  obtain ⟨raw,tail⟩ := a
  simp only [adaptiveResourceHistory,adaptivePathKraus,adaptiveRecords,List.map_cons,List.map_nil,Matrix.one_mul,h]
  exact ⟨trivial,trivial⟩

/-- All literal disclosure outcomes preserve the entering reference
mass together, even for an arbitrary nonlocal ciphertext map. -/
theorem adaptiveDisclosure_refMass {I : Type*} [Fintype I] (P : Prover) (next : Transcript → Str)
    (start : ℕ) (history : Transcript) (Ω : Matrix I I ℂ) (G : Matrix (Qubits P.n) I ℂ) :
    (∑ a : Path P start 1, refMass Ω (adaptivePathKraus P next start 1 a history * G)) = refMass Ω G := by
  let A (a : Path P start 1) := adaptivePathKraus P next start 1 a history
  let σ := G * Ω * Gᴴ
  have hRotate (a : Path P start 1) : refMass Ω (A a * G) = ((A a)ᴴ * A a * σ).trace.re := by
    unfold refMass
    rw [Matrix.conjTranspose_mul]
    have hAssoc : (A a * G) * Ω * (Gᴴ * (A a)ᴴ) = (A a * σ) * (A a)ᴴ := by
      simp only [σ,Matrix.mul_assoc]
    rw [hAssoc,Matrix.trace_mul_comm,← Matrix.mul_assoc]
  change (∑ a : Path P start 1, refMass Ω (A a * G)) = σ.trace.re
  simp only [hRotate]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul]
  change ((∑ a : Path P start 1, (A a)ᴴ * A a) * σ).trace.re = _
  rw [adaptivePathKraus_gram P next start 1 history,Matrix.one_mul]

/-- On any actual history at the front clock, the paired cut output is
the complete literal accepted continuation with its original decoder. -/
theorem protocolNativeTargetCutOutput_front_eq_literal {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str)
    (history : Transcript) (decode : Str → Option O) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let start := front.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    history.length = start → start ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take start))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ =
      nativeAcceptedOutput P next output start (V.rounds x-start) history ρ := by
  intro x start next output hHistory hPrior hClock hFrontPass hPriorPass
  funext o
  let weight (i : O) : ℝ := if i = o then 1 else 0
  change (protocolNativeWeightedTargetCuts front prior V P lam C tape start history decode weight * ρ).trace = _
  rw [← protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape start history decode weight
    hHistory le_rfl hPrior hClock hFrontPass hPriorPass]
  rw [nativeAcceptedWeightedEffect_trace]
  simp only [weight,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

/-- Split the complete literal accepted output after the actual one-round
disclosure and the whole original Four window. No state is normalized at
either cut, and every extension of a rejected Four history has zero output. -/
theorem protocolNativeTargetCutOutput_fourSplit {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (history : Transcript) (four : ℕ) (decode : Str → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (admit : Transcript → Bool) :
    let x := commonInput lam C
    let start := front.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    let remaining := V.rounds x-(start+1+four)
    history.length = start → start ≤ prior.rounds x → start+1+four ≤ V.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take start))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (∀ a : Path P start 1, ∀ b : Path P (start+1) four,
      let past := adaptiveResourceHistory P next start 1 a history
      let tr := adaptiveResourceHistory P next (start+1) four b past
      admit tr = false → ∀ τ, tr <+: τ → output τ = none) →
    protocolNativeTargetCutOutput front prior V P lam C tape start history decode ρ =
      ∑ a : Path P start 1, ∑ b : Path P (start+1) four,
        let past := adaptiveResourceHistory P next start 1 a history
        let tr := adaptiveResourceHistory P next (start+1) four b past
        let A := adaptivePathKraus P next start 1 a history
        let B := adaptivePathKraus P next (start+1) four b past
        nativeAcceptedOutput P next output (start+1+four) remaining tr
          (if admit tr then B * (A * ρ * Aᴴ) * Bᴴ else 0) := by
  intro x start next output remaining hHistory hPrior hFour hClock hFrontPass hPriorPass hReject
  rw [protocolNativeTargetCutOutput_front_eq_literal front prior V P lam C tape history decode ρ
    hHistory hPrior hClock hFrontPass hPriorPass]
  funext o
  have hCount : V.rounds x-start = 1+(four+remaining) := by dsimp [remaining]; omega
  change nativeAcceptedOutput P next output start (V.rounds x-start) history ρ o = _
  rw [hCount,nativeAcceptedOutput_resourceCut P next output (fun _ => true) start 1 (four+remaining) history
    (fun _ h => Bool.noConfusion h)]
  simp only [Finset.sum_apply,if_true]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [nativeAcceptedOutput_resourceCut P next output admit (start+1) four remaining
    (adaptiveResourceHistory P next start 1 a history) (hReject a)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h : admit (adaptiveResourceHistory P next (start+1) four b
    (adaptiveResourceHistory P next start 1 a history)) = true
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,map_zero,Pi.zero_apply]

end QSampVerif.HNTest.NativeMeasurement
