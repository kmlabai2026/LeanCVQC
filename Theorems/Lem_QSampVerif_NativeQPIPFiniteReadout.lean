import Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect
import Theorems.Lem_QSampVerif_NativeAdaptivePrefixCongruence
import Theorems.Lem_QSampVerif_FiniteNativeSignedOutput
import Theorems.Lem_QSampVerif_RealCompilerNativeEncoding

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout
open scoped Classical

noncomputable section

/-- The finite terminal alphabet embeds in strings in physical read order. -/
def nativeOutputBits (n : ℕ) : Qubits n ↪ Str where
  toFun := List.ofFn
  inj' := List.ofFn_injective

private theorem nativeOutputBits_getD (s : Str) (n : ℕ) (h : s.length = n) :
    nativeOutputBits n (fun j => s.getD j.val false) = s := by
  change List.ofFn (fun i : Fin n => s.getD i.val false) = s
  apply List.ext_getElem
  · exact List.length_ofFn.trans h.symm
  · intro j hj hk
    rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hk]

/-- Read the native output as a fixed length word. The option retains
the actual rejection flag. -/
def nativeOutputWord (n : ℕ) (z : Option Str) : Option (Qubits n) :=
  z.bind fun s => if s.length = n then some (fun i => s.getD i.val false) else none

theorem nativeOutputWord_some (n : ℕ) (z : Option Str) (w : Qubits n) :
    nativeOutputWord n z = some w ↔ z = some (nativeOutputBits n w) := by
  cases z with
  | none => simp [nativeOutputWord]
  | some s =>
    by_cases h : s.length = n
    · simp only [nativeOutputWord,Option.bind_some,if_pos h,Option.some.injEq]
      have hEncode := nativeOutputBits_getD s n h
      exact ⟨fun hw => hEncode.symm.trans (congrArg (nativeOutputBits n) hw),
        fun hw => (nativeOutputBits n).injective (hEncode.trans hw)⟩
    · simp only [nativeOutputWord,Option.bind_some,if_neg h,reduceCtorEq,Option.some.injEq,false_iff]
      intro he
      exact h (by rw [he]; exact List.length_ofFn)

/-- Taking the original accepted output as a finite word preserves each
physical effect, also on signed or entangled prefix operators. -/
theorem verifierAcceptedSuffix_nativeOutput (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (start rounds n : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (w : Qubits n) :
    verifierAcceptedSuffix V P x tape start rounds history ρ (nativeOutputBits n w) =
      nativeAcceptedOutput P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
        (fun tr => nativeOutputWord n (V.output (V.view x tape tr))) start rounds history ρ w := by
  let output (tr : Transcript) := V.output (V.view x tape tr)
  have hPred : (fun tr => decide (output tr = some (nativeOutputBits n w))) =
      fun tr => decide (nativeOutputWord n (output tr) = some w) := by
    funext tr
    simp only [nativeOutputWord_some]
  unfold verifierAcceptedSuffix nativeAcceptedOutput
  change (_ * ρ).trace = (_ * ρ).trace
  change (adaptiveEffect P _ (fun tr => decide (output tr = some (nativeOutputBits n w))) start rounds history * ρ).trace =
    (adaptiveEffect P _ (fun tr => decide (nativeOutputWord n (output tr) = some w)) start rounds history * ρ).trace
  rw [hPred]

/-- A physical suffix with a fixed-width readout has no other accepted
symbols. The identity holds before taking the real part of any signed
prefix matrix. -/
theorem verifierAcceptedSuffix_nativeOutput_finite (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (start rounds n : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hWidth : ∀ tail : Transcript, tail.length = rounds → ∀ s,
      V.output (V.view x tape (history++tail)) = some s → s.length = n) (s : Str) :
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let output := fun tr => nativeOutputWord n (V.output (V.view x tape tr))
    (verifierAcceptedSuffix V P x tape start rounds history ρ s).re =
      finiteNativeOutput (nativeOutputBits n) (fun o => (nativeAcceptedOutput P next output start rounds history ρ o).re) s := by
  intro next output
  by_cases h : s.length = n
  · obtain ⟨w, rfl⟩ : ∃ w : Qubits n, nativeOutputBits n w = s :=
      ⟨fun i => s.getD i.val false,nativeOutputBits_getD s n h⟩
    rw [finiteNativeOutput_encode,verifierAcceptedSuffix_nativeOutput]
  · have hZero : adaptiveEffect P next (fun tr => decide (V.output (V.view x tape tr) = some s)) start rounds history = 0 :=
      adaptiveEffect_zero_of_terminal_rejection _ _ _ _ _ _ (fun tail hTail => decide_eq_false (fun he => h (hWidth tail hTail s he)))
    change (adaptiveEffect P next (fun tr => decide (V.output (V.view x tape tr) = some s)) start rounds history * ρ).trace.re = _
    rw [hZero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    symm
    unfold finiteNativeOutput
    apply Finset.sum_eq_zero
    intro o _
    exact if_neg (fun he : nativeOutputBits n o = s =>
      h ((congrArg List.length he.symm).trans List.length_ofFn))

/-- Applying the distinguisher to a finite accepted histogram is a
finite weighted sum over exactly the native readout words. -/
theorem acceptedExpectation_nativeOutput (D : QDistinguisher) (n : ℕ) (mass : Qubits n → ℝ) :
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits n) mass) =
      ∑ o, D.accept (some (nativeOutputBits n o))*mass o := by
  unfold acceptedExpectation
  rw [tsum_eq_sum (s := Finset.univ.map (nativeOutputBits n))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun o _ => by rw [finiteNativeOutput_encode,mul_comm])
  · intro s hs
    have hZero : finiteNativeOutput (nativeOutputBits n) mass s = 0 := by
      unfold finiteNativeOutput
      apply Finset.sum_eq_zero
      intro o _
      exact if_neg (fun he => hs (Finset.mem_map.mpr ⟨o,Finset.mem_univ o,he⟩))
    rw [hZero,zero_mul]

/-- The actual accepted string test is precisely the weighted physical
effect on the literal prefix matrix. -/
theorem acceptedExpectation_verifierAcceptedSuffix (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (start rounds n : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hWidth : ∀ tail : Transcript, tail.length = rounds → ∀ s,
      V.output (V.view x tape (history++tail)) = some s → s.length = n) :
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let out := fun tr => nativeOutputWord n (V.output (V.view x tape tr))
    let weight := fun o => D.accept (some (nativeOutputBits n o))
    acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds history ρ s).re) =
      (nativeAcceptedWeightedEffect P next out start rounds history weight * ρ).trace.re := by
  intro next out weight
  rw [show (fun s => (verifierAcceptedSuffix V P x tape start rounds history ρ s).re) =
      finiteNativeOutput (nativeOutputBits n) (fun o => (nativeAcceptedOutput P next out start rounds history ρ o).re) from
      funext (verifierAcceptedSuffix_nativeOutput_finite V P x tape start rounds n history ρ hWidth),
    acceptedExpectation_nativeOutput,nativeAcceptedWeightedEffect_trace,Complex.re_sum]
  exact Finset.sum_congr rfl (fun o _ => (Complex.re_ofReal_mul _ _).symm)

/-- The original fixed-prefix experiment gives the actual accepted
distinguisher expectation after averaging the exact physical suffix test
over literal private tapes and projected source paths. -/
theorem acceptedExpectation_outDist_after_fixedPrefix (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (frontRounds n : ℕ) (hRounds : frontRounds ≤ V.rounds (commonInput lam C))
    (messages : Str → ℕ → Str)
    (hMessage : ∀ seed : Qubits (V.coinLen (commonInput lam C)), ∀ tr : Transcript, tr.length < frontRounds →
      let x := commonInput lam C
      (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x) = messages (List.ofFn seed) tr.length)
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = n) :
    let x := commonInput lam C
    let count := V.rounds x-frontRounds
    let weight := fun o => D.accept (some (nativeOutputBits n o))
    acceptedExpectation D (fun s => outDist V P lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
      ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds,
        let tape := List.ofFn seed
        let msg := messages tape
        let tr := pathTranscript P msg 0 frontRounds a
        let ψ := pathState P msg 0 frontRounds a (zeroState P.n)
        let next := fun h => (V.next (V.view x tape h)).take (V.msgBound x)
        let out := fun h => nativeOutputWord n (V.output (V.view x tape h))
        (nativeAcceptedWeightedEffect P next out frontRounds count tr weight * (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro x count weight
  let w := ((2 : ℝ)^V.coinLen x)⁻¹
  let phase (seed : Qubits (V.coinLen x)) (a : Path P 0 frontRounds) :=
    let tape := List.ofFn seed
    let msg := messages tape
    let tr := pathTranscript P msg 0 frontRounds a
    let ψ := pathState P msg 0 frontRounds a (zeroState P.n)
    verifierAcceptedSuffix V P x tape frontRounds count tr (Matrix.vecMulVec ψ (star ψ))
  have hTerminal (seed : Qubits (V.coinLen x)) (a : Path P 0 frontRounds) (tail : Transcript) (hTail : tail.length = count) :
      let tape := List.ofFn seed
      let tr := pathTranscript P (messages tape) 0 frontRounds a ++ tail
      ∀ s, V.output (V.view x tape tr) = some s → s.length = n := by
    intro tape tr
    apply hWidth seed tr
    change (pathTranscript P (messages tape) 0 frontRounds a ++ tail).length = V.rounds x
    rw [List.length_append,pathTranscript_length,hTail]
    exact Nat.add_sub_of_le hRounds
  have hOut (s : Str) : outDist V P lam C (some s) =
      w * ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds, (phase seed a s).re := by
    have h := outDist_eq_nativeAcceptedSuffix V P lam C frontRounds hRounds messages hMessage s
    simpa only [phase,w,count,x,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,Finset.sum_apply,Complex.re_sum] using h
  have hPhase (seed : Qubits (V.coinLen x)) (a : Path P 0 frontRounds) (s : Str) :
      (phase seed a s).re = finiteNativeOutput (nativeOutputBits n) (fun o => (phase seed a (nativeOutputBits n o)).re) s := by
    dsimp only [phase]
    rw [verifierAcceptedSuffix_nativeOutput_finite V P x (List.ofFn seed) frontRounds count n _ _ (hTerminal seed a)]
    simp only [verifierAcceptedSuffix_nativeOutput]
  have hFinite : (fun s => outDist V P lam C (some s)) = finiteNativeOutput (nativeOutputBits n)
      (fun o => outDist V P lam C (some (nativeOutputBits n o))) := by
    funext s
    by_cases hs : s.length = n
    · obtain ⟨o,rfl⟩ : ∃ o : Qubits n, nativeOutputBits n o = s :=
        ⟨fun i => s.getD i.val false,nativeOutputBits_getD s n hs⟩
      rw [finiteNativeOutput_encode]
    · have hFalse (o : Qubits n) : nativeOutputBits n o ≠ s := fun he =>
        hs ((congrArg List.length he.symm).trans List.length_ofFn)
      have hZero (law : Qubits n → ℝ) : finiteNativeOutput (nativeOutputBits n) law s = 0 := by
        unfold finiteNativeOutput
        exact Finset.sum_eq_zero (fun o _ => if_neg (hFalse o))
      rw [hOut,hZero]
      simp only [hPhase _ _ s,hZero,Finset.sum_const_zero,mul_zero]
  rw [hFinite,acceptedExpectation_nativeOutput]
  change (∑ o, weight o*outDist V P lam C (some (nativeOutputBits n o))) = _
  simp only [hOut]
  calc
    _ = w * ∑ o, ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds,
        weight o * (phase seed a (nativeOutputBits n o)).re := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [mul_left_comm (weight o) w]
      simp only [Finset.mul_sum]
    _ = w * ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds,
        acceptedExpectation D (fun s => (phase seed a s).re) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro seed _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [show (fun s => (phase seed a s).re) = _ from funext (hPhase seed a),acceptedExpectation_nativeOutput]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro seed _
      apply Finset.sum_congr rfl
      intro a _
      exact acceptedExpectation_verifierAcceptedSuffix D V P x (List.ofFn seed) frontRounds count n _ _ (hTerminal seed a)

theorem compiledTarget_finiteNativeOutput (lam : ℕ) (C : TargetCircuit) :
    let compiled := compiledTargetCircuit lam C
    finiteNativeOutput (nativeOutputBits compiled.outW.length) compiled.outputDist = fun s => compiled.pushSome (some s) := by
  intro compiled
  rfl

end

end QSampVerif.NativeFixedTranscript
