import Theorems.Lem_QSampVerif_NativeQPIPFiniteReadout
import Theorems.Lem_QSampVerif_NativeAdaptiveDistinguisher
import Theorems.Lem_QSampVerif_NativeRelativeArena
import Theorems.Lem_QSampVerif_NativeAcceptingSuffixCongruence

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- An adaptive path keeps an exact packet of subsequent messages and
reports at the original absolute clock. -/
theorem adaptivePath_extends_history (P : Prover) (next : Transcript → Str)
    (i k : ℕ) (history : Transcript) (p : Path P i k) (ψ : QState P.n) :
    ∃ tail : Transcript, tail.length = k ∧ (adaptivePath P next i k p history ψ).1 = history++tail := by
  induction k generalizing i history ψ with
  | zero => exact ⟨[],rfl,by simp [adaptivePath]⟩
  | succ k ih =>
    rcases p with ⟨raw,path⟩
    let packet := (next history,reply P.steps[i]? raw)
    obtain ⟨tail,hLen,hHist⟩ := ih (i+1) (history++[packet]) path (response P.steps[i]? (next history) ψ raw)
    refine ⟨packet::tail,by simp [hLen],?_⟩
    exact hHist.trans (by rw [List.append_assoc]; rfl)

/-- The exact quantum distinguisher applied to each accepted leaf is the
literal weighted effect used by the original verifier source comparison. -/
theorem acceptedDistinguisher_effect_dyad (D : QDistinguisher) (width : ℕ)
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (i k : ℕ) (history : Transcript) (ψ : QState P.n)
    (hWidth : ∀ tail : Transcript, tail.length = k → ∀ s, output (history++tail) = some s → s.length = width) :
    (nativeAcceptedWeightedEffect P next (fun tr => nativeOutputWord width (output tr)) i k history
      (fun o => D.accept (some (nativeOutputBits width o))) * Matrix.vecMulVec ψ (star ψ)).trace.re =
      ∑ p : Path P i k, let leaf := adaptivePath P next i k p history ψ
        let o := output leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  let out (h : Transcript) := nativeOutputWord width (output h)
  let weight (w : Qubits width) := D.accept (some (nativeOutputBits width w))
  let leaf (p : Path P i k) := adaptivePath P next i k p history ψ
  have hOne (w : Qubits width) :
      (nativeAcceptedOutput P next out i k history (Matrix.vecMulVec ψ (star ψ)) w).re =
        ∑ p : Path P i k, if out (leaf p).1 = some w then bornWeight (leaf p).2 else 0 := by
    rw [nativeAcceptedOutput_dyad]
    change runFrom (adaptiveParty next (fun tr => some [decide (out tr = some w)])) P (some [true]) i k history ψ = _
    rw [runFrom_eq_adaptivePaths]
    apply Finset.sum_congr rfl
    intro p _
    simp only [leaf,Option.some.injEq,List.cons.injEq,decide_eq_true_eq,and_true]
  rw [nativeAcceptedWeightedEffect_trace]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∑ w : Qubits width, weight w * (nativeAcceptedOutput P next out i k history (Matrix.vecMulVec ψ (star ψ)) w).re) = _
  simp only [hOne,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ w : Qubits width, weight w * (if out (leaf p).1 = some w then bornWeight (leaf p).2 else 0)) =
    if (output (leaf p).1).isSome then D.accept (output (leaf p).1)*bornWeight (leaf p).2 else 0
  cases ho : output (leaf p).1 with
  | none => simp only [ho,out,nativeOutputWord,Option.bind_none,reduceCtorEq,if_false,mul_zero,Finset.sum_const_zero,Option.isSome_none,Bool.false_eq_true]
  | some s =>
    obtain ⟨tail,hLen,hHist⟩ := adaptivePath_extends_history P next i k history p ψ
    have hs : s.length = width := hWidth tail hLen s (by rw [← hHist]; exact ho)
    let w : Qubits width := fun j => s.getD j.val false
    have hw : out (leaf p).1 = some w := by
      unfold out nativeOutputWord
      rw [ho,Option.bind_some,if_pos hs]
    have he : output (leaf p).1 = some (nativeOutputBits width w) := (nativeOutputWord_some ..).mp hw
    rw [Finset.sum_eq_single w]
    · have hBits : nativeOutputBits width w = s := Option.some.inj (he.symm.trans ho)
      simp only [hw,if_true,Option.isSome_some,weight,hBits]
    · intro w' _ hne
      simp only [hw,Option.some.injEq,if_neg (Ne.symm hne),mul_zero]
    · simp

/-- The exact original accepted expectation is the quantum readout of
the bounded relative schedule, whenever the protected synthetic replay
sends the original messages on live prefixes and decodes its terminal
output exactly. -/
theorem acceptedExpectation_relativeDistinguisher (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (start rounds width : ℕ) (left right : Transcript) (ψ : QState P.n)
    (synthetic : Transcript → Str) (syntheticOut : Transcript → Option Str)
    (hSend : ∀ tail : Transcript, tail.length < rounds →
      (∃ extra : Transcript, (tail++extra).length = rounds ∧ (V.output (V.view x tape (left++tail++extra))).isSome = true) →
      (V.next (V.view x tape (left++tail))).take (V.msgBound x) = synthetic (right++tail))
    (hOutput : ∀ tail : Transcript, tail.length = rounds → V.output (V.view x tape (left++tail)) = syntheticOut (right++tail))
    (hWidth : ∀ tail : Transcript, tail.length = rounds → ∀ s, V.output (V.view x tape (left++tail)) = some s → s.length = width) :
    let Q := boundedRelativeProver P start rounds
    let rho := Matrix.vecMulVec ψ (star ψ)
    acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds left rho s).re) =
      ∑ p : Path Q 0 rounds,
        let leaf := adaptivePath Q synthetic 0 rounds p right ψ
        let o := syntheticOut leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  intro Q rho
  let relativeRho : Matrix (Qubits Q.n) (Qubits Q.n) ℂ := Matrix.vecMulVec ψ (star ψ)
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := V.output (V.view x tape tr)
  let read (tr : Transcript) := nativeOutputWord width (output tr)
  let readSynthetic (tr : Transcript) := nativeOutputWord width (syntheticOut tr)
  let w (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  have hSynWidth (tail : Transcript) (ht : tail.length = rounds) (s : Str)
      (h : syntheticOut (right++tail) = some s) : s.length = width := by
    exact hWidth tail ht s ((hOutput tail ht).trans h)
  have hPair := nativeAcceptedWeightedEffect_congr_accepting_suffix Q next synthetic read readSynthetic 0 rounds left right w
    (fun tail ht hLive => by
      obtain ⟨extra,hLen,hLive⟩ := hLive
      apply hSend tail ht
      refine ⟨extra,hLen,?_⟩
      change (output (left++tail++extra)).isSome = true
      cases ho : output (left++tail++extra)
      · simp only [read,ho,nativeOutputWord,Option.bind_none,Option.isSome_none,Bool.false_eq_true] at hLive
      · rfl)
    (fun tail ht => congrArg (nativeOutputWord width) (hOutput tail ht))
  have hMass (o : Qubits width) :
      (nativeAcceptedOutput Q next read 0 rounds left relativeRho o).re =
        (verifierAcceptedSuffix V P x tape start rounds left rho (nativeOutputBits width o)).re := by
    rw [verifierAcceptedSuffix_nativeOutput V P x tape start rounds width left rho o]
    change (nativeAcceptedOutput Q next read 0 rounds left relativeRho o).re = (nativeAcceptedOutput P next read start rounds left rho o).re
    exact (nativeAcceptedOutput_dyad Q next read 0 rounds left ψ o).trans
      ((runFrom_boundedRelativeProver (party next (fun tr => decide (read tr = some o))) P (some [true])
        start rounds 0 rounds (by omega) left ψ).trans (nativeAcceptedOutput_dyad P next read start rounds left ψ o).symm)
  calc
    _ = acceptedExpectation D (finiteNativeOutput (nativeOutputBits width)
        (fun o => (nativeAcceptedOutput P next read start rounds left rho o).re)) := by
      apply congrArg (acceptedExpectation D)
      funext s
      exact verifierAcceptedSuffix_nativeOutput_finite V P x tape start rounds width left rho hWidth s
    _ = ∑ o : Qubits width, w o * (nativeAcceptedOutput Q next read 0 rounds left relativeRho o).re := by
      rw [acceptedExpectation_nativeOutput]
      simp only [hMass]
      apply Finset.sum_congr rfl
      intro o _
      rw [verifierAcceptedSuffix_nativeOutput]
    _ = (nativeAcceptedWeightedEffect Q next read 0 rounds left w * relativeRho).trace.re := by
      rw [nativeAcceptedWeightedEffect_trace]
      simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    _ = _ := by
      rw [hPair]
      exact acceptedDistinguisher_effect_dyad D width Q synthetic syntheticOut 0 rounds right ψ hSynWidth

end QSampVerif.NativeFixedTranscript
