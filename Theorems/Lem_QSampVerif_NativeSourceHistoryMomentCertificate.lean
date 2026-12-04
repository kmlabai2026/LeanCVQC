import Theorems.Lem_QSampVerif_NativeSourceHistoryObservedFailure
import Theorems.Lem_QSampVerif_NativeMarkedConditionalCertificate

set_option autoImplicit false
set_option maxRecDepth 11600
set_option maxHeartbeats 3600000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeIndependentPrefixes
open scoped BigOperators Classical Matrix

/-- The exact recorded win and failure laws construct the common-event
moment certificate at the paper mark rate. The rounded mark rescales
the finite question mixture by a factor in the unit interval. -/
noncomputable def nativeSourceHistoryMomentCertificate {S : QFHEScheme} {rounds bits width compiled : ℕ}
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9)
    (i : Fin rounds) (c : SourceCounters i.val modes.length d) (X : NativeMarkedCounterTrajectory width modes.length d)
    (payload : Fin P.n ↪ Fin width) (placed : Fin P.n ↪ Fin compiled) (event : Fin compiled)
    (hDisjoint : ∀ j, placed j ≠ event) (program : Layered compiled)
    (hEffect : ∀ E, acceptedEffect placed event (runLayered program (zeroState compiled)) E = X.counterEffect i.val c payload E)
    (hc : 0 < X.mass i.val c) :
    let K := modes.length
    let q := ((rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits)
    let r := (d : ℝ)/(2*K)
    let first := markedOriginalStep P (2*i.val)
    let second := markedOriginalStep P (2*i.val+1)
    let decode := sourceFirstDecoder code
    q ∈ Set.Ioo 0 1 →
    X.tagMass i.val c .testWin = (1-q) *
      (X.counterEffect i.val c payload (sampledSourceWinEffect S κ L (bits+120) first second decode)).re →
    X.tagMass i.val c .keepFailure = q * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
        (if sourceFailureChoiceActive c a then FiniteDyadicRounding.law (2^bits) (sourceMarkCoin r) false true *
          (X.counterEffect i.val c payload (sourceFailureChoiceEffect S P d κ L modes code anchor i c a)).re else 0) →
    SourceCounterEventMixtureCircuit S κ L bits r (X.mass i.val c) (X.winRate q i.val c) (X.failureRate q i.val c) := by
  intro K q r first second decode hq hTest hFailure
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  let m := 2^bits
  let scale := Classical.choose (sourceMarkTicketMass_scale m (by unfold m; positivity) r hr)
  have hScale := Classical.choose_spec (sourceMarkTicketMass_scale m (by unfold m; positivity) r hr)
  have hMark : FiniteDyadicRounding.law (2^bits) (sourceMarkCoin r) false true = scale * r := hScale.2.trans (mul_comm r scale)
  let N := Fintype.card (SourceFailureChoice bits)
  let e : Fin N ≃ SourceFailureChoice bits := (Fintype.equivFin (SourceFailureChoice bits)).symm
  let weight (a : Fin N) := scale * sourceFailureChoiceWeight bits (e a)
  let active (a : Fin N) := sourceFailureChoiceActive c (e a)
  let axes (a : Fin N) := sourceFailureChoiceAxes modes c (e a)
  have hWeight (a : Fin N) : 0 ≤ weight a := mul_nonneg hScale.1.1 (sourceFailureChoiceWeight_nonneg bits (e a))
  have hSum : ∑ a, weight a ≤ 1 := by
    unfold weight
    rw [← Finset.mul_sum,e.sum_comp,sourceFailureChoiceWeight_sum,mul_one]
    exact hScale.1.2
  have hKeep : X.tagMass i.val c .keepFailure = q * ∑ a : Fin N, weight a * (if active a then r *
      (X.counterEffect i.val c payload (physicalSourceBadEffect S κ L first second decode (anchor i) (axes a))).re else 0) := by
    rw [hFailure]
    apply congrArg (q * ·)
    refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl (fun a _ => ?_))
    change sourceFailureChoiceWeight bits (e a) * (if active a then
      FiniteDyadicRounding.law (2^bits) (sourceMarkCoin r) false true *
      (X.counterEffect i.val c payload (sourceFailureChoiceEffect S P d κ L modes code anchor i c (e a))).re else 0) = _
    rw [hMark]
    cases active a <;> simp only [Bool.false_eq_true,if_false,if_true,mul_zero,weight,axes,sourceFailureChoiceEffect] <;> ring
  exact nativeMarkedCounter_mixtureCertificate X i.val c κ L bits q r hq hc first second decode payload placed event hDisjoint
    program hEffect N weight hWeight hSum (fun _ => anchor i) axes active hTest hKeep

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
