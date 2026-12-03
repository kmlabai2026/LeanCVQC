import Theorems.Lem_QSampVerif_NativeMarkedCounterRates
import Theorems.Lem_QSampVerif_RSPNativeMarkedCounterEvent
import Theorems.Lem_QSampVerif_HNNativeApproxMarkedMoment

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeIndependentPrefixes
open scoped Matrix Classical

/-- A physically conditioned counter event gives a drift certificate
for its actual observed test and keep rates. The win branch uses the
fresh test sampler. A kept call uses a fresh finite mixture of marked
families, axes and anchors, with unnormalized mass for each recorded
G/B outcome and no loss of the bad outcome on an aborting branch. -/
noncomputable def nativeMarkedCounter_mixtureCertificate {S : QFHEScheme}
    {m width k K d : ℕ} (X : NativeMarkedCounterTrajectory m K d) (i : ℕ) (c : SourceCounters i K d)
    (κ L bits : ℕ) (q r : ℝ) (hq : q ∈ Set.Ioo 0 1) (hc : 0 < X.mass i c)
    (first second : RoundStep k) (decode : RSPFirstDecoder)
    (payload : Fin k ↪ Fin m) (placed : Fin k ↪ Fin width) (event : Fin width)
    (hDisjoint : ∀ j, placed j ≠ event) (program : Layered width)
    (hEffect : ∀ E, acceptedEffect placed event (runLayered program (zeroState width)) E = X.counterEffect i c payload E)
    (b : ℕ) (weight : Fin b → ℝ) (hWeight : ∀ j, 0 ≤ weight j) (hSum : ∑ j, weight j ≤ 1)
    (anchor : Fin b → Fin 9) (axes : Fin b → Fin 9 → Axis) (active : Fin b → Bool)
    (hTest : X.tagMass i c .testWin = (1-q) *
      (X.counterEffect i c payload (sampledSourceWinEffect S κ L (bits+120) first second decode)).re)
    (hKeep : X.tagMass i c .keepFailure = q * ∑ j : Fin b, weight j *
      (if active j then r * (X.counterEffect i c payload
        (physicalSourceBadEffect S κ L first second decode (anchor j) (axes j))).re else 0)) :
    SourceCounterEventMixtureCircuit S κ L bits r (X.mass i c) (X.winRate q i c) (X.failureRate q i c) := by
  let p := X.mass i c
  let w := (X.counterEffect i c payload (sampledSourceWinEffect S κ L (bits+120) first second decode)).re / p
  let C : SourceCounterEventCircuit S κ L bits r p w 0 :=
    X.counterEventCertificate i c κ L bits r first second decode payload placed event hDisjoint program hEffect
  have hW : X.winRate q i c = w := by
    unfold NativeMarkedCounterTrajectory.winRate w p
    rw [hTest]
    field_simp [hc.ne', sub_ne_zero.mpr (Ne.symm hq.2.ne)]
  let base : SourceCounterEventCircuit S κ L bits r p (X.winRate q i c) 0 := { C with winRate := hW.trans C.winRate }
  refine { base := base
           branches := b
           weight := weight
           weightNonneg := hWeight
           weightSum := hSum
           anchor := anchor
           axes := axes
           active := active
           failureRate := ?_ }
  have hConditional (M : Matrix (Qubits k) (Qubits k) ℂ) :
      conditionalEffect placed event (runLayered program (zeroState width)) M =
        (X.counterEffect i c payload M).re / p := by
    unfold conditionalEffect
    rw [Complex.div_ofReal_re,hEffect,show eventProbability event (runLayered program (zeroState width)) = p from C.eventMass]
  have hF : X.failureRate q i c = (∑ j : Fin b, weight j * (if active j then r *
      (X.counterEffect i c payload (physicalSourceBadEffect S κ L first second decode (anchor j) (axes j))).re else 0)) / p := by
    unfold NativeMarkedCounterTrajectory.failureRate p
    rw [hKeep]
    field_simp [hc.ne',hq.1.ne']
  change X.failureRate q i c = ∑ j, weight j * (if active j then r * conditionalEffect placed event
    (runLayered program (zeroState width)) (physicalSourceBadEffect S κ L first second decode (anchor j) (axes j)) else 0)
  rw [hF,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [hConditional]
  cases active j <;> simp [div_eq_mul_inv,mul_assoc]

end QSampVerif.HNTest.NativeLabel
