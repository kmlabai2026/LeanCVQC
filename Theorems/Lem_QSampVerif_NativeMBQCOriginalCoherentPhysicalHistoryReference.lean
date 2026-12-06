import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentReferenceHistory

set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical MatrixOrder ComplexOrder

noncomputable section

private abbrev Density (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) :=
  Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ

/-- The exact original charged physical cut has a reference pullback
on the original joint live chart and its complete raw/Pauli outcomes. -/
structure MBQCOriginalRosterCut.CoherentReferenceLaw {n k : ℕ} {plans : List MBQCCopyPlan}
    {S : Type*} [Fintype S] {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s)
    (L : ∀ raw, D.CoherentLaw raw) where
  pull : D.Angle → Density plans S (k+1) → Density plans S k
  density : ∀ a Ω, Ω.PosSemidef → (pull a Ω).PosSemidef ∧ (pull a Ω).trace = Ω.trace
  sum_raw : ∀ a u d b Ω,
    (∑ raw : Qubits s.outW.length, ∑ q : NativeMeasuredWord D.width × NativeMeasuredWord D.width,
      refMass Ω ((L raw).nextSide a u q d b).cipher) = refMass (pull a Ω) u.cipher

/-- Each original strict cut's reference is its true placed public
basis pullback. The dependent chart changes through the admitted
clock without changing the physical branch operators. -/
def mbqcOriginalRosterCuts_coherentReferenceLaw {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    (mbqcOriginalRosterCuts plans S cap mode step k).CoherentReferenceLaw
      (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step) := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let laws (raw : Qubits (step k).outW.length) : C.CoherentLaw raw := ⟨
    mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  let refLaw : C.CoherentReferenceLaw laws := ⟨
    mbqcOriginalRosterCutAt_coherentReference plans hk cap mode (step k),
    mbqcOriginalRosterCutAt_coherentReference_density plans hk cap mode (step k),
    mbqcOriginalRosterCutAt_coherentReference_eq plans hk cap mode (step k)⟩
  have hLaw (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C) :
      X.CoherentReferenceLaw (fun raw => he.symm ▸ laws raw) := by
    subst X
    exact refLaw
  exact hLaw D hCut

/-- The full original charged graph before its terminal response has
one common incoming reference on each fixed public angle word. Its
sum over all uninterrupted original ciphertext paths is exact for
every fixed Fourier choice and every prescribed decoded word. -/
theorem mbqcOriginalRosterCoherentCipherHistory_reference
    {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (decoded : ∀ j, NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans)
    (Ω : Density plans S (physicalReadPathEnd k h)) (hΩ : Ω.PosSemidef) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let advance (j : ℕ) (u : MBQCOriginalRosterCoherentSide n plans S j)
        (raw : R j) (q : NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (b : Bool) :=
      if hj : j < mbqcPlanEdgeRounds plans then
        (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hj cap mode step raw).nextSide (angle j) u q (decoded j) b
      else ⟨0,0,fun _ _ => 0⟩
    ∃ start : Density plans S k, start.PosSemidef ∧ start.trace = Ω.trace ∧
      ∀ (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : MBQCOriginalRosterCoherentSide n plans S k),
      (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
        refMass Ω (p.run m advance k h b u).cipher) = refMass start u.cipher := by
  intro D m R advance
  let pull (j : ℕ) (ρ : Density plans S (j+1)) :=
    if hj : j < mbqcPlanEdgeRounds plans then
      (mbqcOriginalRosterCuts_coherentReferenceLaw (S := S) plans hj cap mode step).pull (angle j) ρ else 0
  refine mbqcOriginalCoherentCipherHistory_pull_reference
    (A := MBQCOriginalRosterBasis plans S) (X := fun j => MBQCOriginalRosterCoherentSide n plans S j)
    (R := R) (Out := Qubits n)
    m (fun _ u => u.cipher) advance k h pull ?_ ?_ Ω hΩ
  · intro j hj hJ ρ hρ
    have ht : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
    simp only [pull,dif_pos ht]
    exact (mbqcOriginalRosterCuts_coherentReferenceLaw (S := S) plans ht cap mode step).density (angle j) ρ hρ
  · intro j hj hJ u b ρ
    have ht : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
    simp only [pull,advance,dif_pos ht]
    exact (mbqcOriginalRosterCuts_coherentReferenceLaw (S := S) plans ht cap mode step).sum_raw
      (angle j) u (decoded j) b ρ

end

end QSampVerif
