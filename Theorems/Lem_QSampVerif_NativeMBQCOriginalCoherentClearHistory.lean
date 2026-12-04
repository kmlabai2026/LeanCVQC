import Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentClearMass
import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterCoherentHistory

set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 9950

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev W (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)

/-- Follow one side along the exact time-varying original measured word,
copied strict row, and one fixed Fourier choice at every physical cut. -/
def nativeOriginalCoherentSidePath {X : ℕ → Type*} (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j))
    (next : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1)) :
    (k h : ℕ) → FutureUseMasks m k h → NativeFramedOutcomes m accept k h →
      MBQCOriginalCopyChoices (fun _ => Bool) k h → X k → X (physicalReadPathEnd k h)
  | _,0,_,_,_,u => u
  | k,h+1,(q,qs),(d,ds),(b,bs),u =>
    nativeOriginalCoherentSidePath m accept next (k+1) h qs ds bs (next k u q d.val b)

/-- A sum over the actual strict private row tape contracts the chosen
original coherent side when every local cut contracts the carried mass.
The public Pauli and Fourier tapes are fixed throughout. -/
theorem nativeOriginalCoherentSidePath_mass_le {X : ℕ → Type*} (m : ℕ → ℕ) (accept : ∀ j, Finset (W m j))
    (next : ∀ j, X j → W m j × W m j → W m j → Bool → X (j+1)) (mass : ∀ j, X j → ℝ)
    (k h : ℕ) (hStep : ∀ j, k ≤ j → j < k+h → ∀ u q b,
      (∑ d ∈ accept j, mass (j+1) (next j u q d b)) ≤ mass j u)
    (q : FutureUseMasks m k h) (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k) :
    (∑ d : NativeFramedOutcomes m accept k h, mass (physicalReadPathEnd k h)
      (nativeOriginalCoherentSidePath m accept next k h q d b u)) ≤ mass k u := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, mass k u) ≤ mass k u
    simp
  | succ h ih =>
    obtain ⟨q,qs⟩ := q
    obtain ⟨b,bs⟩ := b
    let D := NativeFramedOutcomes m accept (k+1) h
    let tail (d : ↥(accept k)) (t : D) := mass (physicalReadPathEnd (k+1) h)
      (nativeOriginalCoherentSidePath m accept next (k+1) h qs t bs (next k u q d.val b))
    change (∑ z : ↥(accept k) × D, tail z.1 z.2) ≤ _
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ d : ↥(accept k), mass (k+1) (next k u q d.val b) := by
        apply Finset.sum_le_sum
        intro d _
        exact ih (k+1) (fun j hj hJ => hStep j (by omega) (by omega)) qs bs (next k u q d.val b)
      _ ≤ _ := by
        rw [Finset.sum_coe_sort (accept k) (fun d => mass (k+1) (next k u q d b))]
        exact hStep k le_rfl (by omega) u q b

private def MBQCOriginalRosterCut.CoherentLaw.HasClearBound {n k : ℕ} {plans : List MBQCCopyPlan}
    {S : Type*} [Fintype S] {s : RoundStep n} {D : MBQCOriginalRosterCut plans S k s}
    {raw : Qubits s.outW.length} (L : D.CoherentLaw raw) : Prop :=
  ∀ a u q b, (∑ d ∈ D.accept, bornWeight (L.nextSide a u q d b).clear) ≤ bornWeight u.clear

private theorem coherentLaw_clearBound {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} [Fintype S]
    {s : RoundStep n} {D E : MBQCOriginalRosterCut plans S k s} {raw : Qubits s.outW.length}
    (h : D = E) (L : E.CoherentLaw raw) (hL : L.HasClearBound) :
    (h.symm ▸ L : D.CoherentLaw raw).HasClearBound := by
  subst E
  exact hL

private theorem mbqcOriginalRosterCoherentLaw_hasClearBound {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : Qubits (step k).outW.length) : (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step raw).HasClearBound := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let E := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hD : D = E := by unfold D E; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let actual : E.CoherentLaw raw := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  have hActual : actual.HasClearBound := mbqcOriginalRosterCutAt_coherent_clear_mass_le plans hk cap mode (step k) raw
  exact coherentLaw_clearBound hD actual hActual

/-- The numerical original charged clear mass contracts across the full
actual roster for each fixed public Pauli tape and fixed original source
Fourier branch, while summing every admitted private decoded history. -/
theorem mbqcOriginalRosterCoherentSidePath_clear_mass_le {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans) (u : MBQCOriginalRosterCoherentSide n plans S k) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (q : FutureUseMasks m k h) (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
      (∑ d : NativeFramedOutcomes m accept k h,
        bornWeight (nativeOriginalCoherentSidePath m accept advance k h q d b u).clear) ≤ bornWeight u.clear := by
  intro D m accept advance q b
  apply nativeOriginalCoherentSidePath_mass_le m accept advance (fun _ u => bornWeight u.clear) k h _ q b u
  intro j hj hJ v p c
  have hCut : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
  have h := mbqcOriginalRosterCoherentLaw_hasClearBound (S := S) plans hCut cap mode step (raw j)
  simp only [advance,mbqcOriginalRosterCoherentAdvance,dif_pos hCut]
  exact h (angle j) v p c

end

end QSampVerif
