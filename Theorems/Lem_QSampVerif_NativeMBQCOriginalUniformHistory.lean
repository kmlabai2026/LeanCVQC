import Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformReference

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Live (plans : List MBQCCopyPlan) (k : ℕ) := ∀ j, MBQCOriginalRosterCopyWords plans k j

/-- A fixed family of references is exactly preserved by the sum over
all the original raw and Pauli refinements of the complete graph. -/
theorem mbqcOriginalCoherentCipherHistory_reference {A X : ℕ → Type*} {R : ℕ → Type}
    [∀ j, Fintype (A j)] [∀ j, Fintype (R j)] {Out : Type*} [Fintype Out]
    (m : ℕ → ℕ) (cipher : ∀ j, X j → Matrix Out (A j) ℂ)
    (next : ∀ j, X j → R j → Word m j × Word m j → Bool → X (j+1))
    (Ω : ∀ j, Matrix (A j) (A j) ℂ) (k h : ℕ)
    (hNext : ∀ j, k ≤ j → j < k+h → ∀ u b,
      (∑ raw : R j, ∑ q : Word m j × Word m j, refMass (Ω (j+1)) (cipher (j+1) (next j u raw q b))) =
        refMass (Ω j) (cipher j u))
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k) :
    (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
      refMass (Ω (physicalReadPathEnd k h)) (cipher _ (p.run m next k h b u))) = refMass (Ω k) (cipher k u) := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω k) (cipher k u)) = _
    exact Fintype.sum_unique _
  | succ h ih =>
    obtain ⟨b,bs⟩ := b
    let Q := Word m k × Word m k
    let Tail := mbqcOriginalCoherentCipherHistory R m (k+1) h
    let eval (front : R k × Q) (tail : Tail) := refMass (Ω (physicalReadPathEnd (k+1) h))
      (cipher _ (tail.run m next (k+1) h bs (next k u front.1 front.2 b)))
    change (∑ p : (R k × Q) × Tail, eval p.1 p.2) = _
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    calc
      _ = ∑ raw : R k, ∑ q : Q, refMass (Ω (k+1)) (cipher (k+1) (next k u raw q b)) := by
        apply Finset.sum_congr rfl
        intro raw _
        apply Finset.sum_congr rfl
        intro q _
        exact ih (k+1) (fun j hj hJ => hNext j (by omega) (by omega)) bs (next k u raw q b)
      _ = _ := hNext k le_rfl (by omega) u b

/-- At every fixed public angle tape and Fourier choice, all complete
original physical graph refinements preserve the exact incoming
maximally mixed live reference and its unchanged external density. -/
theorem mbqcOriginalRosterCoherentCipherHistory_uniformReference {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (decoded : ∀ j, Word (fun r => (mbqcOriginalRosterCuts plans S cap mode step r).width) j)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans) (Ω : Matrix S S ℂ)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h)
    (u : MBQCOriginalRosterCoherentSide n plans S k) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let advance (j : ℕ) (w : MBQCOriginalRosterCoherentSide n plans S j)
        (raw : R j) (q : Word m j × Word m j) (c : Bool) :=
      if hj : j < mbqcPlanEdgeRounds plans then
        (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hj cap mode step raw).nextSide (angle j) w q (decoded j) c
      else ⟨0,0,fun _ _ => 0⟩
    (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
      refMass (liveReference (Live plans (physicalReadPathEnd k h)) Ω) (p.run m advance k h b u).cipher) =
      refMass (liveReference (Live plans k) Ω) u.cipher := by
  intro D m R advance
  refine mbqcOriginalCoherentCipherHistory_reference
    (A := MBQCOriginalRosterBasis plans S) (X := fun j => MBQCOriginalRosterCoherentSide n plans S j)
    (R := R) (Out := Qubits n) m (fun _ w => w.cipher) advance (fun j => liveReference (Live plans j) Ω) k h ?_ b u
  intro j _ hj w c
  have ht : j < mbqcPlanEdgeRounds plans := hj.trans_le hk
  simp only [advance,dif_pos ht]
  exact mbqcOriginalRosterCuts_coherentReference_live plans ht cap mode step (angle j) w (decoded j) c Ω

end

end QSampVerif
