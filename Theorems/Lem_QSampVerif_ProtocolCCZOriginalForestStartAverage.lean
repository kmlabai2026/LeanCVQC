import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestAllStartPads

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 12600
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2

/-- The source graph word and retained Four root word represented by
an original occupied physical pad table at the initial CCZ boundary. -/
def originalGraphFourStartPadEquiv {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C)) :
    (R.originalCCZForestSlots lam C 0 member → Pad (Positions (V lam C))) ≃
      Graph lam C × TargetOriginalFourRootPads (V lam C) lam C :=
  let slot : R.OriginalCCZForestSlot lam C ≃ R.originalCCZForestSlots lam C 0 member :=
    ⟨fun a => ⟨a,by rw [R.originalCCZForestSlots_zero]; trivial⟩,Subtype.val,fun _ => rfl,fun a => Subtype.ext rfl⟩
  (Equiv.arrowCongr slot.symm (Equiv.refl _)).trans
    ((targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)).symm

private theorem average_product_equiv {P U W Y : Type*} [Fintype P] [Fintype U] [Fintype W]
    [AddCommMonoid Y] [Module ℂ Y] (E : P ≃ U × W) (read : U → W → Y) :
    (Fintype.card P : ℂ)⁻¹ • ∑ p : P, read (E p).1 (E p).2 =
      (Fintype.card U : ℂ)⁻¹ • ∑ u : U, (Fintype.card W : ℂ)⁻¹ • ∑ w : W, read u w := by
  let f (p : U × W) := read p.1 p.2
  have h := E.sum_comp f
  have hC := Fintype.card_congr E
  rw [h,hC,Fintype.card_prod,Fintype.sum_prod_type,← Finset.smul_sum,smul_smul]
  rw [Nat.cast_mul,mul_inv_rev,mul_comm ((Fintype.card W : ℂ)⁻¹)]

/-- The uniform original graph and Four-root average becomes exactly
the uniform occupied physical pad average entering Section 10. -/
theorem originalGraphFourStartPadWord_average {ambient lam : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun (V lam C) (D lam C) ambient) (hJobs : R.jobs = Jobs lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C))
    (read : Graph lam C → TargetOriginalFourRootPads (V lam C) lam C → Y) :
    let S := R.originalCCZForestSlots lam C 0 member
    let P := S → Pad (Positions (V lam C))
    let W := TargetOriginalFourRootPads (V lam C) lam C
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P, let w := originalGraphFourStartPadWord R hJobs member p; read w.1 w.2) =
      (Fintype.card (Graph lam C) : ℂ)⁻¹ • ∑ c : Graph lam C, (Fintype.card W : ℂ)⁻¹ • ∑ root : W, read c root := by
  intro S P W
  exact average_product_equiv (originalGraphFourStartPadEquiv R hJobs member) read

end

end QSampVerif.TriorthogonalCCZ
