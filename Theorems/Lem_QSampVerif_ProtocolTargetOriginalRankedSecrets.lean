import Theorems.Lem_QSampVerif_ProtocolNativeDecodedOrderFields
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalPads
import Theorems.Lem_QSampVerif_ProtocolTargetGroupedReadout

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection HNTest.NativeMeasurement
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev OtherJobs (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (Jobs lam C).length // j ∉ Set.range (targetCCZOrderJob lam C)}
private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Colors (lam : ℕ) (C : TargetCircuit) :=
  (j : Fin (Jobs lam C).length) → Qubits ((Jobs lam C)[j].copies (D lam C))
private abbrev Ranks (lam : ℕ) (C : TargetCircuit) :=
  (j : Fin (Jobs lam C).length) → Equiv.Perm (Fin ((Jobs lam C)[j].copies (D lam C)))
private abbrev Extra (lam : ℕ) (C : TargetCircuit) := (Qubits 0 × Qubits 0) × (OtherJobs lam C → Bool) × Colors lam C

/-- Original decoded preparation coins remaining after the shared code and target order have been read. -/
abbrev TargetOriginalRankedBackground (lam : ℕ) (C : TargetCircuit) := Extra lam C × Ranks lam C

private def exactOrderFactors (lam : ℕ) (C : TargetCircuit) :
    PreparationExactCoins (protocolPreparationCoinSlots lam C) ≃ Extra lam C × Orders lam C := by
  let a := protocolPreparationExactCoinFields lam C
  let b := protocolTargetDecodedOrderFields lam C
  let reorder : ((Qubits 0 × Qubits 0) × ((Orders lam C × (OtherJobs lam C → Bool)) × Colors lam C)) ≃
      Extra lam C × Orders lam C :=
    ⟨fun p => ((p.1,p.2.1.2,p.2.2),p.2.1.1),
      fun p => (p.1.1,(p.2,p.1.2.1),p.1.2.2),fun _ => rfl,fun _ => rfl⟩
  exact a.trans (((Equiv.refl _).prodCongr (b.prodCongr (Equiv.refl _))).trans reorder)

private abbrev codeFactors (lam : ℕ) (C : TargetCircuit) : Equiv.Perm (Fin (3*7^V lam C)) ≃ Equiv.Perm (Positions (V lam C)) :=
  (finProdFinEquiv : Positions (V lam C) ≃ Fin (3*7^V lam C)).symm.permCongr

/-- The independent exact original code, target order and live physical pads form the complete target secret. -/
def targetOriginalRankedSecretsEquiv (lam : ℕ) (C : TargetCircuit) :
    Roster lam C × TargetPhysicalPadInput (V lam C) lam C ≃
      TargetOriginalRankedBackground lam C × TargetPhysicalSecrets (V lam C) lam C := by
  let b := (protocolPreparationPermutationFields lam C).trans ((codeFactors lam C).prodCongr (Equiv.refl _))
  let f := (exactOrderFactors lam C).prodCongr b
  let reorder : ((Extra lam C × Orders lam C) × (Equiv.Perm (Positions (V lam C)) × Ranks lam C)) ×
      TargetPhysicalPadInput (V lam C) lam C ≃ TargetOriginalRankedBackground lam C × TargetPhysicalSecrets (V lam C) lam C :=
    ⟨fun p => ((p.1.1.1,p.1.2.2),p.1.2.1,p.1.1.2,p.2),
      fun p => (((p.1.1,p.2.2.1),(p.2.1,p.1.2)),p.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact (f.prodCongr (Equiv.refl _)).trans reorder

/-- The shared code and target order in the new index are exactly those read by the original verifier. -/
theorem targetOriginalRankedSecretsEquiv_encoded (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (r : Roster lam C) (key : TargetPhysicalPadInput (V lam C) lam C) :
    let k := (targetOriginalRankedSecretsEquiv lam C (r,key)).2
    let tape := earlier++List.ofFn (encodePreparationCoins (protocolPreparationCoinSlots lam C)
      (protocolCoinPrecision (protocolScale lam C.encode.length)) r.1 r.2)
    flatTrapPermutation k.1 = protocolPrivatePermutation lam C earlier.length tape ∧
      (∀ i g, k.2.1 (i,g) = targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C earlier.length tape) g) ∧ k.2.2 = key := by
  intro k tape
  refine ⟨?_,fun i g => (protocolTargetDecodedOrderFields_encoded_read lam C earlier r.1 r.2 i g).symm,rfl⟩
  have he := (protocolPreparationPermutationFields_encoded lam C earlier r.1 r.2).symm
  refine Eq.trans ?_ he
  exact (codeFactors lam C).symm_apply_apply _

private theorem uniformBackgroundSecrets {T B K Y : Type*} [Fintype T] [Fintype B] [Fintype K]
    [AddCommMonoid Y] [Module ℂ Y] (E : T ≃ B × K) (f : B → K → Y) :
    (Fintype.card T : ℂ)⁻¹ • ∑ t : T, f (E t).1 (E t).2 =
      (Fintype.card B : ℂ)⁻¹ • ∑ b : B, (Fintype.card K : ℂ)⁻¹ • ∑ k : K, f b k := by
  let g (p : B × K) := f p.1 p.2
  change (Fintype.card T : ℂ)⁻¹ • (∑ t : T, g (E t)) = _
  rw [E.sum_comp g,Fintype.sum_prod_type,Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,
    mul_comm,mul_inv_rev,← smul_smul]
  simp only [g,Finset.smul_sum]

/-- Use the exact ranked roster and final original forest pads as independent background and target secret fields. -/
theorem TriorthogonalCCZ.NativeCCZRun.targetOriginalRankedSecrets_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (hJobs : R.jobs = Jobs lam C) (hDepth : 0 < D lam C)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (D lam C)) :
    let S := R.originalCCZForestSlots lam C R.nodes member
    let _ : Fintype S := R.originalCCZForestSlotsFintype S
    let E := ((Equiv.refl (Roster lam C)).prodCongr (R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member)).trans
      (targetOriginalRankedSecretsEquiv lam C)
    ∀ f : TargetOriginalRankedBackground lam C → TargetPhysicalSecrets (V lam C) lam C → Y,
      (Fintype.card (Roster lam C × (S → Pad (Positions (V lam C)))) : ℂ)⁻¹ • ∑ t, f (E t).1 (E t).2 =
        (Fintype.card (TargetOriginalRankedBackground lam C) : ℂ)⁻¹ • ∑ b : TargetOriginalRankedBackground lam C,
          (Fintype.card (TargetPhysicalSecrets (V lam C) lam C) : ℂ)⁻¹ • ∑ k : TargetPhysicalSecrets (V lam C) lam C, f b k := by
  intro S _ E f
  exact uniformBackgroundSecrets E f

end

end QSampVerif
