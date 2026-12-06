import Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralCutoff

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev Depth (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Copies (lam : ℕ) (C : TargetCircuit) (j : Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (Depth lam C)
private abbrev Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)

private theorem liveReference_submatrix_prod {A B S : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : A ≃ B) (Ω : Matrix S S ℂ) :
    (liveReference A Ω).submatrix (E.prodCongr (Equiv.refl S)).symm (E.prodCongr (Equiv.refl S)).symm =
      liveReference B Ω := by
  ext ⟨a,r⟩ ⟨b,s⟩
  change liveReference A Ω (E.symm a,r) (E.symm b,s) = liveReference B Ω (a,r) (b,s)
  simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    E.symm.injective.eq_iff,Fintype.card_congr E]

/-- A common physical source rectangle pays exactly the same reference
mass before and after replacing a ranked job's selected copies and
trap colors. The carried source spectator is the same dyad. -/
theorem originalRankedGraphLiteralReference_geometry {p q : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S] {n : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (Ω : Matrix S S ℂ)
    (G : Matrix (Qubits n) (MBQCOriginalRosterBasis q S 0) ℂ) :
    refMass (liveReference (Live p) Ω) (G.submatrix id (mbqcOriginalRosterGeometryBasis h S 0)) =
      refMass (liveReference (Live q) Ω) G := by
  rw [refMass_reindex_columns]
  unfold mbqcOriginalRosterGeometryBasis
  rw [liveReference_submatrix_prod]

/-- Combine every literal first-high job fiber at the original strict
cutoff. The finite mean here is the whole original decoded ranked
roster, and the charge uses the common incoming source reference. -/
theorem originalRankedGraphLiteralFirstHigh_le {Raw O : Type*} [Fintype Raw] [Fintype O]
    (lam : ℕ) (C : TargetCircuit)
    (row : Roster lam C → Raw → O → ℂ)
    (hRow : ∀ x f o, row x f o = ((row x f o).re : ℂ) ∧ 0 ≤ (row x f o).re)
    (high : Jobs lam C → Roster lam C → Raw → Bool)
    (weight mass : ℝ) (hWeight : 0 ≤ weight) (hMass : 0 ≤ mass) (cutoff : ℕ) :
    let one (j : Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :=
      ∑ f : Raw, ((Copies lam C j).factorial : ℂ)⁻¹ •
        ∑ k : Equiv.Perm (Fin (Copies lam C j)), ((2 : ℂ)^(Copies lam C j))⁻¹ •
          ∑ c : Qubits (Copies lam C j),
            let x := (originalRankedJobFiber lam C j).symm (bg,k,c)
            if high j x f then (weight : ℂ) • row x f else 0
    (∀ j bg, acceptedL1 (one j bg) ≤ weight*((3/4 : ℝ)^(cutoff+1)*mass)) →
    acceptedL1 ((Fintype.card (Roster lam C) : ℂ)⁻¹ • ∑ x : Roster lam C, ∑ f : Raw,
      if ∃ j, high j x f = true then (weight : ℂ) • row x f else 0) ≤
      ((protocolPreparationJobs lam C).length : ℝ)*Real.exp (-(cutoff : ℝ)/16)*(weight*mass) := by
  intro one hOne
  let b := weight*((3/4 : ℝ)^(cutoff+1)*mass)
  have hUnion := originalAcceptedGraphHigh_fullRoster_le lam C row (fun _ => weight) (fun _ => hWeight) hRow
    high (fun _ _ => b) hOne
  refine hUnion.trans ?_
  have hBackground (j : Jobs lam C) :
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * (∑ _ : OriginalRankedJobBackground lam C j, b) = b := by
    let rank (i : {i : Jobs lam C // i ≠ j}) := Equiv.refl (Fin (Copies lam C i.val))
    let back : OriginalRankedJobBackground lam C j :=
      ((fun _ => false,fun _ => false),fun _ => false,Equiv.refl _,rank,fun _ _ => false)
    have hCard : (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨back⟩).ne'
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hCard,one_mul]
  rw [show (∑ j : Jobs lam C,
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * (∑ _ : OriginalRankedJobBackground lam C j, b)) =
      ∑ _ : Jobs lam C, b from Finset.sum_congr rfl (fun j _ => hBackground j)]
  have hJobs : Fintype.card (Jobs lam C) = (protocolPreparationJobs lam C).length := Fintype.card_fin _
  simp only [Finset.sum_const,Finset.card_univ,hJobs,nsmul_eq_mul]
  have hFactor : (3/4 : ℝ)^(cutoff+1) ≤ Real.exp (-(cutoff : ℝ)/16) :=
    originalRankedGraphHigh_exponential cutoff
  calc
    _ = ((protocolPreparationJobs lam C).length : ℝ)*(3/4 : ℝ)^(cutoff+1)*(weight*mass) := by unfold b; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hFactor (by positivity)) (mul_nonneg hWeight hMass)

end

end QSampVerif.HNTest.NativeMeasurement
