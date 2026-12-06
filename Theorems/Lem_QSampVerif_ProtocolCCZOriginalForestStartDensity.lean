import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGraph

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14700
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection
open CCZGlobalPreparationLayout TargetAcceptedLayout HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev LeafColumns := R.Roots → Fin (14^D lam C) → RegisterBasis (V lam C) 3 → ℂ

/-- The Born weight removed when normalizing all original unopened CCZ leaves. -/
def originalCCZForestStartGraphWeight (clear : Columns (V lam C) (D lam C) (Jobs lam C)) : ℝ :=
  ∏ j : R.Roots, ∏ l : Fin (14^D lam C),
    let i := R.originalCCZForestStartJobIndex hJobs j
    bornWeight (clear (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l))

/-- The normalized unopened leaves initialize the original clear forest invariant. -/
theorem originalCCZForestClearInvariant_zero
    (fault : R.Roots → Fin (14^D lam C) → Bool) (leaf : R.LeafColumns)
    (hLeaf : ∀ j l, bornWeight (leaf j l) = 1 ∧
      (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) :
    R.OriginalCCZForestClearInvariant fault 0
      (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) := by
  intro j a ha
  have hPrefix : R.originalCCZTreePrefix 0 j = [] := by simp [originalCCZTreePrefix]
  rw [hPrefix,cczLiveSources_nil] at ha
  obtain ⟨l,_,hl⟩ := Finset.mem_map.mp ha
  cases hl
  exact hLeaf j l

private theorem originalForestStart_amplitudeScale {A : Type*} (c : ℂ) (x : A → ℂ) :
    amplitudeDensity (c • x) = (‖c‖^2 : ℝ) • amplitudeDensity x := by
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,Pi.smul_apply,
    smul_eq_mul,star_mul,Complex.real_smul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

/-- The normalized clear part entering the original forest depends on
the graph column and its original fault flag. The retained physical
pads apply only in the subsequent padded density. -/
theorem originalCCZForestStartGraph_density_unit
    (hPerm : B.perm = flatTrapPermutation R.π)
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C)
    (initial : RegisterKeys (V lam C) (Width lam C))
    (clear : Columns (V lam C) (D lam C) (Jobs lam C)) (fault : R.Roots → Fin (14^D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let p := F.originalRosterSelectedGraphPadTable
    let cols := originalRosterGraphPaddedColumns p clear
    let seed := NativeCCZKeyState.initial ambient R.nodes
    let keys (j : R.Roots) := Sum.elim (R.originalCCZForestLeaf B hJobs j) (fun _ => fun _ => ⟨0,0⟩)
    let leaf := R.originalCCZForestStartGraphLeaf hJobs clear fault
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    (∀ (j : R.Roots) (l : Fin (14^D lam C)), fault j l = false →
      let i := R.originalCCZForestStartJobIndex hJobs j
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, clear a (originalCCZRosterLeafIndex (D lam C) i l) =
        c • (Jobs lam C)[a].plainResourceColumn (V lam C) (F.originalJobSecret a) B.perm) →
    R.OriginalCCZForestClearInvariant fault 0
        (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      0 ≤ R.originalCCZForestStartGraphWeight hJobs clear ∧
      ∀ (member : R.Roots → CCZPublicMembers (D lam C)),
        R.OriginalCCZForestFrontier B hJobs member keys 0 seed ∧
        ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
          amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher cols) =
            (R.originalCCZForestStartGraphWeight hJobs clear) •
              amplitudeDensity (G *ᵥ R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth seed leaf) := by
  intro F plans p cols seed keys leaf hInitial hClean
  obtain ⟨c,hFactors,hUnit⟩ :=
    R.originalCCZForestStartGraph_leafFactors_unit B hJobs hSlots hPerm p clear fault rfl hClean
  have hInvariant := R.originalCCZForestClearInvariant_zero fault leaf
    (fun j l => ⟨(hUnit j l).1,(hUnit j l).2.2⟩)
  have hWeight : ‖∏ j, ∏ l, c j l‖^2 = R.originalCCZForestStartGraphWeight hJobs clear := by
    simp only [originalCCZForestStartGraphWeight,norm_prod,← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun l _ => (hUnit j l).2.1))
  refine ⟨hInvariant,by rw [← hWeight]; exact sq_nonneg _,?_⟩
  intro member
  refine ⟨R.originalCCZForestFrontier_initial B hJobs member keys (fun _ _ _ => rfl),?_⟩
  intro n G
  have hStart := R.originalCCZForestStartKet_eq B hJobs hSlots member hRoster hDepth seed
    hPerm initial cols c leaf hFactors hInitial
  rw [hStart,Matrix.mulVec_smul,originalForestStart_amplitudeScale,hWeight]

/-- Every admitted post-Four pure row enters the original CCZ forest
with its exact original live key state, original normalized clear
factors, and the literal graph leaf weight. This equality holds for
the same arbitrary ciphertext operator and any public member schedule. -/
theorem originalCCZForestStartGraph_density
    (hPerm : B.perm = flatTrapPermutation R.π)
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C)
    (initial : RegisterKeys (V lam C) (Width lam C))
    (clear : Columns (V lam C) (D lam C) (Jobs lam C)) (fault : R.Roots → Fin (14^D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    let p := F.originalRosterSelectedGraphPadTable
    let cols := originalRosterGraphPaddedColumns p clear
    let seed := NativeCCZKeyState.initial ambient R.nodes
    let keys (j : R.Roots) := Sum.elim (R.originalCCZForestLeaf B hJobs j) (fun _ => fun _ => ⟨0,0⟩)
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    (∀ (j : R.Roots) (l : Fin (14^D lam C)), fault j l = false →
      let i := R.originalCCZForestStartJobIndex hJobs j
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, clear a (originalCCZRosterLeafIndex (D lam C) i l) =
        c • (Jobs lam C)[a].plainResourceColumn (V lam C) (F.originalJobSecret a) B.perm) →
    ∃ leaf : R.LeafColumns,
      R.OriginalCCZForestClearInvariant fault 0
        (fun j => Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))) ∧
      0 ≤ R.originalCCZForestStartGraphWeight hJobs clear ∧
      ∀ (member : R.Roots → CCZPublicMembers (D lam C)),
        R.OriginalCCZForestFrontier B hJobs member keys 0 seed ∧
        ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
          amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher cols) =
            (R.originalCCZForestStartGraphWeight hJobs clear) •
              amplitudeDensity (G *ᵥ R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth seed leaf) := by
  intro F plans p cols seed keys hInitial hClean
  exact ⟨R.originalCCZForestStartGraphLeaf hJobs clear fault,
    R.originalCCZForestStartGraph_density_unit B hJobs hSlots hPerm hRoster hDepth initial clear fault hInitial hClean⟩

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
