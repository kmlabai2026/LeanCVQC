import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartKet

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16300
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
private abbrev Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (V lam C) (D lam C) ambient)
    (B : TargetAcceptedLayout (V lam C) (D lam C) ambient lam C)
    (hJobs : R.jobs = Jobs lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev LeafColumns := R.Roots → Fin (14^D lam C) → RegisterBasis (V lam C) 3 → ℂ

/-- The job index of the same original unopened leaf in the authenticated graph roster. -/
def originalCCZForestStartJobIndex (j : R.Roots) : Fin (cczRootJobIndices (Jobs lam C)).length :=
  Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hJobs) j

private theorem originalCCZForestStartJobIndex_offset (j : R.Roots) :
    (originalCCZRosterJobIndex (Jobs lam C) (R.originalCCZForestStartJobIndex hJobs j)).val =
      (R.rootAt j).before.length := by
  have h : ∀ (S T : List PreparationTreeKind) (h : S = T) (i : Fin (cczRootJobIndices S).length),
      (cczRootJobIndices T)[Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) h) i] =
        (cczRootJobIndices S)[i] := by
    rintro S _ rfl i
    rfl
  exact (h R.jobs (Jobs lam C) hJobs j).trans (R.rootAt j).prefixLength.symm

/-- All original unopened leaves in the actual ranked graph record have
a normalized factorization with their exact own physical pads. The unit
factors are ideal off the original graph fault set. -/
theorem originalCCZForestStartGraph_leafFactors
    (hPerm : B.perm = flatTrapPermutation R.π)
    (p : Rows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2)
    (clear : Columns (V lam C) (D lam C) (Jobs lam C))
    (fault : R.Roots → Fin (14^D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let split := originalRosterSelectedGraphPadSplit (V lam C) (D lam C) (Jobs lam C)
    let column (j : R.Roots) (l : Fin (14^D lam C)) :=
      let i := R.originalCCZForestStartJobIndex hJobs j
      clear (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)
    (split p).2 = (split F.originalRosterSelectedGraphPadTable).2 →
    (∀ (j : R.Roots) l, fault j l = false →
      let i := originalCCZRosterJobIndex (Jobs lam C) (R.originalCCZForestStartJobIndex hJobs j)
      ∃ c : ℂ, column j l = c • (Jobs lam C)[i].plainResourceColumn (V lam C) (F.originalJobSecret i) B.perm) →
    ∃ (c : R.Roots → Fin (14^D lam C) → ℂ) (leaf : R.LeafColumns),
      R.OriginalCCZForestStartLeafFactors B hJobs hSlots (originalRosterGraphPaddedColumns p clear) c leaf ∧
      ∀ j l, bornWeight (leaf j l) = 1 ∧ ‖c j l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) := by
  intro F split column hSame hClean
  let v := V lam C
  let d := D lam C
  let before (j : R.Roots) := (R.rootAt j).before
  let after (j : R.Roots) := (R.rootAt j).after
  let hChart (j : R.Roots) : Jobs lam C = cczGlobalJobs d (before j) (after j) :=
    hJobs.symm.trans (R.rootAt j).jobsEq
  let P (j : R.Roots) := R.originalCCZReplayBlock B hJobs j
  let pad := R.originalCCZForestLeaf B hJobs
  let cc (j : R.Roots) := originalCCZBlockColumns (hChart j)
    (F.originalRosterAfterFourColumns (originalRosterGraphPaddedColumns p clear))
  have hCode (j : R.Roots) : PreparationTreeKind.reportPerm v (P j).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro b
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have hOne (j : R.Roots) :
      ∃ (c : Fin (14^d) → ℂ) (φ : Fin (14^d) → RegisterBasis v 3 → ℂ), ∀ l,
        bornWeight (φ l) = 1 ∧ ‖c l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → φ l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) ∧
        ∀ a, originalCCZLeafPacketColumn (cc j) l a = c l * originalPaddedChildColumn R.π (pad j l) (φ l) a := by
    let i := R.originalCCZForestStartJobIndex hJobs j
    obtain ⟨c,φ,hφ⟩ := B.originalAfterFour_graphBlockLeafNormalized (hChart j) gates reports hSlots
      i (R.originalCCZForestStartJobIndex_offset hJobs j) p clear (fault j) hSame (hClean j)
    refine ⟨c,φ,fun l => ⟨(hφ l).1,(hφ l).2.1,(hφ l).2.2.1,?_⟩⟩
    intro a
    have h := (hφ l).2.2.2 a
    change originalCCZLeafPacketColumn (cc j) l a =
      c l * originalPaddedChildColumn (PreparationTreeKind.reportPerm v (P j).π) (pad j l) (φ l) a at h
    rw [hCode j] at h
    exact h
  choose c φ hφ using hOne
  exact ⟨c,φ,fun j l => (hφ j l).2.2.2,
    fun j l => ⟨(hφ j l).1,(hφ j l).2.1,(hφ j l).2.2.1⟩⟩

/-- The same unopened graph column gives the same normalized clear
leaf throughout the uniform original physical pad fiber. -/
def originalCCZForestStartGraphLeaf (clear : Columns (V lam C) (D lam C) (Jobs lam C))
    (fault : R.Roots → Fin (14^D lam C) → Bool) (j : R.Roots) (leaf : Fin (14^D lam C)) :
    RegisterBasis (V lam C) 3 → ℂ :=
  let i := R.originalCCZForestStartJobIndex hJobs j
  let a := originalCCZRosterJobIndex (Jobs lam C) i
  originalGraphCCZColumn_unit
    (originalCCZClearPacketColumn _ (originalCCZRosterJobIndex_kind i) (V lam C) R.π
      (clear a (originalCCZRosterLeafIndex (D lam C) i leaf))) (fault j leaf)

/-- The original graph-to-CCZ ciphertext identity uses a canonical
clear input on the same unopened physical key addresses. -/
theorem originalCCZForestStartGraph_leafFactors_unit
    (hPerm : B.perm = flatTrapPermutation R.π)
    (p : Rows (V lam C) (D lam C) (Jobs lam C) → ZMod 2 × ZMod 2)
    (clear : Columns (V lam C) (D lam C) (Jobs lam C))
    (fault : R.Roots → Fin (14^D lam C) → Bool) :
    let F := B.fourReplay gates reports hSlots
    let split := originalRosterSelectedGraphPadSplit (V lam C) (D lam C) (Jobs lam C)
    let column (j : R.Roots) (l : Fin (14^D lam C)) :=
      let i := R.originalCCZForestStartJobIndex hJobs j
      clear (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l)
    let leaf := R.originalCCZForestStartGraphLeaf hJobs clear fault
    (split p).2 = (split F.originalRosterSelectedGraphPadTable).2 →
    (∀ (j : R.Roots) l, fault j l = false →
      let i := originalCCZRosterJobIndex (Jobs lam C) (R.originalCCZForestStartJobIndex hJobs j)
      ∃ c : ℂ, column j l = c • (Jobs lam C)[i].plainResourceColumn (V lam C) (F.originalJobSecret i) B.perm) →
    ∃ c : R.Roots → Fin (14^D lam C) → ℂ,
      R.OriginalCCZForestStartLeafFactors B hJobs hSlots (originalRosterGraphPaddedColumns p clear) c leaf ∧
      ∀ j l, bornWeight (leaf j l) = 1 ∧ ‖c j l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) := by
  intro F split column leaf hSame hClean
  let v := V lam C
  let d := D lam C
  let before (j : R.Roots) := (R.rootAt j).before
  let after (j : R.Roots) := (R.rootAt j).after
  let hChart (j : R.Roots) : Jobs lam C = cczGlobalJobs d (before j) (after j) :=
    hJobs.symm.trans (R.rootAt j).jobsEq
  let P (j : R.Roots) := R.originalCCZReplayBlock B hJobs j
  let pad := R.originalCCZForestLeaf B hJobs
  let cc (j : R.Roots) := originalCCZBlockColumns (hChart j)
    (F.originalRosterAfterFourColumns (originalRosterGraphPaddedColumns p clear))
  have hCode (j : R.Roots) : PreparationTreeKind.reportPerm v (P j).π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro b
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have hOne (j : R.Roots) : ∃ c : Fin (14^d) → ℂ, ∀ l,
        bornWeight (leaf j l) = 1 ∧ ‖c l‖^2 = bornWeight (column j l) ∧
        (fault j l = false → leaf j l = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) ∧
        ∀ a, originalCCZLeafPacketColumn (cc j) l a = c l * originalPaddedChildColumn R.π (pad j l) (leaf j l) a := by
    let i := R.originalCCZForestStartJobIndex hJobs j
    have h := B.originalAfterFour_graphBlockLeafNormalized_unit (hChart j) gates reports hSlots
      i (R.originalCCZForestStartJobIndex_offset hJobs j) p clear (fault j) hSame (hClean j)
    dsimp only at h
    have hReport : PreparationTreeKind.reportPerm v (B.originalCCZBlock (hChart j)).π = R.π := hCode j
    rw [hReport] at h
    exact h
  choose c hφ using hOne
  exact ⟨c,fun j l => (hφ j l).2.2.2,fun j l => ⟨(hφ j l).1,(hφ j l).2.1,(hφ j l).2.2.1⟩⟩

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
