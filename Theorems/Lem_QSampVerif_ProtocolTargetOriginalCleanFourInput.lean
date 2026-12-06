import Theorems.Lem_QSampVerif_ProtocolFourOriginalKeptRoots
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestFold

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 15200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open TriorthogonalCCZ HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

private theorem targetOriginalFourRoots_kept {v depth lam : ℕ} {C : TargetCircuit}
    (a : Fin (Width lam C) ⊕ TargetHadamardIndex lam C) :
    let row := targetOriginalFourRoots v depth lam C a
    (protocolPreparationJobs lam C)[row.1] ≠ .ccz ∧ row.2.val = 0 := by
  intro row
  cases a with
  | inl q =>
    have hKind : (protocolPreparationJobs lam C)[row.1] = .zero :=
      (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
    exact ⟨fun h => by rw [hKind] at h; contradiction,rfl⟩
  | inr i =>
    have hKind : (protocolPreparationJobs lam C)[row.1] = .hadamard :=
      (List.getElem?_eq_some_iff.mp
        (targetHadamardRosterJob lam C i.val (targetHadamardOperand i) (targetHadamardOperand_gate i))).choose_spec
    exact ⟨fun h => by rw [hKind] at h; contradiction,rfl⟩

/-- The clean mixed-width Four survivors give the exact zero and H
bank selected by the original target, on the identical prover wires. -/
theorem targetOriginalFourDecorated_roots_eq {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Columns v depth (protocolPreparationJobs lam C)) :
    let F := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    let roots := targetOriginalFourRoots v depth lam C
    (∀ i : FourJobs jobs,
      columns (FourRosterReplay.originalRosterJobIndex jobs i) (FourRosterReplay.originalRosterRootLeaf depth i) =
        F.originalRosterPaddedRoot i) →
    ∀ x : Qubits ambient,
      forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) (FourRosterReplay.decorateRoster columns) x =
        forestSelectedProduct F.originalWirePlacement (fun a => a ∈ Set.range roots) F.preparedLeaf x := by
  intro F jobs roots hRoots x
  unfold forestSelectedProduct
  apply Finset.prod_congr rfl
  intro a ha
  obtain ⟨r,hr⟩ := (@Finset.mem_filter _ (fun a => a ∈ Set.range roots)
    (fun a => Classical.propDecidable (a ∈ Set.range roots)) Finset.univ a).mp ha |>.2
  obtain ⟨hFour,hZero⟩ := targetOriginalFourRoots_kept (v := v) (depth := depth) r
  change roots r = a at hr
  subst a
  unfold forestColumn
  rw [F.originalRosterDecorated_selectedFour columns hRoots _ _ hFour hZero]

/-- The original CCZ block receives the actual untouched leaf
columns and the normalized authenticated Four auxiliaries in its
selected preparation interval. -/
theorem targetOriginalCCZDecorated_blockInput {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : Columns v depth (protocolPreparationJobs lam C)) (i : TargetCCZIndex lam C) :
    let F := B.fourReplay gates reports hSlots
    let jobs := protocolPreparationJobs lam C
    (∀ j : FourJobs jobs,
      columns (FourRosterReplay.originalRosterJobIndex jobs j) (FourRosterReplay.originalRosterRootLeaf depth j) =
        F.originalRosterPaddedRoot j) →
    ∀ x : Qubits ambient,
      targetOriginalCCZBlockColumn B.place (FourRosterReplay.decorateRoster columns) i x =
        forestSelectedProduct B.place (fun a => jobs[a.1] ≠ .ccz ∧ a.2.val = 0 ∧ targetCCZRosterInterval i a.1.val)
          F.preparedLeaf x *
        forestSelectedProduct B.place (fun a => jobs[a.1] = .ccz ∧ targetCCZRosterInterval i a.1.val) columns x := by
  intro F jobs hRoots x
  exact F.originalRosterDecorated_jointProduct columns hRoots (fun a => targetCCZRosterInterval i a.1.val) x

end

end QSampVerif
