import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartDensity
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureStart
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartPadWitness
import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourSeed

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (V lam C))
private abbrev Columns (lam : ℕ) (C : TargetCircuit) := ∀ j : Fin (Jobs lam C).length,
  Fin ((Jobs lam C)[j].realCopies (D lam C)) → (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ

/-- Every genuine admitted original zero boundary has the exact
normalized live forest row for the graph columns and its actual
physical pads, under the same arbitrary ambient ciphertext operator. -/
theorem protocolOriginalForestStartRow
    {Vfy : ClassicalVerifier} {x : Str} {ambient lam start gates reports : ℕ} {C : TargetCircuit}
    {context seed : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (A : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
    (fresh : Fresh lam C) (hSeed : TargetInitialFromViewSpec context seed) (hDepth : 0 < D lam C)
    (hPerm : A.layout.perm = flatTrapPermutation A.run.π)
    (hInitial : A.seed = NativeCCZKeyState.initial ambient A.run.nodes)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (columns : Columns lam C) (fault : Roots A.run → Fin (14^D lam C) → Bool) :
    let v := V lam C
    let d := D lam C
    let B := A.layout
    let R := A.run
    let F := B.fourReplay gates reports slots
    let bank := (targetOriginalFourPadBanksEquiv v d lam C F.originalRosterKeyTape.1).1
    let padded := originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns
    let freshPlace := targetOriginalFreshPacketPlacement B R A.jobs A.roster hDepth A.seed
    let geom := R.targetOriginalCCZForestPlace B A.jobs A.roster hDepth A.seed
    let chart := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 A.member)
    let blank : QState ambient := fun z => if (ambientPacketBasis chart z).2 = (fun _ => false) then 1 else 0
    let weight := R.originalCCZForestStartGraphWeight A.jobs columns
    let leaf := R.originalCCZForestStartGraphLeaf A.jobs columns fault
    let clear (j : Roots R) := Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    fresh = targetOriginalFreshPacketPadEquiv v lam C bank →
    (∀ (j : Roots R) (l : Fin (14^d)), fault j l = false →
      let i := R.originalCCZForestStartJobIndex A.jobs j
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, columns a (originalCCZRosterLeafIndex d i l) =
        c • (Jobs lam C)[a].plainResourceColumn v (F.originalJobSecret a) B.perm) →
    R.OriginalCCZForestClearInvariant fault 0 clear ∧ 0 ≤ weight ∧
    ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
      amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher padded) =
        weight • amplitudeDensity (G *ᵥ R.originalCCZForestPureKet B A.jobs 0 A.member gates reports slots clear
          (A.physicalPad fresh) B.originalTargetCCZOrder freshPlace (fun _ _ => 1) blank) := by
  intro v d B R F bank padded freshPlace geom chart blank weight leaf clear hFresh hClean
  let seedState : NativeCCZKeyState v := NativeCCZKeyState.initial ambient R.nodes
  obtain ⟨initial,_,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v d B.bits B.base ambient B.sourceRounds
    lam C Vfy start B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  have hData := R.originalCCZForestStartGraph_density_unit B A.jobs slots hPerm A.roster hDepth initial columns fault
    (fun q => by
      obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
      exact ⟨L,hBank,hPad⟩) hClean
  let idle (_ : Roots R) (_ : CCZTreeNode d) : RegisterBasis v 3 → ℂ :=
    authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
  have hInvariant := hData.1
  have hWeight := hData.2.1
  have hState := (hData.2.2 A.member).2
  let pad := R.originalCCZForestStartPads B A.jobs slots
  have hPad : A.physicalPad fresh = pad := (congrArg A.physicalPad hFresh).trans (A.physicalPad_start hInitial slots)
  have hKet := R.originalCCZForestStartKet_eq_pure B A.jobs A.roster slots hDepth seedState hPerm A.member leaf idle
  refine ⟨hInvariant,hWeight,?_⟩
  intro n G
  change amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher padded) =
    weight • amplitudeDensity (G *ᵥ R.originalCCZForestPureKet B A.jobs 0 A.member gates reports slots clear
      (A.physicalPad fresh) B.originalTargetCCZOrder (targetOriginalFreshPacketPlacement B R A.jobs A.roster hDepth A.seed)
      (fun _ _ => 1) (fun z => if (ambientPacketBasis (R.originalCCZForestPlaceOn
        (R.targetOriginalCCZForestPlace B A.jobs A.roster hDepth A.seed) (R.originalCCZForestSlots lam C 0 A.member)) z).2 =
          (fun _ => false) then 1 else 0))
  rw [hPad,hInitial]
  exact (hState n G).trans (congrArg (fun ψ : QState ambient => weight • amplitudeDensity (G *ᵥ ψ)) hKet)

/-- The original graph leaf weight depends only on its graph columns
on the fixed original job ledger. It is the same for all original pad
and selector realizations of that starting row. -/
theorem originalForestStartGraphWeight_eq {ambient lam : ℕ} {C : TargetCircuit}
    (R T : NativeCCZRun (V lam C) (D lam C) ambient)
    (hR : R.jobs = Jobs lam C) (hT : T.jobs = Jobs lam C) (columns : Columns lam C) :
    R.originalCCZForestStartGraphWeight hR columns = T.originalCCZForestStartGraphWeight hT columns := by
  let E : Roots R ≃ Roots T := finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) (hR.trans hT.symm))
  let f (j : Roots T) :=
    ∏ l : Fin (14^D lam C), let i := T.originalCCZForestStartJobIndex hT j
      bornWeight (columns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l))
  have hf (j : Roots R) : R.originalCCZForestStartJobIndex hR j = T.originalCCZForestStartJobIndex hT (E j) :=
    Fin.ext rfl
  change (∏ j : Roots R, ∏ l : Fin (14^D lam C), let i := R.originalCCZForestStartJobIndex hR j
    bornWeight (columns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l))) =
      ∏ j : Roots T, f j
  refine (Finset.prod_congr rfl (fun j _ => ?_)).trans (E.prod_comp f)
  let g (i : Fin (cczRootJobIndices (Jobs lam C)).length) :=
    ∏ l : Fin (14^D lam C),
      bornWeight (columns (originalCCZRosterJobIndex (Jobs lam C) i) (originalCCZRosterLeafIndex (D lam C) i l))
  exact congrArg g (hf j)

/-- Matching original job addresses, code, and fault flag identify
the canonical clear input on any two initial physical pad realizations. -/
theorem originalForestStartGraphLeaf_eq {ambient lam : ℕ} {C : TargetCircuit}
    (R T : NativeCCZRun (V lam C) (D lam C) ambient)
    (hR : R.jobs = Jobs lam C) (hT : T.jobs = Jobs lam C) (hCode : R.π = T.π) (columns : Columns lam C)
    (fR : Roots R → Fin (14^D lam C) → Bool) (fT : Roots T → Fin (14^D lam C) → Bool)
    (j : Roots R) (k : Roots T) (hRoot : j.val = k.val) (l : Fin (14^D lam C)) (hFault : fR j l = fT k l) :
    R.originalCCZForestStartGraphLeaf hR columns fR j l = T.originalCCZForestStartGraphLeaf hT columns fT k l := by
  let f (π : Equiv.Perm (Positions (V lam C))) (i : Fin (cczRootJobIndices (Jobs lam C)).length) (fault : Bool) :=
    let a := originalCCZRosterJobIndex (Jobs lam C) i
    originalGraphCCZColumn_unit
      (originalCCZClearPacketColumn _ (originalCCZRosterJobIndex_kind i) (V lam C) π
        (columns a (originalCCZRosterLeafIndex (D lam C) i l))) fault
  have hIndex : R.originalCCZForestStartJobIndex hR j = T.originalCCZForestStartJobIndex hT k := Fin.ext hRoot
  change f R.π (R.originalCCZForestStartJobIndex hR j) (fR j l) =
    f T.π (T.originalCCZForestStartJobIndex hT k) (fT k l)
  rw [hCode,hIndex,hFault]

end

end QSampVerif.HNTest.NativeMeasurement
