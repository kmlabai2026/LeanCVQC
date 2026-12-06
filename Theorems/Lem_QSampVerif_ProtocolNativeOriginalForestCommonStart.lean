import Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestStartRow
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureTransport
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGeometry
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPadFibre
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRecordedPad

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection FourRosterReplay CCZGlobalPreparationLayout
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Columns (lam : ℕ) (C : TargetCircuit) := ∀ j : Fin (Jobs lam C).length,
  Fin ((Jobs lam C)[j].realCopies (D lam C)) → (Fin ((Jobs lam C)[j].resourceRows (V lam C)) → ZMod 2) → ℂ

private theorem physicalPad_atStart
    {Vfy : ClassicalVerifier} {x : Str} {ambient lam start gates reports : ℕ} {C : TargetCircuit}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (A : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
    (L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy x start gates reports split tracks lam C)
    (p : A.run.originalCCZForestSlots lam C 0 A.member → Pad (Positions (V lam C))) :
    let W := L.witness p
    let t := A.run.originalCCZForestSlotTransport (lam := lam) (C := C) W.run (A.jobs.trans W.jobs.symm)
    W.physicalPad (L.fresh p) = occupiedPadValue p ∘ t.symm := by
  intro W t
  funext a
  let b := t.symm a
  have hb : b ∈ A.run.originalCCZForestSlots lam C 0 A.member := by
    rw [A.run.originalCCZForestSlots_zero]
    trivial
  let s : A.run.originalCCZForestSlots lam C 0 A.member := ⟨b,hb⟩
  have h := L.pad p s
  change W.physicalPad (L.fresh p) (t b) = p s at h
  change W.physicalPad (L.fresh p) a = occupiedPadValue p b
  exact (congrArg (W.physicalPad (L.fresh p)) (t.apply_symm_apply a).symm).trans
    (h.trans (occupiedPadValue_at p s).symm)

/-- The admitted original Four output enters the original CCZ fold on
one canonical clear leaf table, the actual whole-forest occupied pad
word, and exactly its original ambient ciphertext row. -/
theorem protocolOriginalForestStartRow_common
    {Vfy : ClassicalVerifier} {x : Str} {ambient lam start gates reports : ℕ} {C : TargetCircuit}
    {context seed : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (A : OriginalCCZBoundaryRealization (V lam C) (D lam C) ambient lam C Vfy x start gates reports 0 split tracks)
    (L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy x start gates reports split tracks lam C)
    (p : A.run.originalCCZForestSlots lam C 0 A.member → Pad (Positions (V lam C)))
    (hSeed : TargetInitialFromViewSpec context seed) (hDepth : 0 < D lam C)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)
    (columns : Columns lam C) (fault : Roots A.run → Fin (14^D lam C) → Bool)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) :
    let R := A.run
    let W := L.witness p
    let T := W.run
    let e := R.originalCCZRootIndexEquiv T (A.jobs.trans W.jobs.symm)
    let F := W.layout.fourReplay gates reports slots
    let fresh := targetOriginalFreshPacketPlacement A.layout R A.jobs A.roster hDepth A.seed
    let geom := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
    let chart := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 A.member)
    let blank : QState ambient := fun z => if (ambientPacketBasis chart z).2 = (fun _ => false) then 1 else 0
    let padded := originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns
    let weight := R.originalCCZForestStartGraphWeight A.jobs columns
    let leaf := R.originalCCZForestStartGraphLeaf A.jobs columns fault
    let clear (j : Roots R) := Sum.elim (leaf j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    R.SuffixGeometryOn T 0 →
    W.layout.place = A.layout.place →
    W.layout.perm = flatTrapPermutation T.π →
    W.layout.originalTargetCCZOrder = order →
    L.fresh p = targetOriginalFreshPacketPadEquiv (V lam C) lam C
      (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1 →
    (∀ (j : Roots T) (l : Fin (14^D lam C)), fault (e.symm j) l = false →
      let i := T.originalCCZForestStartJobIndex W.jobs j
      let a := originalCCZRosterJobIndex (Jobs lam C) i
      ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (D lam C) i l) = c •
        (Jobs lam C)[a].plainResourceColumn (V lam C) (F.originalJobSecret a) W.layout.perm) →
    R.OriginalCCZForestClearInvariant fault 0 clear ∧ 0 ≤ weight ∧
    ∀ (n : ℕ) (G : Matrix (Qubits n) (Qubits ambient) ℂ),
      amplitudeDensity (G *ᵥ F.originalRosterAfterFourCCZDecoratedCipher padded) =
        weight • amplitudeDensity (G *ᵥ R.originalCCZForestPureKet W.layout A.jobs 0 A.member gates reports slots clear
          (occupiedPadValue p) order fresh (fun _ _ => 1) blank) := by
  intro R W T e F fresh geom chart blank padded weight leaf clear hGeometry hPlace hPerm hOrder hFresh hClean
  let marked : Roots T → Fin (14^D lam C) → Bool := fault ∘ e.symm
  let leafT := T.originalCCZForestStartGraphLeaf W.jobs columns marked
  let idle (_ : CCZTreeNode (D lam C)) := authenticatedMagicColumn (v := V lam C) (Equiv.refl _) (fun _ : Fin 3 => ⟨0,0⟩)
  let clearT (j : Roots T) : MagicSource (D lam C) → RegisterBasis (V lam C) 3 → ℂ := Sum.elim (leafT j) idle
  have hClear : clear ∘ e.symm = clearT := by
    funext j a
    cases a with
    | inl l =>
      exact originalForestStartGraphLeaf_eq R T A.jobs W.jobs hGeometry.perm columns fault marked (e.symm j) j rfl l rfl
    | inr n => rfl
  have hWeight := originalForestStartGraphWeight_eq R T A.jobs W.jobs columns
  have hInitial := W.initialSeed
  obtain ⟨hInv,hNonneg,hDensity⟩ :=
    protocolOriginalForestStartRow W (L.fresh p) hSeed hDepth hPerm hInitial slots columns marked hFresh hClean
  have hCommonInv : R.OriginalCCZForestClearInvariant fault 0 clear := by
    intro j a ha
    have hPrefix : T.originalCCZTreePrefix 0 (e j) = R.originalCCZTreePrefix 0 j := rfl
    have hRow : clearT (e j) a = clear j a :=
      (congrFun (congrFun hClear (e j)) a).symm.trans (congrArg (fun t => clear t a) (e.symm_apply_apply j))
    have hMark : marked (e j) = fault j := congrArg fault (e.symm_apply_apply j)
    have h : nativePlainMass (clearT (e j) a) = 1 ∧
        (Sum.elim (marked (e j)) (originalCCZPropagatedFault (marked (e j))) a = false →
          clearT (e j) a = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) :=
      hInv (e j) a (hPrefix.symm ▸ ha)
    rw [hRow,hMark] at h
    exact h
  let geomT := T.targetOriginalCCZForestPlace W.layout W.jobs W.roster hDepth W.seed
  let chartT := T.originalCCZForestPlaceOn geomT (T.originalCCZForestSlots lam C 0 W.member)
  let blankT : QState ambient := fun z => if (ambientPacketBasis chartT z).2 = (fun _ => false) then 1 else 0
  let freshT := targetOriginalFreshPacketPlacement W.layout T W.jobs W.roster hDepth W.seed
  have hPlaceFresh : fresh = freshT := A.startFreshPlacement_eq W hDepth hPlace.symm hGeometry
  have hBlank : blank = blankT := A.startBlank_eq W hDepth hPlace.symm slots
  have hPad := physicalPad_atStart A L p
  have hTransport := R.originalCCZForestPureKet_transport T W.layout A.jobs W.jobs
    (show R.SuffixGeometryOn T (0*cczDistillationNodeRounds) from hGeometry) A.member gates reports slots clear
      (occupiedPadValue p) order fresh (fun _ _ => 1) blank
  have hKet :
      R.originalCCZForestPureKet W.layout A.jobs 0 A.member gates reports slots clear
        (occupiedPadValue p) order fresh (fun _ _ => 1) blank =
      T.originalCCZForestPureKet W.layout W.jobs 0 W.member gates reports slots clearT
        (W.physicalPad (L.fresh p)) W.layout.originalTargetCCZOrder freshT (fun _ _ => 1) blankT := by
    refine hTransport.trans ?_
    rw [hClear,← hPad,← hOrder,hPlaceFresh,hBlank]
    exact T.originalCCZForestPureKet_startMembers W.layout W.jobs (A.member ∘ e.symm) W.member gates reports slots clearT
      (W.physicalPad (L.fresh p)) W.layout.originalTargetCCZOrder freshT (fun _ _ => 1) blankT
  have hPos : 0 ≤ weight := (congrArg (fun w : ℝ => 0 ≤ w) hWeight.symm).mp hNonneg
  refine ⟨hCommonInv,hPos,?_⟩
  intro n G
  exact (hDensity n G).trans (congrArg₂ (fun (a : ℝ) (ψ : QState ambient) => a • amplitudeDensity (G *ᵥ ψ))
    hWeight.symm hKet.symm)

end

end QSampVerif.HNTest.NativeMeasurement
