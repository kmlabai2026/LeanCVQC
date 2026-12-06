import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartFour
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalGraphCCZNormalized

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 15700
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

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev LeafColumns := R.Roots → Fin (14^D lam C) → RegisterBasis (V lam C) 3 → ℂ

variable (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (V lam C) ≤ gates ∧ 3*k.resourceRows (V lam C) ≤ reports)

/-- The combined original pad table before any Section 10 packet has been opened. -/
def originalCCZForestStartPads : R.OriginalCCZForestSlot lam C → Pad (Positions (V lam C)) :=
  let F := B.fourReplay gates reports hSlots
  let bank := (targetOriginalFourPadBanksEquiv (V lam C) (D lam C) lam C F.originalRosterKeyTape.1).1
  targetOriginalForestPhysicalPadEquiv R (R.originalCCZForestLeaf B hJobs,bank,R.originalCCZForestAux B hJobs)

variable (member : R.Roots → CCZPublicMembers (D lam C))
    (hRoster : B.roster = R.roster) (hDepth : 0 < D lam C) (s : NativeCCZKeyState (V lam C))

/-- The normalized original initial forest state in its actual physical chart. -/
def originalCCZForestStartKet (leaf : R.LeafColumns) : QState ambient :=
  let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
  let start := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
  let E := R.originalCCZForestStartIndex (lam := lam) (C := C) member
  let k r := R.originalCCZForestStartPads B hJobs hSlots (R.originalCCZForestStartGroupEquiv (E.symm r))
  let φ := R.originalCCZForestStartClearProduct member
    (R.originalCCZForestStartPreparedGroup B hJobs gates reports hSlots leaf B.originalTargetCCZOrder)
  fun x => (packetBankPadMatrix R.π k *ᵥ φ) (ambientPacketBasis start x).1 *
    (if (ambientPacketBasis start x).2 = (fun _ => false) then 1 else 0)

/-- How a prescribed unnormalized original graph leaf is represented at the
entry to the joint Section 10 forest. -/
def OriginalCCZForestStartLeafFactors (columns : Columns (V lam C) (D lam C) (Jobs lam C))
    (c : R.Roots → Fin (14^D lam C) → ℂ) (leaf : R.LeafColumns) : Prop :=
  let F := B.fourReplay gates reports hSlots
  ∀ (j : R.Roots) (l : Fin (14^D lam C)) (a : RegisterBasis (V lam C) 3),
    let hChart := hJobs.symm.trans (R.rootAt j).jobsEq
    originalCCZLeafPacketColumn (originalCCZBlockColumns hChart (F.originalRosterAfterFourColumns columns)) l a =
      c j l * originalPaddedChildColumn R.π (R.originalCCZForestLeaf B hJobs j l) (leaf j l) a

private theorem startKet_prod_reorder {J L N A Q H I : Type*}
    [Fintype J] [Fintype L] [Fintype N] [Fintype A] [Fintype Q] [Fintype H] [Fintype I]
    (e : I ≃ J) (c x : J → L → ℂ) (y : J → N → A → ℂ) (k : Q ⊕ H → ℂ) (a : I → ℂ) :
    ((∏ i, k i) *
      ∏ i : I, ((∏ l, c (e i) l * x (e i) l) * (∏ n, ∏ u, y (e i) n u)) * a i) =
    (∏ j, ∏ l, c j l) *
      ∏ g : ((J × L) ⊕ (J × N × A)) ⊕ ((Q ⊕ H) ⊕ I),
        Sum.elim (Sum.elim (fun p : J × L => x p.1 p.2) (fun p : J × N × A => y p.1 p.2.1 p.2.2))
          (Sum.elim k a) g := by
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  rw [e.prod_comp (fun j => ∏ l, c j l),e.prod_comp (fun j => ∏ l, x j l),
    e.prod_comp (fun j => ∏ n, ∏ u, y j n u)]
  ac_rfl

/-- The actual post-Four decorated state feeds the entire original
joint forest with one product of incoming graph leaf scales. No
packet order or original pad is replaced. -/
theorem originalCCZForestStartKet_eq
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (V lam C) (Width lam C))
    (columns : Columns (V lam C) (D lam C) (Jobs lam C))
    (c : R.Roots → Fin (14^D lam C) → ℂ) (leaf : R.LeafColumns)
    (hFactors : R.OriginalCCZForestStartLeafFactors B hJobs hSlots columns c leaf) :
    let plans := preparationRosterPlans (V lam C) (D lam C) B.bits B.perm (Jobs lam C) B.tapes
    (∀ q : Fin (Width lam C), ∃ (L : PreparationLeafPlacement .zero (V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (V lam C))
        (L.distillationBank B.keys) 0 (D lam C) ⟨0,by decide⟩) →
    (B.fourReplay gates reports hSlots).originalRosterAfterFourCCZDecoratedCipher columns =
      (∏ j, ∏ l, c j l) • R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf := by
  intro plans hInitial
  funext x
  let v := V lam C
  let depth := D lam C
  let F := B.fourReplay gates reports hSlots
  let after := F.originalRosterAfterFourColumns columns
  let e := targetOriginalCCZRootEquiv R hJobs
  let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
  let pad := R.originalCCZForestStartPads B hJobs hSlots
  let group := R.originalCCZForestStartCipherGroup B hJobs gates reports hSlots leaf B.originalTargetCCZOrder fresh pad x
  let blank := F.originalRosterAfterFourCCZBlank x
  let a (i : TargetCCZIndex lam C) := group (.inr (.inr i))
  let k (i : Fin (Width lam C) ⊕ TargetHadamardIndex lam C) := group (.inr (.inl i))
  let l (j : R.Roots) (b : Fin (14^depth)) := group (.inl (.inl (j,b)))
  let node (j : R.Roots) (n : CCZTreeNode depth) (w : CCZPreparedAuxJob) := group (.inl (.inr (j,n,w)))
  have hAux (j : R.Roots) n (p : CCZNodeAuxPacket) : pad (.inl (j,.inr (n,p))) =
      (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inr (n,p)) B.keyDigits := rfl
  have hProduct := R.originalCCZForestStartPreparedProduct_cipher B hJobs hRoster hPerm member
    gates reports hSlots leaf B.originalTargetCCZOrder fresh
    (targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s) pad hAux x
  have hBlank := R.targetOriginalCCZForestStart_blank hJobs member B hRoster hDepth s hSlots x
  have hKet : (R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf) x =
      (∏ p, group p) * blank := by
    unfold originalCCZForestStartKet
    rw [← hBlank]
    exact congrArg (· * blank) hProduct
  have hGroupFour :
      forestSelectedProduct F.originalWirePlacement (fun z => z ∈ Set.range (targetOriginalFourRoots v depth lam C))
        F.preparedLeaf x = ∏ i, k i :=
    originalCCZForestStart_targetFresh_four B R hJobs hRoster hDepth s hSlots hPerm initial x hInitial
  have hRoot (i : TargetCCZIndex lam C) :
      targetOriginalCCZBlockColumn B.place (decorateRoster after) i x =
        ((∏ b, c (e i) b * l (e i) b) * (∏ n, ∏ w, node (e i) n w)) * a i := by
    let j := e i
    let hChart := hJobs.symm.trans (R.rootAt j).jobsEq
    let P := R.originalCCZReplayBlock B hJobs j
    obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i R hJobs
    have hBlock := B.originalCCZBlock_arbitraryInput hChart gates reports hSlots i hStart hEnd after
      (F.originalRosterAfterFourColumns_root columns) x
    have hFresh : P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x = a i :=
      originalCCZForestStart_targetFresh_bank_ccz B R hJobs hRoster hDepth s hSlots hPerm initial i x hInitial
    have hLeaves :
        (∏ b : Fin (14^depth), originalCCZLeafPacketColumn (originalCCZBlockColumns hChart after) b
          (fun r => P.decoderPacketReport x (.inl (b,r)))) =
          ∏ b, c j b * l j b := by
      apply Finset.prod_congr rfl
      intro b _
      exact hFactors j b _
    change targetOriginalCCZBlockColumn B.place (decorateRoster after) i x =
      ((∏ b, c j b * l j b) * (∏ n, ∏ w, node j n w)) * a i
    exact hBlock.trans (congrArg₂ (· * ·) (congrArg (· * (∏ n, ∏ w, node j n w)) hLeaves) hFresh)
  have hWhole := targetOriginalForest_partition B.place (decorateRoster after) x
  change forestSelectedProduct F.originalWirePlacement isPreparedLeaf (decorateRoster after) x =
    forestSelectedProduct F.originalWirePlacement (fun z => z ∈ Set.range (targetOriginalFourRoots v depth lam C))
      (decorateRoster after) x * ∏ i : TargetCCZIndex lam C, targetOriginalCCZBlockColumn B.place (decorateRoster after) i x at hWhole
  rw [targetOriginalFourDecorated_roots_eq B hSlots after (F.originalRosterAfterFourColumns_root columns) x,hGroupFour] at hWhole
  have hS := F.originalRosterAfterFourCCZDecoratedCipher_forest columns x
  change F.originalRosterAfterFourCCZDecoratedCipher columns x =
    (∏ j, ∏ b, c j b) * R.originalCCZForestStartKet B hJobs hSlots member hRoster hDepth s leaf x
  rw [hS,hWhole,hKet]
  rw [Finset.prod_congr rfl (fun i _ => hRoot i),startKet_prod_reorder e c l node k a]
  refine (mul_assoc _ _ _).trans ?_
  apply congrArg (fun z : ℂ => (∏ j, ∏ b, c j b) * (z * blank))
  apply Finset.prod_congr rfl
  rintro ((⟨j,b⟩|⟨j,n,w⟩)|(i|i)) _ <;> rfl

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
