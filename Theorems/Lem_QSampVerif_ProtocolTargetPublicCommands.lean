import Theorems.Lem_QSampVerif_ProtocolCCZPublicCommands
import Theorems.Lem_QSampVerif_ProtocolTargetSelectedLayout
import Theorems.Lem_QSampVerif_ProtocolTargetCounterfactualPath
import Theorems.Lem_QSampVerif_NativeAcceptedGuardedPaths

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix

/-- The disclosed ordered real copies fix the same original target
positions even when the private roster keys and permutation differ. -/
theorem TargetAcceptedLayout.place_eq_of_publicSelection {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B D : TargetAcceptedLayout v depth ambient lam C) (hBase : B.base = D.base)
    (hSelected : ∀ j : Fin (protocolPreparationJobs lam C).length,
      ((preparationRosterRevealRows v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes).getD j.val ([],[])).2 =
      ((preparationRosterRevealRows v depth D.bits D.perm (protocolPreparationJobs lam C) D.tapes).getD j.val ([],[])).2) :
    B.place = D.place := by
  rcases B with ⟨bits,base,rounds,perm,tapes,keys,hLen,hData,hKeys,hDigits⟩
  rcases D with ⟨bits',base',rounds',perm',tapes',keys',hLen',hData',hKeys',hDigits'⟩
  change base = base' at hBase
  subst base'
  exact preparationRosterWirePlacement_eq_of_publicSelection v depth base ambient (protocolPreparationJobs lam C)
    bits rounds bits' rounds' perm perm' tapes keys tapes' keys' hLen hLen' hData hData' hKeys hKeys' hSelected

private theorem preparationRosterWirePlacement_apply_of_roster {v depth ambient : ℕ}
    {jobs jobs' : List PreparationTreeKind} (hJobs : jobs = jobs')
    (bits base rounds bits' base' rounds' : ℕ) (perm perm' : Equiv.Perm (Fin (3*7^v)))
    (tapes keys tapes' keys' : List Str) (hLen : jobs.length = tapes.length) (hLen' : jobs'.length = tapes'.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits perm jobs tapes) ≤ ambient)
    (hData' : base'+mbqcPlanVertices (preparationRosterPlans v depth bits' perm' jobs' tapes') ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 rounds (preparationRosterPlans v depth bits perm jobs tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (hKeys' : ((mbqcVerifierCopies 0 0 rounds' (preparationRosterPlans v depth bits' perm' jobs' tapes')).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys'.length)
    (hRoster : preparationSelectedRosterBank v base jobs (preparationRosterRevealRows v depth bits perm jobs tapes)
      (mbqcVerifierCopies 0 0 rounds (preparationRosterPlans v depth bits perm jobs tapes)) keys =
      preparationSelectedRosterBank v base' jobs' (preparationRosterRevealRows v depth bits' perm' jobs' tapes')
        (mbqcVerifierCopies 0 0 rounds' (preparationRosterPlans v depth bits' perm' jobs' tapes')) keys')
    (a : PreparedRosterAddress v depth jobs) :
    preparationRosterWirePlacement v depth bits base ambient rounds perm jobs tapes keys hLen hData hKeys a =
      preparationRosterWirePlacement v depth bits' base' ambient rounds' perm' jobs' tapes' keys' hLen' hData' hKeys'
        ((Equiv.cast (congrArg (PreparedRosterAddress v depth) hJobs)) a) := by
  subst jobs'
  exact DFunLike.congr_fun (preparationRosterWirePlacement_eq_of_roster v depth ambient jobs bits base rounds bits' base' rounds'
    perm perm' tapes keys tapes' keys' hLen hLen' hData hData' hKeys hKeys' hRoster) a

private theorem targetCCZPlaces_eq_of_originalCharts {v depth ambient lam : ℕ} {C : TargetCircuit}
    {before after before' after' : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (B D : TargetAcceptedLayout v depth ambient lam C) (hPlace : B.place = D.place)
    (hL : cczGlobalJobs depth before after = protocolPreparationJobs lam C)
    (hQ : cczGlobalJobs depth before' after' = protocolPreparationJobs lam C)
    (hCut : before.length = before'.length) (hLB : L.roster = B.roster) (hQD : Q.roster = D.roster)
    (hDepth : 0 < depth) (first : ℕ) (s t : NativeCCZKeyState v)
    (hMembers : cczStateMembers (depth := depth) first s.verifierState = cczStateMembers (depth := depth) first t.verifierState) :
    targetCCZRootPlacement L hDepth first s = targetCCZRootPlacement Q hDepth first t ∧
    L.targetUseFreshPlacement = Q.targetUseFreshPlacement := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq (hL.trans hQ.symm) hCut
  let jobs := cczGlobalJobs depth before after
  let left := preparationRosterWirePlacement v depth L.bits L.base ambient L.sourceRounds L.π jobs L.tapes L.keys
    L.tapes_length L.dataFits L.keysFit
  let right := preparationRosterWirePlacement v depth Q.bits Q.base ambient Q.sourceRounds Q.π jobs Q.tapes Q.keys
    Q.tapes_length Q.dataFits Q.keysFit
  have hGlobal : left = right := by
    apply Function.Embedding.ext
    intro a
    have hLeft := preparationRosterWirePlacement_apply_of_roster hL L.bits L.base L.sourceRounds B.bits B.base B.sourceRounds
      L.π B.perm L.tapes L.keys B.tapes B.keys L.tapes_length B.tapesLength L.dataFits B.dataFits L.keysFit B.keysFit hLB a
    have hRight := preparationRosterWirePlacement_apply_of_roster hL Q.bits Q.base Q.sourceRounds D.bits D.base D.sourceRounds
      Q.π D.perm Q.tapes Q.keys D.tapes D.keys Q.tapes_length D.tapesLength Q.dataFits D.dataFits Q.keysFit D.keysFit hQD a
    refine hLeft.trans ?_
    change B.place ((Equiv.cast (congrArg (PreparedRosterAddress v depth) hL)) a) = right a
    rw [hPlace]
    exact hRight.symm
  constructor
  · unfold targetCCZRootPlacement
    rw [hMembers]
    unfold CCZGlobalPreparationLayout.place
    exact congrArg (fun global => CCZTreeNode.placePackets
      (cczRetainedPacket (cczTreeRoot hDepth) (cczStateMembers first t.verifierState))
      ((⟨cczTreePreparedAddress v depth before after,cczTreePreparedAddress_injective v depth before after⟩ :
        CCZTreePacket depth × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs).trans global)) hGlobal
  · unfold CCZGlobalPreparationLayout.targetUseFreshPlacement
    exact congrArg (fun global =>
      (⟨fun a => targetCCZFreshPreparedAddress v depth before after a.1 a.2,
        targetCCZFreshPreparedAddress_injective v depth before after⟩ :
        TargetCCZAuxPacket × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs).trans global) hGlobal

private theorem targetSelectedPhysicalInput_ext {v lam ambient : ℕ} {C : TargetCircuit}
    (L R : TargetSelectedPhysicalInput v lam C ambient)
    (hInitial : L.initial = R.initial) (hHadamard : L.hadamard = R.hadamard)
    (hRoot : L.root = R.root) (hAux : L.auxiliary = R.auxiliary) : L = R := by
  cases L
  cases R
  cases hInitial
  cases hHadamard
  cases hRoot
  cases hAux
  rfl

/-- The common prepared wire placement and selected member choices
fix the physical chart for each original target announcement. -/
theorem TargetAcceptedLayout.selectedPhysicalInput_eq_of_place {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B D : TargetAcceptedLayout v depth ambient lam C) (R S : NativeCCZRun v depth ambient)
    (hR : R.jobs = protocolPreparationJobs lam C) (hS : S.jobs = protocolPreparationJobs lam C)
    (hDepth : 0 < depth) (s t : NativeCCZKeyState v)
    (hPlace : B.place = D.place) (hBR : B.roster = R.roster) (hDS : D.roster = S.roster)
    (hMembers : ∀ i : TargetCCZIndex lam C,
      let first := (targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes depth
      cczStateMembers (depth := depth) first s.verifierState = cczStateMembers (depth := depth) first t.verifierState) :
    B.selectedPhysicalInput R hR hDepth s = D.selectedPhysicalInput S hS hDepth t := by
  let left := B.selectedPhysicalInput R hR hDepth s
  let right := D.selectedPhysicalInput S hS hDepth t
  have hInitial : left.initial = right.initial := congrArg
    (fun place => ((targetInitialLiveGeometry v depth lam C).place.trans place :
      Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) → Fin ambient)) hPlace
  have hHadamard : left.hadamard = right.hadamard := by
    funext i
    unfold left right TargetAcceptedLayout.selectedPhysicalInput
    dsimp only
    rw [hPlace]
  have hCCZ (i : TargetCCZIndex lam C) : left.root i = right.root i ∧ left.auxiliary i = right.auxiliary i := by
    let j := targetCCZRootIndexEquiv lam C i
    let l := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hR.symm) j
    let r := Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) hS.symm) j
    let L := R.rootAt l
    let Q := S.rootAt r
    have hJobEq : L.before.length = Q.before.length := by
      have hLeft : (cczRootJobIndices R.jobs)[j.val]? = some L.before.length :=
        (List.getElem?_eq_getElem l.isLt).trans (congrArg some L.prefixLength.symm)
      have hRight : (cczRootJobIndices S.jobs)[j.val]? = some Q.before.length :=
        (List.getElem?_eq_getElem r.isLt).trans (congrArg some Q.prefixLength.symm)
      rw [hR] at hLeft
      rw [hS] at hRight
      exact Option.some.inj (hLeft.symm.trans hRight)
    obtain ⟨hRoots,hAux⟩ := targetCCZPlaces_eq_of_originalCharts L.layout Q.layout B D hPlace
      (L.jobsEq.symm.trans hR) (Q.jobsEq.symm.trans hS) hJobEq (L.rosterEq.trans hBR.symm) (Q.rosterEq.trans hDS.symm)
      hDepth (j.val*cczDistillationNodes depth) s t (hMembers i)
    exact ⟨congrArg DFunLike.coe hRoots,congrArg DFunLike.coe hAux⟩
  exact targetSelectedPhysicalInput_ext left right hInitial hHadamard
    (funext fun i => (hCCZ i).1) (funext fun i => (hCCZ i).2)

/-- Fixing the disclosed real-copy indices and final public root
member choices fixes every target announcement across the original
private permutations, priorities, and packet pads. -/
theorem TargetAcceptedLayout.selectedPhysicalInput_eq_of_publicSelection {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B D : TargetAcceptedLayout v depth ambient lam C) (R S : NativeCCZRun v depth ambient)
    (hR : R.jobs = protocolPreparationJobs lam C) (hS : S.jobs = protocolPreparationJobs lam C)
    (hDepth : 0 < depth) (s t : NativeCCZKeyState v)
    (hBase : B.base = D.base) (hBR : B.roster = R.roster) (hDS : D.roster = S.roster)
    (hSelected : ∀ j : Fin (protocolPreparationJobs lam C).length,
      ((preparationRosterRevealRows v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes).getD j.val ([],[])).2 =
      ((preparationRosterRevealRows v depth D.bits D.perm (protocolPreparationJobs lam C) D.tapes).getD j.val ([],[])).2)
    (hMembers : ∀ i : TargetCCZIndex lam C,
      let first := (targetCCZRootIndexEquiv lam C i).val*cczDistillationNodes depth
      cczStateMembers (depth := depth) first s.verifierState = cczStateMembers (depth := depth) first t.verifierState) :
    B.selectedPhysicalInput R hR hDepth s = D.selectedPhysicalInput S hS hDepth t :=
  B.selectedPhysicalInput_eq_of_place D R S hR hS hDepth s t
    (B.place_eq_of_publicSelection D hBase hSelected) hBR hDS hMembers

/-- After the original accepted route has identified the selected
physical command at each clock, its strict trace can use one common
prefix of that length throughout the hidden key average. -/
theorem targetNativeSelectedPath_trace_prefix_congr {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (z : Qubits C.outW.length)
    (P : Prover) (send : ℕ → Str) (start : ℕ) (past common : Transcript) (hClock : past.length = common.length)
    (a : Path P start (targetReadRounds lam C).length)
    (mask : FutureUseMasks (targetReadPadWidth v lam C) 0 (targetReadRounds lam C).length)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let count := (targetReadRounds lam C).length
    let next := send ∘ List.length
    let path (history : Transcript) := targetNativePauliPath_adaptive π cap b z P next start a history
    let K (history : Transcript) := adaptivePathKraus P next start count a history
    (if (path past).passes 0 count mask then (K past * ρ * (K past)ᴴ).trace else 0) =
      if (path common).passes 0 count mask then (K common * ρ * (K common)ᴴ).trace else 0 := by
  intro count next path K
  have hPass : (path past).passes 0 count mask ↔ (path common).passes 0 count mask :=
    targetNativePauliPath_adaptive_passes_prefix_congr π cap b z P next next start a past common mask
  have hK : K past = K common := adaptivePathKraus_eq_of_clock P send start count a past common hClock
  simp only [hPass,hK]

end QSampVerif
