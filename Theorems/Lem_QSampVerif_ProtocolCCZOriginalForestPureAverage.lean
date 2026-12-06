import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRecordedOrder
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPairedEncoder
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideCovariance
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSelectedAverage
import Theorems.Lem_QSampVerif_CCZNativeOriginalUnopenedReference

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 17000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
variable (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)

noncomputable section

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Root := Fin (cczRootJobIndices R.jobs).length
private abbrev Old (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node) member
private abbrev New (lam : ℕ) (C : TargetCircuit) := R.originalCCZForestSlots lam C (rank R j node+1) member
private abbrev Outside (lam : ℕ) (C : TargetCircuit) := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
private abbrev Pads (S : Set (R.OriginalCCZForestSlot lam C)) := S → Pad (Positions v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Rounds := cczDistillationNodeRounds

attribute [local irreducible] NativeCCZRun.originalCCZForestPureKet originalNodePhysicalOutsideExpansion
  originalArbitraryFrontierOutside originalNodeArbitraryCipherColumn

/-- The current pure original forest enters the exact selected
native node expansion on its independent occupied pad law. The
untouched original supplies use the layout on their own pad fiber. -/
theorem selectedNode_average_of_pureKet {before after : List PreparationTreeKind}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    [Fintype (Q.OriginalNodeSyndromeSpectators node (member j))]
    [DecidableEq (Q.OriginalNodeSyndromeSpectators node (member j))]
    (hChart : Q.place = (R.rootAt j).layout.place)
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry) (raw : Path P (start+rank R j node*Rounds) Rounds)
    (seed : Pads R (Old R member j node lam C))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hTape : ∀ p, (L.witness p).run.orders = FourRosterReplay.secrets (L.witness p).layout.tapes)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes =
      FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (hFresh : ∀ i : Root R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Root R, (R.rootAt i).layout.TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Root R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ)
    (read : Pads R (New R member j node lam C) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y) :
    let U := Old R member j node lam C
    let T := New R member j node lam C
    let J := Outside R member j node lam C
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let representative (a : Pads R J) := E.symm ((E seed).1,a)
    let B (p : Pads R U) := (L.witness p).layout
    let W p := onNode R member j node L p raw
    let F := (W seed).publicFields
    let pick (b : Labels) := (W seed).selected b
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i : Fin 14, clear j (node.childSource i) (a i)
    let column a := R.originalCCZForestPaddedColumns member clear (occupiedPadValue (representative a)) j
    let done := R.originalCCZTreePrefix (rank R j node) j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let ext a := R.originalCCZForestTreeExternalKet (B (representative a)) L.originalJobs (rank R j node)
      member gates reports hSlots clear (occupiedPadValue (representative a)) order fresh retired blank j
    let out (a : Pads R J) := (R.originalCCZReplayBlock (B (representative a)) L.originalJobs j).originalArbitraryFrontierOutside
      (member j) gates reports (B (representative a)).keyDigits hSlots (column a) done tail node (retired j) (ext a)
    let cipher p := G *ᵥ R.originalCCZForestPureKet (B p) L.originalJobs (rank R j node) member gates reports
      hSlots clear (occupiedPadValue p) order fresh retired blank
    letI : Fintype (Pads R U) := Fintype.ofFinite _
    letI : Fintype (Pads R T) := Fintype.ofFinite _
    (Fintype.card (Pads R U) : ℂ)⁻¹ • ∑ p : Pads R U,
      (W p).readout (cipher p) (fun l => read (D.symm (l,(E p).2))) =
      ∑ b : Labels, if pick b then
        (Fintype.card (Pads R T) : ℂ)⁻¹ • ∑ p : Pads R T,
          read p (Q.originalNodePhysicalOutsideExpansion node (member j) split tracks R.π (V.msgBound x) F b G
            (D p).1 ψ (out (D p).2))
      else 0 := by
  intro U T J E D representative B W F pick ψ column done tail ext out cipher
  letI : Fintype (Pads R U) := Fintype.ofFinite _
  letI : Fintype (Pads R T) := Fintype.ofFinite _
  let ord := (R.originalCCZReplayBlock (B seed) L.originalJobs j).auxNodeOriginalOrder gates reports
    (B seed).keyDigits hSlots node
  let opened : OriginalNodeOpenedKeys v := (E seed).1.1
  have place (p : Pads R U) (i : Root R) : (R.originalCCZReplayBlock (B p) L.originalJobs i).place =
      (R.rootAt i).layout.place := replayBlock_place_eq L geom hSlots p i
  have orderEq (p q : Pads R U) (i : Root R) (n : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
      (R.originalCCZReplayBlock (B p) L.originalJobs i).auxOriginalOrder gates reports (B p).keyDigits hSlots n a =
      (R.originalCCZReplayBlock (B q) L.originalJobs i).auxOriginalOrder gates reports (B q).keyDigits hSlots n a :=
    replayBlock_auxOrder_eq L hSlots p q i ((hOrder p).trans (hOrder q).symm) n a
  have orderAt (p : Pads R U) :
      (R.originalCCZReplayBlock (B p) L.originalJobs j).auxNodeOriginalOrder gates reports (B p).keyDigits hSlots node = ord :=
    funext fun i => funext fun g => orderEq p seed j node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))
  have pickEq (p : Pads R U) (b : Labels) : (W p).selected b ↔ pick b := by
    have hp := onNode_selected_iff_recordedOrder j node L geom hSlots p raw (hTape p) b
    have hSeed := onNode_selected_iff_recordedOrder j node L geom hSlots seed raw (hTape seed) b
    let holds (o : Fin 14 → Fin 3 → Bool) :=
      ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)
    exact hp.trans ((congrArg holds ((orderAt p).trans (orderAt seed).symm)).to_iff.trans hSeed.symm)
  have retiredAt (p : Pads R U) (i : Root R) :
      (R.originalCCZReplayBlock (B p) L.originalJobs i).TreeResidueSupported (member i)
        (R.originalCCZTreePrefix (rank R j node) i) (retired i) := by
    simpa only [TreeResidueSupported,RetiredAgree,place p i] using hRet i
  have exteriorAt (p : Pads R U) :
      (R.originalCCZReplayBlock (B p) L.originalJobs j).TreeExternal (member j)
        (R.originalCCZForestTreeExternalKet (B p) L.originalJobs (rank R j node) member
          gates reports hSlots clear (occupiedPadValue p) order fresh retired blank j) := by
    have hDisjoint (i k : Root R) (hne : i ≠ k) :
        Disjoint (Set.range (R.originalCCZReplayBlock (B p) L.originalJobs i).place)
          (Set.range (R.originalCCZReplayBlock (B p) L.originalJobs k).place) := by
      rw [place p i,place p k]
      exact R.rootAt_disjoint i k hne
    have hOutside := R.originalCCZForestTreeExternalKet_away_of_disjoint (B p) L.originalJobs hDisjoint
      (rank R j node) member gates reports hSlots clear (occupiedPadValue p) order fresh
      (fun i => by rw [place p i]; exact hFresh i) retired blank (retiredAt p) j
      (by rw [place p j]; exact hBlank j)
    intro n a b hab
    apply hOutside a b
    intro wire hw
    exact hab wire (by rintro ⟨p,u,_,rfl⟩; exact hw ⟨(p,u),rfl⟩)
  have hout (a : Pads R J) : SupportedAwayFrom (Set.range (Q.fullBankPlace node (member j))) (out a) := by
    let A := R.originalCCZReplayBlock (B (representative a)) L.originalJobs j
    have hABA : A.fullBankPlace node (member j) = Q.fullBankPlace node (member j) := by
      unfold fullBankPlace
      rw [place (representative a) j,hChart]
    have ha := (A.originalArbitraryFrontier_cut (member j) gates reports (B (representative a)).keyDigits hSlots
      (column a) (R.originalCCZTreePrefix_next node (j := j)).1 (retired j) (ext a)
      (retiredAt (representative a) j) (exteriorAt (representative a))).1
    exact hABA ▸ ha
  apply selectedNode_average_ofOutside R member j node Q L raw R.π F pick opened ord G ψ out hout cipher read
    hUse hSyn hBell (fun p => (geom p).perm.symm) (fun p => onNode_fields_of_geometry L raw geom p seed) pickEq
  intro u p a b hb
  let N := originalNodeKeyTapeEquiv (v := v) node (member j) tracks
  let chosen := E.symm ((p,u),a)
  let outside := representative a
  have chosenE : E chosen = ((p,u),a) := E.apply_symm_apply _
  have outsideE : E outside = ((E seed).1,a) := E.apply_symm_apply _
  have hPads (z : R.OriginalCCZForestSlot lam C) (hz : z ∈ J) :
      occupiedPadValue chosen z = occupiedPadValue outside z := by
    let z' : J := ⟨z,hz⟩
    have h1 := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks chosen).2.2 z'
    have h2 := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks outside).2.2 z'
    change (E chosen).2 z' = chosen ⟨z,hz.1⟩ at h1
    change (E outside).2 z' = outside ⟨z,hz.1⟩ at h2
    rw [chosenE] at h1
    rw [outsideE] at h2
    rw [occupiedPadValue_at chosen ⟨z,hz.1⟩,occupiedPadValue_at outside ⟨z,hz.1⟩]
    exact h1.symm.trans h2
  have hPlace : ∀ i : Root R, (R.originalCCZReplayBlock (B chosen) L.originalJobs i).place =
      (R.originalCCZReplayBlock (B outside) L.originalJobs i).place :=
    fun i => (place chosen i).trans (place outside i).symm
  have hExt :=
    R.originalCCZForestTreeOutsideKet_eq_of_physical (B chosen) (B outside) L.originalJobs
      ((hCode chosen).trans (hCode outside).symm) member j node gates reports hSlots clear
      (occupiedPadValue chosen) (occupiedPadValue outside) order fresh retired blank hPlace hPads
      (replayBlock_recordedAux L geom hSlots chosen) (replayBlock_recordedAux L geom hSlots outside)
      (fun i n _ a => orderEq chosen outside i n a)
  have hMem := (onNode_selected_iff_recordedOrder j node L geom hSlots chosen raw (hTape chosen) b).1
    ((pickEq chosen b).2 hb)
  have hCurrent := (R.mem_originalCCZTreeRest_iff (rank R j node) j node).2 le_rfl
  have hPair : N.symm (p,u) =
      ((fun a => (R.originalCCZReplayBlock (B chosen) L.originalJobs j).originalPacketPad (.inr (node,a)) (B chosen).keyDigits),
       fun i r => occupiedPadValue chosen (.inl (j,(node.childSource i).packet (member j) r))) := by
    obtain ⟨hAux,hChild,_⟩ := R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks chosen
    apply Prod.ext
    · funext a
      have hp : (N.symm (E chosen).1).1 a = occupiedPadValue chosen (.inl (j,.inr (node,a))) := by
        exact (hAux a).trans (occupiedPadValue_at chosen _).symm
      rw [chosenE] at hp
      exact hp.trans (replayBlock_recordedAux L geom hSlots chosen j node hCurrent a).symm
    · funext i r
      change (N.symm (p,u)).2 i r = occupiedPadValue chosen (.inl (j,(node.childSource i).packet (member j) r))
      rw [node.childSource_packet (member j) i r]
      have hp : (N.symm (E chosen).1).2 i r = occupiedPadValue chosen (.inl (j,node.childPacket (member j) i r)) := by
        exact (hChild i r).trans (occupiedPadValue_at chosen _).symm
      rwa [chosenE] at hp
  have hKeys := congrArg N hPair
  rw [N.apply_symm_apply] at hKeys
  have hInput := R.originalCCZForestPureKet_encoder_onPairedPlace (B chosen) L.originalJobs Q (hCode chosen)
    member j node ((place chosen j).trans hChart.symm) gates reports hSlots split tracks clear (occupiedPadValue chosen) order fresh
    retired blank b.1 (retiredAt chosen j) (exteriorAt chosen) hMem p u hKeys.symm
  dsimp only at hInput
  let prepared (state : QState ambient) (o : Fin 14 → Fin 3 → Bool) :=
    Q.originalNodeArbitraryCipherColumn node (member j) split tracks R.π (N.symm (p,u)).1 (N.symm (p,u)).2 b.1
      (fun z r => ψ z * (Q.originalNodePreparedInactiveColumn node (member j) R.π (N.symm (p,u)).1 o r *
        state ((Q.fullNodeBankBasis node (member j)).symm (0,r.2))))
  have hChange := congrArg₂ prepared hExt (orderAt chosen)
  let η (z : Fin 14 → RegisterBasis v 3) (r : Q.OriginalNodePassiveSpectators node (member j)) :=
    ψ z * (Q.originalNodePreparedInactiveColumn node (member j) R.π (N.symm (opened,u)).1 ord r *
        out a ((Q.fullNodeBankBasis node (member j)).symm (0,r.2)))
  have hClosed (r : Q.OriginalNodePassiveSpectators node (member j)) :
      Q.originalNodePreparedInactiveColumn node (member j) R.π (N.symm (p,u)).1 ord r =
        Q.originalNodePreparedInactiveColumn node (member j) R.π (N.symm (opened,u)).1 ord r :=
    Q.originalNodePreparedInactiveColumn_opened_eq node (member j) tracks R.π p opened u ord r
  have hPrepared : prepared (out a) ord = Q.originalNodeArbitraryCipherColumn node (member j)
      split tracks R.π (N.symm (p,u)).1 (N.symm (p,u)).2 b.1 η := by
    unfold prepared η
    simp only [hClosed]
  change cipher chosen = G *ᵥ Q.originalNodeArbitraryCipherColumn node (member j)
    split tracks R.π (N.symm (p,u)).1 (N.symm (p,u)).2 b.1 η
  exact congrArg (G *ᵥ ·) (hInput.trans (hChange.trans hPrepared))

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
