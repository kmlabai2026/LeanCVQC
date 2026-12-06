import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestSurvivingPads
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureSurvivor
import Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierCovariance

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient)
variable {B D : TargetAcceptedLayout v depth ambient lam C}
variable (hJobs : R.jobs = protocolPreparationJobs lam C)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

/-- The same canonical forest ket is obtained on paired actual
preparation layouts with common surviving pads and disclosed geometry. -/
theorem originalCCZForestPureKet_eq_of_samePads
    (hPerm : B.perm = D.perm) (past : ℕ) (member : R.Roots → CCZPublicMembers depth)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : R.Roots → MagicSource depth → RegisterBasis v 3 → ℂ)
    (pad : R.OriginalCCZForestSlot lam C → Pad (Positions v)) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : Fresh v lam ambient C) (retired : R.Roots → QState ambient) (blank : QState ambient)
    (hPlace : ∀ i : R.Roots, (R.originalCCZReplayBlock B hJobs i).place = (R.originalCCZReplayBlock D hJobs i).place)
    (hPad : ∀ i n, n ∈ R.originalCCZTreeRest past i → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock B hJobs i).originalPacketPad (.inr (n,a)) B.keyDigits =
        (R.originalCCZReplayBlock D hJobs i).originalPacketPad (.inr (n,a)) D.keyDigits)
    (hOrder : ∀ i n, n ∈ R.originalCCZTreeRest past i → ∀ a : CCZPreparedAuxJob,
      (R.originalCCZReplayBlock B hJobs i).auxOriginalOrder gates reports B.keyDigits hSlots n a =
        (R.originalCCZReplayBlock D hJobs i).auxOriginalOrder gates reports D.keyDigits hSlots n a) :
    R.originalCCZForestPureKet B hJobs past member gates reports hSlots clear pad order fresh retired blank =
    R.originalCCZForestPureKet D hJobs past member gates reports hSlots clear pad order fresh retired blank := by
  funext x
  unfold originalCCZForestPureKet
  apply congrArg (· * (R.originalCCZForestFreshKet order fresh pad x * blank x))
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (· * retired j x)
  let P := R.originalCCZReplayBlock B hJobs j
  let Q := R.originalCCZReplayBlock D hJobs j
  let column := R.originalCCZForestPaddedColumns member clear pad j
  have h : P.originalArbitraryFrontier (member j) gates reports B.keyDigits hSlots column
      (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j) 1 1 =
      Q.originalArbitraryFrontier (member j) gates reports D.keyDigits hSlots column
      (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j) 1 1 :=
    P.originalArbitraryFrontier_eq_of_physical Q (hPlace j) hPerm gates reports B.keyDigits D.keyDigits hSlots
      (member j) (R.originalCCZTreePrefix past j) (R.originalCCZTreeRest past j) column column 1 1
      (fun _ _ => rfl) (hPad j) (hOrder j)
  exact congrFun h x

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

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
private abbrev Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev Rounds := cczDistillationNodeRounds

/-- The same next pure ket can be read in any original admitted
successor on its actual surviving physical pad table. -/
theorem originalPureKet_nextLayout
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry)
    (T : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (replay : ReplaysNode R member j node L T raw)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes =
      FourRosterReplay.secrets (L.witness q).layout.tapes)
    (p : Pads R member lam C (rank R j node)) (q : Pads R member lam C (rank R j node+1))
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient) :
    let k := rank R j node
    let B := (L.witness p).layout
    let D := (T.witness q).layout
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let F := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    (E p).2 = (F q).2 →
    R.originalCCZForestPureKet B L.originalJobs (k+1) member gates reports hSlots clear (occupiedPadValue q)
      order fresh retired blank =
    R.originalCCZForestPureKet D T.originalJobs (k+1) member gates reports hSlots clear (occupiedPadValue q)
      order fresh retired blank := by
  intro k B D E F hAgree
  obtain ⟨past,_,hD,_,_,_⟩ := replay q
  have hd : D = (L.witness past).layout := hD
  have hNext := replay.hasGeometry geom
  have hSame := (R.originalCCZForestPadValues_survive member j node tracks p q hAgree).1
  have hPerm : B.perm = D.perm := by rw [hd,hCode p,hCode past]
  have hPlace (i : Root R) : (R.originalCCZReplayBlock B L.originalJobs i).place =
      (R.originalCCZReplayBlock D T.originalJobs i).place := by
    exact (replayBlock_place_eq L geom hSlots p i).trans (replayBlock_place_eq T hNext hSlots q i).symm
  have hPad (i : Root R) (n : CCZTreeNode depth) (hn : n ∈ R.originalCCZTreeRest (k+1) i) (a : CCZNodeAuxPacket) :
      (R.originalCCZReplayBlock B L.originalJobs i).originalPacketPad (.inr (n,a)) B.keyDigits =
        (R.originalCCZReplayBlock D T.originalJobs i).originalPacketPad (.inr (n,a)) D.keyDigits := by
    have hOld : n ∈ R.originalCCZTreeRest k i :=
      (R.mem_originalCCZTreeRest_iff k i n).2
        ((Nat.le_succ k).trans ((R.mem_originalCCZTreeRest_iff (k+1) i n).1 hn))
    exact (replayBlock_recordedAux L geom hSlots p i n hOld a).trans
      ((hSame _ (R.originalCCZForestFutureSupply_outside (lam := lam) (C := C) member j node i n hn a)).symm.trans
        (replayBlock_recordedAux T hNext hSlots q i n hn a).symm)
  have hOrders (i : Root R) (n : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
      (R.originalCCZReplayBlock B L.originalJobs i).auxOriginalOrder gates reports B.keyDigits hSlots n a =
        (R.originalCCZReplayBlock D T.originalJobs i).auxOriginalOrder gates reports D.keyDigits hSlots n a := by
    change _ = (R.originalCCZReplayBlock D L.originalJobs i).auxOriginalOrder gates reports D.keyDigits hSlots n a
    rw [hd]
    exact replayBlock_auxOrder_eq L hSlots p past i (hOrder p past) n a
  exact R.originalCCZForestPureKet_eq_of_samePads L.originalJobs hPerm (k+1) member gates reports hSlots
    clear (occupiedPadValue q) order fresh retired blank hPlace hPad (fun i n _ a => hOrders i n a)

private abbrev Reports (v : ℕ) := (Fin 14 → UseBankReports v) ×
  (((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)) ×
  (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v

/-- The next original occupied pad family reads every surviving pure
parent on the same public ambient ciphertext operator. -/
theorem originalOutsideParentRow_replay {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry)
    (T : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds)
    (replay : ReplaysNode R member j node L T raw)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes =
      FourRosterReplay.secrets (L.witness q).layout.tapes)
    (p : Pads R member lam C (rank R j node)) (q : Pads R member lam C (rank R j node+1))
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (hRet : (R.rootAt j).layout.TreeResidueSupported (member j) (R.originalCCZTreePrefix (rank R j node) j) (retired j))
    (parent : RegisterBasis v 3 → ℂ) (record : Reports v)
    (M : Matrix (Qubits P.n) (Q.OriginalDecoderRetainedBasis node (member j)) ℂ) :
    let k := rank R j node
    let B := (L.witness p).layout
    let D := (T.witness q).layout
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let F := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let L₀ := R.originalCCZReplayBlock B L.originalJobs j
    let ext := R.originalCCZForestTreeExternalKet B L.originalJobs k
      member gates reports hSlots clear (occupiedPadValue p) order fresh retired blank j
    let column := R.originalCCZForestPaddedColumns member clear (occupiedPadValue p) j
    let done := R.originalCCZTreePrefix k j
    let tail := (cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)
    let out := L₀.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots column done tail node (retired j) ext
    let kept := originalPaddedChildColumn R.π (F q).1 parent
    let clear' := Function.update clear j (Function.update (clear j) (.inr node) parent)
    let retired' := R.originalCCZForestRetiredUpdate member j node Q split tracks retired record
    (E p).2 = (F q).2 →
    Q.originalNodeOutsideParentRow node (member j) split tracks record.1 record.2.1 M record.2.2.1 record.2.2.2 kept out =
      ∑ a : Alt v, amplitudeDensity
        (Q.originalNodeFrontierAmbientOperator node (member j) split tracks record.1 record.2.1
          M record.2.2.1 record.2.2.2 a *ᵥ R.originalCCZForestPureKet D T.originalJobs (k+1)
            member gates reports hSlots clear' (occupiedPadValue q) order fresh retired' blank) := by
  obtain ⟨reportsUse,reportsTail,retiredInactive,retiredLower⟩ := record
  let record : Reports v := (reportsUse,reportsTail,retiredInactive,retiredLower)
  intro k B D E F L₀ ext column done tail out kept clear' retired' hAgree
  have hPlace : L₀.place = (R.rootAt j).layout.place := replayBlock_place_eq L geom hSlots p j
  have hRet' : L₀.TreeResidueSupported (member j) done (retired j) := by
    simpa only [TreeResidueSupported,RetiredAgree,hPlace] using hRet
  obtain ⟨hOff,hLive⟩ := R.originalCCZForestPadValues_survive member j node tracks p q hAgree
  have hRow := R.originalCCZForestPureKet_outsideSurvivor B L.originalJobs Q member j node
    (hPlace.trans hChart.symm) gates reports hSlots split tracks clear (occupiedPadValue p) (occupiedPadValue q)
    order fresh retired blank parent (F q).1 hOff hLive record.1 record.2.1 record.2.2.1 record.2.2.2 hRet' M
  have hKet := originalPureKet_nextLayout R member j node L geom T raw replay hSlots hCode hOrder p q
    clear' order fresh retired' blank hAgree
  refine hRow.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg amplitudeDensity
  apply congrArg (_ *ᵥ ·)
  exact hKet


end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
