import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReadSum

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Root R → CCZPublicMembers depth)
variable (j : Root R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

/-- The same original live and unopened pads are averaged after the
node, with the original retired reports and one common ambient operator
per visible ciphertext outcome. -/
theorem originalOutsideParentRows_read_next {before after : List PreparationTreeKind}
    {H Y : Type*} [Fintype H] [AddCommMonoid Y] [Module ℂ Y]
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hChart : Q.place = (R.rootAt j).layout.place)
    (L : OriginalCCZPhysicalBoundaryFamily R member (rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry)
    (T : OriginalCCZPhysicalBoundaryFamily R member (rank R j node+1) V x start gates reports split tracks lam C)
    (raw : Path P (start+rank R j node*Rounds) Rounds) (replay : ReplaysNode R member j node L T raw)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness q).layout.tapes)
    (seed : Pads R member lam C (rank R j node))
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (hRet : (R.rootAt j).layout.TreeResidueSupported (member j) (R.originalCCZTreePrefix (rank R j node) j) (retired j))
    (parent : H → RegisterBasis v 3 → ℂ) (weight : H → ℝ)
    (records : Use v) (tailReport : Tail v)
    (M : Matrix (Qubits P.n) (Q.OriginalDecoderRetainedBasis node (member j)) ℂ)
    (read : Pads R member lam C (rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y) :
    let k := rank R j node
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let representative (p : Pads R member lam C (k+1)) := E.symm ((E seed).1,(D p).2)
    let B (p : Pads R member lam C (k+1)) := (L.witness (representative p)).layout
    let out p := (R.originalCCZReplayBlock (B p) L.originalJobs j).originalArbitraryFrontierOutside (member j)
      gates reports (B p).keyDigits hSlots (R.originalCCZForestPaddedColumns member clear (occupiedPadValue (representative p)) j)
      (R.originalCCZTreePrefix k j) ((cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)) node (retired j)
      (R.originalCCZForestTreeExternalKet (B p) L.originalJobs k member gates reports hSlots clear
        (occupiedPadValue (representative p)) order fresh retired blank j)
    let K (i : Inactive v) (l : SyndromeRetiredBank v) (a : Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (member j) split tracks records tailReport M i l a
    let clear' h := Function.update clear j (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate member j node Q split tracks retired (records,tailReport,i,l)
    letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
    let inv := (Fintype.card (Pads R member lam C (k+1)) : ℂ)⁻¹
    inv • (∑ p : Pads R member lam C (k+1), read p (∑ h : H, (↑(weight h) : ℂ) • ∑ i, ∑ l,
      Q.originalNodeOutsideParentRow node (member j) split tracks records tailReport M i l
        (originalPaddedChildColumn R.π (D p).1 (parent h)) (out p))) =
      ∑ h : H, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ a,
        inv • ∑ p : Pads R member lam C (k+1), read p (amplitudeDensity (K i l a *ᵥ
          R.originalCCZForestPureKet (T.witness p).layout T.originalJobs (k+1) member gates reports hSlots
            (clear' h) (occupiedPadValue p) order fresh (retired' i l) blank)) := by
  intro k E D representative B out K clear' retired'
  letI : Fintype (Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro inv
  apply originalCCZUniformRetainedReadout_subrows (weight := weight) (read := read)
  · intro p h i l _
    have hp : (E (representative p)).2 = (D p).2 := congrArg Prod.snd (E.apply_symm_apply _)
    exact originalOutsideParentRow_replay R member j node Q hChart L geom T raw replay hSlots hCode hOrder
      (representative p) p clear order fresh retired blank hRet (parent h) (records,tailReport,i,l) M hp
  · intro h _ i l a
    rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
