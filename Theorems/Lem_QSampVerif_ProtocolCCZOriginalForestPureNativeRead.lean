import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureAverage
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureChoice

set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 16500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Pick := Fin 14 → Fin 3 → Bool
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : Root R → CCZPublicMembers depth)
variable (j : Root R) (node : CCZTreeNode depth)

private abbrev rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev Boundary (m : Root R → CCZPublicMembers depth) (past : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m past V x start gates reports split tracks lam C
private abbrev Pads (m : Root R → CCZPublicMembers depth) (past : ℕ) :=
  R.originalCCZForestSlots lam C past m → Pad (Positions v)

/-- At a fixed original selected raw path, extract the exact passive
amplitude using an arbitrary representative of the consumed pad fibre. -/
def pureNodeOutside (L : Boundary (V := V) (x := x) (start := start) (gates := gates) (reports := reports)
      (split := split) (tracks := tracks) (lam := lam) (C := C) R member (rank R j node))
    (seed : Pads (lam := lam) (C := C) R member (rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (a : R.OriginalCCZForestOutside (lam := lam) (C := C) member j node → Pad (Positions v)) : QState ambient :=
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let p := E.symm ((E seed).1,a)
  let B := (L.witness p).layout
  let k := rank R j node
  let Q := R.originalCCZReplayBlock B L.originalJobs j
  Q.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots
    (R.originalCCZForestPaddedColumns member clear (occupiedPadValue p) j) (R.originalCCZTreePrefix k j)
    ((cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)) node (retired j)
      (R.originalCCZForestTreeExternalKet B L.originalJobs k member gates reports hSlots clear
        (occupiedPadValue p) order fresh retired blank j)

/-- The actual original accepted suffix of a pure forest expands over
literal raw transcripts and disclosed member choices, with independent
surviving pad tables and the genuine selected original node kernels. -/
theorem nativeReadout_average_pureNode {O : Type*} [DecidableEq O]
    (L : Boundary (V := V) (x := x) (start := start) (gates := gates) (reports := reports)
      (split := split) (tracks := tracks) (lam := lam) (C := C) R member (rank R j node))
    (geom : L.HasGeometry) (P : Prover) (remain : ℕ)
    (output : Pads (lam := lam) (C := C) R member (rank R j node) → Transcript → Option O)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hTape : ∀ p, (L.witness p).run.orders = FourRosterReplay.secrets (L.witness p).layout.tapes)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness q).layout.tapes)
    (clear : Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : Fresh v lam ambient C)
    (retired : Root R → QState ambient) (blank : QState ambient)
    (hFresh : ∀ i : Root R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : Root R, (R.rootAt i).layout.TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (rank R j node) i) (retired i))
    (hBlank : ∀ i : Root R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ)
    (read : Path P (start+rank R j node*Rounds) Rounds → (m : Pick) →
      Pads (lam := lam) (C := C) R (currentMember R member j node m) (rank R j node+1) →
        Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let k := rank R j node
    let clock := start+k*Rounds
    let S := Pads (lam := lam) (C := C) R member k
    let chosen (m : Pick) := currentMember R member j node m
    let S' (m : Pick) := Pads (lam := lam) (C := C) R (chosen m) k
    let T (m : Pick) := Pads (lam := lam) (C := C) R (chosen m) (k+1)
    let E (m : Pick) := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) (chosen m) j node tracks
    let D (m : Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let A (m : Pick) := selectedFamily R member j node L m
    let z (m : Pick) : S' m := fun _ => ⟨0,0⟩
    let W (m : Pick) (a : Path P clock Rounds) := onNode R (chosen m) j node (A m) (z m) a
    let cipher (p : S) := G *ᵥ R.originalCCZForestPureKet (L.witness p).layout L.originalJobs k
      member gates reports hSlots clear (occupiedPadValue p) order fresh retired blank
    let child (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
    let Q := (R.rootAt j).layout
    letI : Fintype S := Fintype.ofFinite _
    letI (m : Pick) : Fintype (T m) := Fintype.ofFinite _
    (∀ p (a : Path P clock Rounds),
      let τ := adaptiveResourceHistory P (L.witness p).next clock Rounds a (L.witness p).prior
      (L.witness p).run.stateAt split tracks start (V.msgBound x) τ = none →
        ∀ t, τ <+: t → output p t = none) →
    (∀ p (a : Path P clock Rounds) s,
      let w := L.witness p
      let τ := adaptiveResourceHistory P w.next clock Rounds a w.prior
      let e := R.originalCCZRootIndexEquiv w.run (L.originalJobs.trans w.jobs.symm)
      let j' := e j
      let m := cczStateMembers (j'.val*cczDistillationNodes depth) s.verifierState node
      let live := (w.run.originalCCZReplayBlock w.layout w.jobs j').liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (chosen m j)
      let q := selectedPadEquiv R member j node lam C m p
      w.run.stateAt split tracks start (V.msgBound x) τ = some s →
      read a m ((D m).symm (live,(E m q).2)) = nativeAcceptedOutputLinear P w.next (output p) (clock+Rounds) remain τ) →
    (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
      nativeAcceptedOutputLinear P (L.witness p).next (output p) clock (Rounds+remain) (L.witness p).prior
        (amplitudeDensity (cipher p)) =
      ∑ a : Path P clock Rounds, ∑ m : Pick, ∑ b : Labels, if (W m a).selected b then
        (Fintype.card (T m) : ℂ)⁻¹ • ∑ q : T m,
          read a m q (Q.originalNodePhysicalOutsideExpansion node (chosen m j) split tracks R.π (V.msgBound x)
            (W m a).publicFields b G (D m q).1 child
            (pureNodeOutside R (chosen m) j node (A m) (z m) hSlots clear order fresh retired blank (D m q).2))
        else 0 := by
  intro k clock S chosen S' T E D A z W cipher child Q
  letI : Fintype S := Fintype.ofFinite _
  letI (m : Pick) : Fintype (T m) := Fintype.ofFinite _
  intro hReject hRead
  let rd (a : Path P clock Rounds) (m : Pick) (q : S' m) (l : RegisterKeys v 3) := read a m ((D m).symm (l,(E m q).2))
  have hMean := nativeReadout_average_node R member j node L P output remain cipher rd hReject hRead
  refine hMean.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro m _
  let e := selectedPadEquiv R member j node lam C m
  have hW (q : S' m) : (A m).witness q = L.witness (e.symm q) :=
    (congrArg (A m).witness (e.apply_symm_apply q).symm).trans
      (selectedFamily_witness R member j node L m (e.symm q))
  have hGeom : (A m).HasGeometry := fun q => by rw [hW q]; exact geom _
  have hRet' (i : Root R) := R.originalCCZForestResidue_of_pastMembers k member (chosen m)
    (currentMember_past R member j node m) i (retired i) (hRet i)
  have hKet (q : S' m) : R.originalCCZForestPureKet (A m |>.witness q).layout (A m).originalJobs k
      (chosen m) gates reports hSlots clear (occupiedPadValue q) order fresh retired blank =
      R.originalCCZForestPureKet (L.witness (e.symm q)).layout L.originalJobs k member gates reports
        hSlots clear (occupiedPadValue (e.symm q)) order fresh retired blank := by
    rw [hW q]
    have he : memberPadEquiv (lam := lam) (C := C) R member (chosen m)
        (currentMember_past R member j node m) (e.symm q) = q := e.apply_symm_apply q
    simpa only [he] using pureKet_member R member (chosen m) (currentMember_past R member j node m)
      (L.witness (e.symm q)).layout L.originalJobs gates reports hSlots clear (e.symm q) order fresh retired blank
  have hMean' := selectedNode_average_of_pureKet R (chosen m) j node Q rfl (A m) hGeom a (z m) hSlots hUse hSyn hBell
    (fun q => by rw [hW q]; exact hCode _) (fun q => by rw [hW q]; exact hTape _)
    (fun q => by rw [hW q,hW (z m)]; exact hOrder _ _) clear order fresh retired blank hFresh hRet' hBlank G (read a m)
  refine Eq.trans ?_ hMean'
  apply congrArg ((_ : ℂ) • ·)
  apply Finset.sum_congr rfl
  intro q _
  have hs := congrArg (G *ᵥ ·) (hKet q).symm
  exact congrArg (fun ψ => (onNode R (chosen m) j node (A m) q a).readout ψ (rd a m q)) hs

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
