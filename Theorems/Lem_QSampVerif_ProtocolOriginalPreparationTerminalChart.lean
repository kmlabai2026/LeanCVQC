import Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterBudget
import Theorems.Lem_QSampVerif_ProtocolFourPublicGeometry

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- The original last-column word of each copy, in its actual native row
order, beside all previous ciphertext and the external reference. -/
abbrev MBQCOriginalTerminalBasis (plans : List MBQCCopyPlan) (S : Type*) :=
  (∀ j : Fin plans.length, Fin plans[j].shape.rows → Bool) × S

/-- The exact retained native vertices of a completed graph copy, in
its original physical row order. -/
noncomputable def mbqcOriginalRosterTerminalVertex (plans : List MBQCCopyPlan) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (j : Fin plans.length) (hCols : 0 < plans[j].shape.columns) :
    MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns
      ((brickworkEdges plans[j].shape.rows plans[j].shape.columns).take (mbqcOriginalCopyProgress plans k j)) ≃
        Fin plans[j].shape.rows :=
  let q := plans[j]
  let edges := brickworkEdges q.shape.rows q.shape.columns
  let eq := (congrArg edges.take (mbqcOriginalCopyProgress_terminal plans hk j)).trans (List.take_length (l := edges))
  (Equiv.cast (congrArg (MBQCOriginalLiveVertex q.shape.rows q.shape.columns) eq)).trans
    (mbqcOriginalLive_terminal q.shape.rows q.shape.columns hCols)

/-- The native live roster becomes exactly the terminal row banks once
all original edges are processed. Later pad conversion does not move
or consume any of these coordinates. -/
noncomputable def mbqcOriginalRosterTerminalEquiv (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ}
    (hk : mbqcPlanEdgeRounds plans ≤ k) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    MBQCOriginalRosterBasis plans S k ≃ MBQCOriginalTerminalBasis plans S :=
  (Equiv.piCongrRight (fun j : Fin plans.length =>
    Equiv.arrowCongr (mbqcOriginalRosterTerminalVertex plans hk j (hCols j)) (Equiv.refl Bool))).prodCongr (Equiv.refl S)

namespace PreparationLeafPlacement

variable {kind : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement kind v base ambient sourceRounds plans)

/-- A selected output keeps its original graph-copy address in the
analytic terminal bank. -/
noncomputable def terminalCopyIndex (i : Fin L.selected.length) : Fin plans.length :=
  Fin.cast (mbqcVerifierCopies_length 0 0 sourceRounds plans) (L.copyIndex i)

private theorem terminalCopyDimensions (i : Fin L.selected.length) :
    plans[L.terminalCopyIndex i].dimensions = kind.dimensions v := by
  have h := (L.fits L.selected[i] (List.getElem_mem i.isLt)).choose_spec.1
  change (((mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]).layout.rows,
    ((mbqcVerifierCopies 0 0 sourceRounds plans)[L.copyIndex i]).layout.columns) = kind.dimensions v at h
  rw [mbqcVerifierCopies_at_zero sourceRounds plans (L.copyIndex i)] at h
  exact h

/-- The exact native analytic terminal row corresponding to a selected
leaf row later addressed by the original distillation controller. -/
noncomputable def terminalRowIndex (i : Fin L.selected.length) (a : Fin (kind.resourceRows v)) :
    Fin plans[L.terminalCopyIndex i].shape.rows :=
  ⟨a.val,a.isLt.trans_le ((kind.resourceRows_le v).trans_eq
    (congrArg Prod.fst (L.terminalCopyDimensions i)).symm)⟩

/-- Selection is an embedding into the original roster's terminal chart.
Its complement represents every remaining copy row and ciphertext. -/
noncomputable def terminalEmbedding :
    Fin L.selected.length × Fin (kind.resourceRows v) ↪ Σ j : Fin plans.length, Fin plans[j].shape.rows where
  toFun a := ⟨L.terminalCopyIndex a.1,L.terminalRowIndex a.1 a.2⟩
  inj' := by
    intro a b he
    have hCopy : L.terminalCopyIndex a.1 = L.terminalCopyIndex b.1 := congrArg Sigma.fst he
    have hv := congrArg (fun j : Fin plans.length => j.val) hCopy
    have hI : a.1 = b.1 := L.copyIndex_injective (Fin.ext hv)
    have hRow : a.2.val = b.2.val :=
      congrArg (fun x : Σ j : Fin plans.length, Fin plans[j].shape.rows => x.2.val) he
    exact Prod.ext hI (Fin.ext hRow)

/-- The native terminal chart and the actual controller's selected leaf
placement use the very same original physical ciphertext address. -/
theorem terminalEmbedding_wireValue (i : Fin L.selected.length) (a : Fin (kind.resourceRows v)) :
    let j := L.terminalCopyIndex i
    let row := L.terminalRowIndex i a
    (L.placement (i,a)).val = base+mbqcPlanVertices (plans.take j.val)+
      (plans[j].shape.columns-1)*plans[j].shape.rows+row.val := by
  intro j row
  have hRows : plans[j].shape.rows = (kind.dimensions v).1 := congrArg Prod.fst (L.terminalCopyDimensions i)
  have hColumns : plans[j].shape.columns = (kind.dimensions v).2 := congrArg Prod.snd (L.terminalCopyDimensions i)
  change (L.wire i a).val = _
  rw [L.wire_publicValue]
  change base+mbqcPlanVertices (plans.take j.val)+((kind.dimensions v).2-1)*(kind.dimensions v).1+a.val =
    base+mbqcPlanVertices (plans.take j.val)+(plans[j].shape.columns-1)*plans[j].shape.rows+a.val
  rw [hRows,hColumns]

/-- The verifier looks up the selected leaf's binary pad at exactly
the key index of the same original native terminal coordinate. -/
theorem terminalEmbedding_keyIndex (i : Fin L.selected.length) (a : Fin (kind.resourceRows v))
    (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns) :
    let j := L.terminalEmbedding (i,a)
    mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans) (L.copyIndex i).val a.val =
      ((mbqcOriginalTerminalSizes plans).take j.1.val).sum+j.2.val := by
  intro j
  unfold mbqcTerminalKeyIndex
  rw [mbqcOriginalTerminalSizes_actual plans sourceRounds hCols]
  rfl

end PreparationLeafPlacement
end QSampVerif
