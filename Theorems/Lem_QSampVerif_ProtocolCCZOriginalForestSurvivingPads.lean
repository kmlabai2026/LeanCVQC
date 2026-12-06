import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRecordedOrder
import Theorems.Lem_QSampVerif_CCZNativeOriginalParentRetiredCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
variable (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)

noncomputable section

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length
private abbrev Rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev PadAt (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)
private abbrev Outside := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
  (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev RetiredWord (v : ℕ) := Use v × Tail v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- The actual physical pad table carries the same outside coordinates
and exactly the new retained key at this original node. -/
theorem originalCCZForestPadValues_survive
    (tr : Fin 4 ≃ Bool × Fin 2) (p : PadAt (lam := lam) (C := C) R member (Rank R j node))
    (q : PadAt (lam := lam) (C := C) R member (Rank R j node+1)) :
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tr
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    (E p).2 = (D q).2 →
    (∀ a ∈ Outside (lam := lam) (C := C) R member j node,
      OriginalCCZPhysicalBoundaryFamily.occupiedPadValue q a = OriginalCCZPhysicalBoundaryFamily.occupiedPadValue p a) ∧
    (∀ r, OriginalCCZPhysicalBoundaryFamily.occupiedPadValue q (.inl (j,node.retainedPacket (member j) r)) = (D q).1 r) := by
  intro E D hOutside
  constructor
  · intro a ha
    let k : Outside (lam := lam) (C := C) R member j node := ⟨a,ha⟩
    have hE := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tr p).2.2 k
    have hD := R.originalCCZForestNextPadEquiv_outside (lam := lam) (C := C) member j node q k
    have h := congrFun hOutside k
    rw [hE,hD] at h
    exact (OriginalCCZPhysicalBoundaryFamily.occupiedPadValue_at q _).trans
      (h.symm.trans (OriginalCCZPhysicalBoundaryFamily.occupiedPadValue_at p _).symm)
  · intro r
    exact (OriginalCCZPhysicalBoundaryFamily.occupiedPadValue_at q _).trans
      (R.originalCCZForestNextPadEquiv_parent (lam := lam) (C := C) member j node r q).symm

/-- Each later supply packet is on the present node's surviving
outside pad tape. -/
theorem originalCCZForestFutureSupply_outside
    (i : Roots R) (n : CCZTreeNode depth)
    (future : n ∈ R.originalCCZTreeRest (Rank R j node+1) i) (a : CCZNodeAuxPacket) :
    (.inl (i,.inr (n,a)) : R.OriginalCCZForestSlot lam C) ∈ Outside (lam := lam) (C := C) R member j node := by
  have hs : (.inl (i,.inr (n,a)) : R.OriginalCCZForestSlot lam C) ∈
      R.originalCCZForestSlots lam C (Rank R j node+1) member :=
    Or.inr ⟨n,future,a,rfl⟩
  rw [R.originalCCZForestSlots_next lam C member j node] at hs
  rcases hs with hp | ho
  · obtain ⟨r,hr⟩ := hp
    have hRoot : j = i := congrArg Prod.fst (Sum.inl.inj hr)
    have hNode : node = n := congrArg Prod.fst (Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj hr)))
    subst i
    subst n
    exact (Nat.not_succ_le_self _ ((R.mem_originalCCZTreeRest_iff _ _ _).1 future)).elim
  · exact ho

/-- Add only the current original fixed raw retired word to the
already carried coherent exterior. -/
noncomputable def originalCCZForestRetiredUpdate {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (retired : Roots R → QState ambient) (raw : RetiredWord v) : Roots R → QState ambient :=
  Function.update retired j (fun x =>
    if (Q.originalNodeRetiredParentPlacement node (member j) split tr x).2 = raw then retired j x else 0)

/-- The exact retired-word update has no support on any live or future
node wire. It preserves the earlier coherent exterior. -/
theorem originalCCZForestRetiredUpdate_supported {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hPlace : Q.place = (R.rootAt j).layout.place)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (retired : Roots R → QState ambient) (raw : RetiredWord v)
    (hRet : ∀ i, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (Rank R j node) i) (retired i)) :
    ∀ i, (R.rootAt i).layout.TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (Rank R j node+1) i)
      (R.originalCCZForestRetiredUpdate member j node Q split tr retired raw i) := by
  intro i
  by_cases hi : i = j
  · subst i
    rw [(R.originalCCZTreePrefix_next node (j := j)).2]
    intro x y hxy
    have hn := hxy node (by simp)
    have hn' : Q.RetiredAgree node (member j) x y := by
      simpa only [RetiredAgree,hPlace] using hn
    have hWords := Q.originalNodeRetiredParentPlacement_reports_congr node (member j) split tr hn'
    have hOld : retired j x = retired j y := hRet j x y
      (fun n hn => hxy n (List.mem_append_left _ hn))
    simp only [originalCCZForestRetiredUpdate,Function.update_self,hWords,hOld]
  · rw [R.originalCCZTreePrefix_other hi node,originalCCZForestRetiredUpdate,Function.update_of_ne hi]
    exact hRet i

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
