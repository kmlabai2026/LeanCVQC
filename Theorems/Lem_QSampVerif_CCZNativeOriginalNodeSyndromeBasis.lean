import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeGoodInput

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Syndrome (v : ℕ) :=
  RegisterBasis v 42 × ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v))

/-- The consumed source rows are outside the original next syndrome
message. Fixing the latter's live input chart leaves all the original
native use records unchanged. -/
theorem originalNodeUseTerminalBasis_rawFiber
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let r := (ambientPacketBasis (P.syndromePlace node member) x).2
    (E x).2 = (E (P.syndromeFiberBase node member r)).2 := by
  intro E r
  let S := P.syndromePlace node member
  let y := P.syndromeFiberBase node member r
  have hFiber : (ambientPacketBasis S y).2 = r := by
    let T := ambientPacketBasis S
    change (T (T.symm (0,r))).2 = r
    rw [Equiv.apply_symm_apply]
  funext i s j p
  change (E x).2 i s j p = (E y).2 i s j p
  rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,
    P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
  let slot := nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get j)
  let w := finProdFinEquiv p
  have hSlot (k : Fin 3) : slot ≠ useBankOutputSlot node member i k :=
    terminalRaw_ne_work split tr (member node i) i ⟨s,j⟩ k
  have hNot : P.place (node.useBankPacket member i slot,w) ∉ Set.range S := by
    have h := (P.useBankRetired_mem_nodeMemory node member i slot hSlot w).1
    rw [P.useBankPlace_packet] at h
    exact h
  let a : {k : Fin ambient // k ∉ Set.range S} := ⟨P.place (node.useBankPacket member i slot,w),hNot⟩
  change packetBit (x a.val) = packetBit (y a.val)
  apply congrArg packetBit
  exact (ambientPacketBasis_unused S x a).symm.trans
    ((congrFun hFiber.symm a).trans (ambientPacketBasis_unused S y a))

/-- Exactly the remaining original packet factors, distinct from the
physical syndrome data and checker slots. -/
abbrev OriginalNodeSyndromeResidual := SyndromeRetiredBank v × (P.Spectator node member × Raw v)

/-- Separate the literal unopened check labels from their compressed spectators. -/
def originalNodeLoadedSyndromeSplit :
    P.Load node member ≃ ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × P.Spectator node member where
  toFun r := ((fun j c => r.2.1 (.inl (j,c)),fun j c => r.2.1 (.inr (.inl (j,c)))),
    P.originalNodeLoadedSpectators node member r)
  invFun r := (r.2.1,Sum.elim (fun a => r.1.1 a.1 a.2)
    (Sum.elim (fun a => r.1.2 a.1 a.2) r.2.2.1),r.2.2.2)
  left_inv r := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    rcases j with ⟨j,c⟩ | (⟨j,c⟩ | j) <;> rfl
  right_inv r := rfl

/-- Split the complete original native terminal into the syndrome
packet slots, retired packets, unopened resources and fixed raw rows. -/
noncomputable def originalNodeCompressedSyndromeBasis
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Qubits ambient ≃ Syndrome v × P.OriginalNodeSyndromeResidual node member := by
  let N := nativeUseLayerSyndromeBankEquiv (Ref := P.Load node member) v split tr
  let R := P.originalNodeLoadedSyndromeSplit node member
  let L := SyndromeRetiredBank v
  let A := RegisterBasis v 42
  let B := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
  let U : (A × (L × (B × P.Spectator node member))) × Raw v ≃ Syndrome v × P.OriginalNodeSyndromeResidual node member :=
    ⟨fun x => ((x.1.1,x.1.2.2.1),x.1.2.1,x.1.2.2.2,x.2),
      fun x => ((x.1.1,x.2.1,x.1.2,x.2.2.1),x.2.2.2),fun _ => rfl,fun _ => rfl⟩
  exact (P.originalNodeUseTerminalBasis node member split tr).trans
    ((N.prodCongr (Equiv.refl _)).trans
      ((((Equiv.refl A).prodCongr ((Equiv.refl L).prodCongr R)).prodCongr (Equiv.refl _)).trans U))

theorem originalNodeCompressedSyndromeBasis_fst
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeCompressedSyndromeBasis node member split tr x).1 =
      syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1 := by
  refine Prod.ext (P.originalNodeUseTerminalBasis_syndromeData node member split tr x) (Prod.ext ?_ ?_)
  · funext j c
    exact P.originalNodeUseTerminalBasis_checkX node member split tr x j c
  · funext j c
    exact P.originalNodeUseTerminalBasis_checkZ node member split tr x j c

theorem originalNodeCompressedSyndromeBasis_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeCompressedSyndromeBasis node member split tr x).2.1 =
      (P.originalUseSyndromeReferenceBasis node member (ambientPacketBasis (P.syndromePlace node member) x).2).1 := by
  let E := P.originalNodeUseTerminalBasis node member split tr
  let T := nativeUseLayerSyndromeBankEquiv (Ref := P.Load node member) v split tr
  change (T (E x).1).2.1 = _
  funext a
  obtain ⟨i,j⟩ := a
  rw [nativeUseLayerSyndromeBankEquiv_retired]
  exact congrFun (congrFun (P.originalNodeUseTerminalBasis_lowerBank node member split tr x) i) j

private theorem originalNodeCompressedSyndromeBasis_sndFiber
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeCompressedSyndromeBasis node member split tr
    let r := (ambientPacketBasis (P.syndromePlace node member) x).2
    (E x).2 = (E (P.syndromeFiberBase node member r)).2 := by
  intro E r
  let y := P.syndromeFiberBase node member r
  have hFiber : (ambientPacketBasis (P.syndromePlace node member) y).2 = r := by
    let T := ambientPacketBasis (P.syndromePlace node member)
    change (T (T.symm (0,r))).2 = r
    rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · rw [P.originalNodeCompressedSyndromeBasis_lower,P.originalNodeCompressedSyndromeBasis_lower,hFiber]
  · exact Prod.ext (P.originalNodeLoadedSpectators_syndromeFiber node member split tr x)
      (P.originalNodeUseTerminalBasis_rawFiber node member split tr x)

/-- Reindex the literal syndrome complement into its actual lower rows,
untouched compressed spectators and consumed original raw record. -/
noncomputable def originalNodeCompressedSyndromeResidualBasis
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    P.Ref node member ≃ P.OriginalNodeSyndromeResidual node member := by
  let E := P.originalNodeCompressedSyndromeBasis node member split tr
  let C := ambientPacketBasis (P.syndromePlace node member)
  let D := syndromeRegisterBasis (Report v)
  let zero := D (0 : RegisterBasis v 78)
  let f (r : P.Ref node member) := (E (C.symm (0,r))).2
  have hComplete (r : P.Ref node member) : E (C.symm (0,r)) = (zero,f r) := by
    refine Prod.ext ?_ rfl
    rw [P.originalNodeCompressedSyndromeBasis_fst,C.apply_symm_apply]
  have hReturn (s : P.OriginalNodeSyndromeResidual node member) :
      C (E.symm (zero,s)) = (0,(C (E.symm (zero,s))).2) := by
    refine Prod.ext (D.injective ?_) rfl
    have h := P.originalNodeCompressedSyndromeBasis_fst node member split tr (E.symm (zero,s))
    change (E (E.symm (zero,s))).1 = _ at h
    rw [E.apply_symm_apply] at h
    exact h.symm
  refine ⟨f,fun s => (C (E.symm (zero,s))).2,?_,?_⟩
  · intro r
    change (C (E.symm (zero,f r))).2 = r
    rw [← hComplete,E.symm_apply_apply,C.apply_symm_apply]
  · intro s
    change (E (C.symm (0,(C (E.symm (zero,s))).2))).2 = s
    rw [← hReturn,C.symm_apply_apply,E.apply_symm_apply]

theorem originalNodeCompressedSyndromeBasis_physical
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeCompressedSyndromeBasis node member split tr
    let C := ambientPacketBasis (P.syndromePlace node member)
    let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
    E x = (syndromeRegisterBasis (Report v) (C x).1,R (C x).2) :=
  Prod.ext (P.originalNodeCompressedSyndromeBasis_fst node member split tr x)
    (P.originalNodeCompressedSyndromeBasis_sndFiber node member split tr x)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
