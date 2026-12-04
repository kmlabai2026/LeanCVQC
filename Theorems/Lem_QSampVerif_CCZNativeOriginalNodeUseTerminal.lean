import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeLoaded

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

private abbrev Inactive (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Raw (v : ℕ) := Fin 14 → CCZGlobalPreparationLayout.UseBankReports v
private abbrev EndCoord (v : ℕ) := (Fin 14 → RegisterBasis v 3) × (Fin 14 → RegisterBasis v 6)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Recover the complete original ambient chart from the native terminal
register, including the already read packet coordinates. The initial
inactive and outside reference is identical to its node entry chart. -/
noncomputable def originalNodeUseTerminalBasis
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Qubits ambient ≃ (NativeUseLayerRegister v split tr (14*10) (P.OriginalNodeLoadedReference node member) × Raw v) := by
  let A := AmbientPacketReference (P.fullBankPlace node member)
  let fresh := NodePostUseFresh → Report v
  let Record := UseBankReports v
  let Term := (Record × (Fin 3 → Fin 2 → Report v)) × (RegisterBasis v 3 × Inactive v)
  let bank (i : Fin 14) : (UseBankPacket → Report v) ≃ Term :=
    (Equiv.arrowCongr useBankPacketIndex (Equiv.refl _)).trans (localTerminalUseBasis v split tr (member node i) i)
  let E := P.fullNodeBankBasis node member
  let distribute : ((NativeNodeFullBank → Report v) × A) ≃ (Fin 14 → Term) × (fresh × A) :=
    (((((Equiv.sumArrowEquivProdArrow (Fin 14 × UseBankPacket) NodePostUseFresh (Report v)).trans
      ((Equiv.curry _ _ _).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans
        (Equiv.prodAssoc _ _ _)).trans ((Equiv.piCongrRight bank).prodCongr (Equiv.refl _)))
  let lower : (Fin 3 → Fin 2 → Report v) ≃ RegisterBasis v 6 :=
    (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))
  let reorder : ((Fin 14 → Term) × (fresh × A)) ≃
      (EndCoord v × P.OriginalNodeLoadedReference node member) × Raw v :=
    ⟨fun x => (((fun i => (x.1 i).2.1,fun i => lower (x.1 i).1.2),
        ((fun i => (x.1 i).2.2),x.2)),fun i => (x.1 i).1.1),
      fun x => (fun i => ((x.2 i,lower.symm (x.1.1.2 i)),(x.1.1.1 i,x.1.2.1 i)),x.1.2.2),
      fun x => by
        simp only [Equiv.symm_apply_apply,Prod.eta],
      fun x => by
        simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  exact E.trans (distribute.trans (reorder.trans
    ((nativeUseLayerTerminalEquiv v split tr _).symm.prodCongr (Equiv.refl _))))

/-- The three working outputs at the original terminal chart are the
same original data wires read by the next syndrome command. -/
theorem originalNodeUseTerminalBasis_working
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (i : Fin 14) (r : Fin 3) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    nativeUseLayerSyndromeData v split tr (E x).1 (transversalAddress i r) =
      P.decoderWorkingReport node member 0 x (transversalAddress i r) := by
  intro E
  let F := P.fullNodeBankBasis node member x
  have hc := congrFun (nativeUseLayerSyndromeData_coordinate v split tr (E x).1 i) r
  change nativeUseLayerSyndromeData v split tr (E x).1 (transversalAddress i r) =
    (nativeUseLayerTerminalEquiv v split tr _ (E x).1).1.1 i r at hc
  rw [hc]
  have h : (nativeUseLayerTerminalEquiv v split tr _ (E x).1).1.1 i r =
      F.1 (.inl (i,useBankWorkingRole (member node i) 10 r)) := by
    let L := nativeUseLayerTerminalEquiv v split tr (P.OriginalNodeLoadedReference node member)
    change (L (L.symm _)).1.1 i r = _
    rw [Equiv.apply_symm_apply]
    let a (j : Fin (Fintype.card UseBankPacket)) := F.1 (.inl (i,useBankPacketIndex.symm j))
    change (localTerminalUseBasis v split tr (member node i) i a).2.1 r = _
    rw [localTerminalUseBasis_apply]
    change F.1 (.inl (i,useBankPacketIndex.symm (useBankPacketIndex (useBankWorkingRole (member node i) 10 r)))) = _
    rw [Equiv.symm_apply_apply]
  rw [h]
  funext p
  rw [P.fullNodeBankBasis_at]
  have hp := congrFun (P.useBankOutputBasis node member i r x) p
  rw [ambientPacketBasis_used,P.useBankPlace_packet] at hp
  exact hp

/-- The original syndrome and decoder resources remain the same
untouched coordinates throughout the fourteen loaded uses. -/
theorem originalNodeUseTerminalBasis_fresh
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (j : NodePostUseFresh) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    ((E x).1).2.2.1 j = (P.fullNodeBankBasis node member x).1 (.inr j) := by
  intro E
  let U := nativeUseLayerTerminalEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change (U (E x).1).2.2.1 j = _
  change (U (U.symm _)).2.2.1 j = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The distinct physical lower tracks in the compressed terminal
register are exactly the lower words read from the original ambient
syndrome reference. -/
theorem originalNodeUseTerminalBasis_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    (nativeUseLayerTerminalEquiv v split tr _ (E x).1).1.2 i (finProdFinEquiv (g,r)) =
      (P.originalUseSyndromeReferenceBasis node member (ambientPacketBasis (P.syndromePlace node member) x).2).1
        (i,finProdFinEquiv (g,r)) := by
  intro E
  let U := nativeUseLayerTerminalEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change (U (U.symm _)).1.2 i (finProdFinEquiv (g,r)) = _
  rw [Equiv.apply_symm_apply,P.originalUseSyndromeReferenceBasis_lower]
  let F := P.fullNodeBankBasis node member x
  let a (j : Fin (Fintype.card UseBankPacket)) := F.1 (.inl (i,useBankPacketIndex.symm j))
  let z : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  let L := localTerminalUseBasis v split tr (member node i) i a
  change L.1.2 (z.symm (z (g,r))).1 (z.symm (z (g,r))).2 = _
  rw [Equiv.symm_apply_apply]
  dsimp only
  unfold L
  rw [localTerminalUseBasis_apply]
  funext p
  unfold useBankLowerReport
  change F.1 (.inl (i,useBankPacketIndex.symm
    (useBankPacketIndex (useBankLowerSlot (member node i) g r)))) p = _
  rw [Equiv.symm_apply_apply,P.fullNodeBankBasis_at,ambientPacketBasis_used,P.useBankPlace_packet]
  rfl

/-- The fixed raw record has the original physical packet coordinates. -/
theorem originalNodeUseTerminalBasis_raw
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (i : Fin 14) (s : Fin 10) (r : Fin (cczUseReadWord s).length) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    (E x).2 i s r = (P.fullNodeBankBasis node member x).1
      (.inl (i,nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get r))) := by
  intro E
  let F := P.fullNodeBankBasis node member x
  let a (j : Fin (Fintype.card UseBankPacket)) := F.1 (.inl (i,useBankPacketIndex.symm j))
  change (localTerminalUseBasis v split tr (member node i) i a).1.1 s r = _
  rw [localTerminalUseBasis_apply,localUseRecordBasis_raw]
  change F.1 (.inl (i,useBankPacketIndex.symm (useBankPacketIndex
    (nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get r))))) = _
  rw [Equiv.symm_apply_apply]

/-- The unopened original member remains the same physical packet
after all fourteen native invocations. -/
theorem originalNodeUseTerminalBasis_inactive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (i : Fin 14) (g : Fin 3) (r : GadgetMemberEndpoint 2) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    ((E x).1).2.1 i g r =
      (P.fullNodeBankBasis node member x).1 (.inl (i,terminalInactiveSlot (member node i) (g,r))) := by
  intro E
  let U := nativeUseLayerTerminalEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change (U (E x).1).2.1 i g r = _
  change (U (U.symm _)).2.1 i g r = _
  rw [Equiv.apply_symm_apply]
  let F := P.fullNodeBankBasis node member x
  let a (j : Fin (Fintype.card UseBankPacket)) := F.1 (.inl (i,useBankPacketIndex.symm j))
  change (localTerminalUseBasis v split tr (member node i) i a).2.2 g r = _
  rw [localTerminalUseBasis_apply]
  change F.1 (.inl (i,useBankPacketIndex.symm (useBankPacketIndex (terminalInactiveSlot (member node i) (g,r))))) = _
  rw [Equiv.symm_apply_apply]

theorem originalNodeUseTerminalBasis_outside
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    ((E x).1).2.2.2 = (ambientPacketBasis (P.fullBankPlace node member) x).2 := by
  intro E
  let U := nativeUseLayerTerminalEquiv v split tr (P.OriginalNodeLoadedReference node member)
  change (U (E x).1).2.2.2 = _
  change (U (U.symm _)).2.2.2 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Insert the actual retired raw table as basis labels at the end of
the use layer. An arbitrary adversarial operator on the loaded
terminal register is carried by the corresponding rectangular native
ambient operator. -/
noncomputable def originalNodeUseTerminalOuter {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Raw v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.OriginalNodeLoadedReference node member)) ℂ) :
    Matrix (Qubits n) (Qubits ambient) ℂ :=
  let E := P.originalNodeUseTerminalBasis node member split tr
  Matrix.of fun x y => if (E y).2 = records then G x (E y).1 else 0

theorem originalNodeUseTerminalOuter_mulVec {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : Raw v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.OriginalNodeLoadedReference node member)) ℂ)
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    (P.originalNodeUseTerminalOuter node member split tr records G *ᵥ ξ) =
      G *ᵥ (fun x => ξ (E.symm (x,records))) := by
  intro E
  funext x
  let f (y : Qubits ambient) := if (E y).2 = records then G x (E y).1 * ξ y else 0
  change (∑ y, (if (E y).2 = records then G x (E y).1 else 0)*ξ y) =
    ∑ a, G x a * ξ (E.symm (a,records))
  simp only [ite_mul,zero_mul]
  change (∑ y, f y) = _
  rw [← E.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
