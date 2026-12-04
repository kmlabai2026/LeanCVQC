import Theorems.Lem_QSampVerif_CCZNativeOriginalNodeSyndromeSpectators
import Theorems.Lem_QSampVerif_CCZNativeOriginalUseGoodSyndrome
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeFaultRead

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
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

/-- Product of the unopened original syndrome ancilla columns on the
actual compressed use reference. -/
noncomputable def originalLoadedAncillaryAmplitude
    (A : SyndromeRegisters (Report v → Unit → ℂ)) (r : P.Load node member) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (r.2.1 (.inr (.inl (j,c)))) ()) *
    ∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (r.2.1 (.inl (j,c))) ()

private theorem originalNodeUseTerminalBasis_checkX
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (j c : Fin 3) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let b := syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1
    ((E x).1).2.2.1 (.inl (j,c)) = b.2.1 j c := by
  intro E b
  rw [P.originalNodeUseTerminalBasis_fresh]
  funext u
  change (P.fullNodeBankBasis node member x).1 (.inr (.inl (j,c))) u =
    (ambientPacketBasis (P.syndromePlace node member) x).1 (syndromeXSite j c) u
  rw [P.fullNodeBankBasis_at,ambientPacketBasis_used]
  change packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.checkX j c),finProdFinEquiv u))) =
    packetBit (x (P.place (node.syndromePacket member (syndromeXSite j c),finProdFinEquiv u)))
  apply congrArg (packetBit ∘ x)
  apply congrArg (fun a => P.place (a,finProdFinEquiv u))
  change _ = Sum.inr (node,match syndromeSites.symm (syndromeXSite j c) with
    | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)
  rw [show syndromeSites.symm (syndromeXSite j c) = .inr (.inl (j,c)) from syndromeSites.symm_apply_apply _]

private theorem originalNodeUseTerminalBasis_checkZ
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : Qubits ambient) (j : Fin 3) (c : Fin 9) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let b := syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1
    ((E x).1).2.2.1 (.inr (.inl (j,c))) = b.2.2 j c := by
  intro E b
  rw [P.originalNodeUseTerminalBasis_fresh]
  funext u
  change (P.fullNodeBankBasis node member x).1 (.inr (.inr (.inl (j,c)))) u =
    (ambientPacketBasis (P.syndromePlace node member) x).1 (syndromeZSite j c) u
  rw [P.fullNodeBankBasis_at,ambientPacketBasis_used]
  change packetBit (x (P.place (.inr (node,CCZNodeAuxPacket.checkZ j c),finProdFinEquiv u))) =
    packetBit (x (P.place (node.syndromePacket member (syndromeZSite j c),finProdFinEquiv u)))
  apply congrArg (packetBit ∘ x)
  apply congrArg (fun a => P.place (a,finProdFinEquiv u))
  change _ = Sum.inr (node,match syndromeSites.symm (syndromeZSite j c) with
    | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
    | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c)
  rw [show syndromeSites.symm (syndromeZSite j c) = .inr (.inr (j,c)) from syndromeSites.symm_apply_apply _]

/-- The original clear logical input at the syndrome boundary, carrying
the exact retired lower packets and all untouched spectators. -/
noncomputable def originalNodeSyndromeLogicalInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (ψ : Blocks Logical → P.Spectator node member → ℂ) (j : Blocks Logical) (r : P.Ref node member) : ℂ :=
  let E := P.originalNodeUseTerminalBasis node member split tr
  let y := P.syndromeFiberBase node member r
  let l := P.originalUseSyndromeLowerBank node member r
  (∏ i, nativeUseClearLower v tr 3 (l i)) *
    (PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j (P.originalNodeLoadedSpectators node member ((E y).1).2))

theorem originalNodeUseTerminalBasis_lowerBank
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let S := ambientPacketBasis (P.syndromePlace node member) x
    (nativeUseLayerTerminalEquiv v split tr _ (E x).1).1.2 = P.originalUseSyndromeLowerBank node member S.2 := by
  intro E S
  funext i j
  let e : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  obtain ⟨⟨g,s⟩,rfl⟩ := e.surjective j
  exact P.originalNodeUseTerminalBasis_lower node member split tr x i g s

theorem originalNodeUseTerminalBasis_syndromeData
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let S := ambientPacketBasis (P.syndromePlace node member) x
    nativeUseLayerSyndromeData v split tr (E x).1 = (syndromeRegisterBasis (Report v) S.1).1 := by
  intro E S
  funext j
  let e : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  obtain ⟨⟨s,i⟩,rfl⟩ := e.surjective j
  have h := P.originalNodeUseTerminalBasis_working node member split tr x i s
  dsimp only at h
  rw [← P.syndromeData_eq_decoderWorking] at h
  exact h

theorem originalNodeUseTerminalBasis_ancillary
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient)
    (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let w := syndromeRegisterBasis (Report v) (ambientPacketBasis (P.syndromePlace node member) x).1
    P.originalLoadedAncillaryAmplitude node member A ((E x).1).2 =
      (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (w.2.2 j c) ()) * ∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (w.2.1 j c) () := by
  intro E w
  let r := ((E x).1).2
  have hx (j c : Fin 3) : r.2.1 (.inl (j,c)) = w.2.1 j c :=
    P.originalNodeUseTerminalBasis_checkX node member split tr x j c
  have hz (j : Fin 3) (c : Fin 9) : r.2.1 (.inr (.inl (j,c))) = w.2.2 j c :=
    P.originalNodeUseTerminalBasis_checkZ node member split tr x j c
  change (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (r.2.1 (.inr (.inl (j,c)))) ()) *
    (∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (r.2.1 (.inl (j,c))) ()) = _
  simp only [hx,hz]

/-- The compressed original all-good use state extends to the literal
initial physical syndrome cut for arbitrary original joint spectators
and the same separately supplied syndrome auxiliary columns. -/
theorem originalNodeCompressedGood_syndromeInput
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : Blocks Logical → P.Spectator node member → ℂ) (A : SyndromeRegisters (Report v → Unit → ℂ)) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let seed (j : Blocks Logical) (r : P.Load node member) :=
      originalLoadedAncillaryAmplitude P node member A r * ψ j (P.originalNodeLoadedSpectators node member r)
    let ideal (d : NativeUseLayerData) (r : P.Load node member) :=
      encodeThree seed (transversalBasis (transversalQuestions.symm d)) r
    let φ := P.originalNodeSyndromeLogicalInput node member split tr ψ
    (fun x => nativeUseClearLayerEncode v split tr b (14*10)
      (fun a => nativeUseLayerIdealCCZ ideal (nativeUseLayerFinalBits a)) (E x).1) =
      ambientPacketState (P.syndromePlace node member) (syndromeReadProduct (sourceClearSyndromeData v φ) A) := by
  intro E seed ideal φ
  funext x
  have h := originalUseGoodTerminal_syndrome split tr b seed (E x).1
  dsimp only at h
  rw [h]
  let S := ambientPacketBasis (P.syndromePlace node member) x
  let w := syndromeRegisterBasis (Report v) S.1
  let y := P.syndromeFiberBase node member S.2
  let r := ((E x).1).2
  let l := (nativeUseLayerTerminalEquiv v split tr _ (E x).1).1.2
  let f (r : P.Load node member) := originalLoadedAncillaryAmplitude P node member A r
  let g := P.originalNodeLoadedSpectators node member
  let ξ (j : Blocks Logical) (t : P.Spectator node member) := PauliBinary.sign (parity j.1 j.2.1 j.2.2) * ψ j t
  have hLF : l = P.originalUseSyndromeLowerBank node member S.2 :=
    P.originalNodeUseTerminalBasis_lowerBank node member split tr x
  have hData : nativeUseLayerSyndromeData v split tr (E x).1 = w.1 :=
    P.originalNodeUseTerminalBasis_syndromeData node member split tr x
  have hF : g r = g ((E y).1).2 := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  have hf : f r = (∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (w.2.2 j c) ()) * ∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (w.2.1 j c) () :=
    P.originalNodeUseTerminalBasis_ancillary node member split tr x A
  have hs : (fun j t => PauliBinary.sign (parity j.1 j.2.1 j.2.2) * seed j t) =
      fun j t => f t * ξ j (g t) := by
    funext j t
    exact mul_left_comm _ _ _
  change (∏ i, nativeUseClearLower v tr 3 (l i)) *
    sourceClearSyndromeData v _ (nativeUseLayerSyndromeData v split tr (E x).1) r =
      ((∏ j : Fin 3, ∏ c : Fin 9, A.1 j c (w.2.2 j c) ()) *
        ∏ j : Fin 3, ∏ c : Fin 3, A.2 j c (w.2.1 j c) ()) * sourceClearSyndromeData v φ w.1 S.2
  rw [hs,sourceClearSyndromeData_mulRef,hData,hF,hLF,hf]
  let h (s : P.Ref node member) := ∏ i, nativeUseClearLower v tr 3 (P.originalUseSyndromeLowerBank node member s i)
  let e (s : P.Ref node member) := g ((E (P.syndromeFiberBase node member s)).1).2
  change h S.2 * (_ * sourceClearSyndromeData v ξ w.1 (e S.2)) =
    _ * sourceClearSyndromeData v (fun j s => h s * ξ j (e s)) w.1 S.2
  rw [sourceClearSyndromeData_mulRef]
  exact mul_left_comm _ _ _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
