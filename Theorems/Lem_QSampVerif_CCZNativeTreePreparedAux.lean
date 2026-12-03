import Theorems.Lem_QSampVerif_CCZNativeTreeOuterSeed
import Theorems.Lem_QSampVerif_ProtocolCCZOriginalPacketKeys
import Theorems.Lem_QSampVerif_GadgetDistilledSupply

set_option autoImplicit false
set_option maxRecDepth 5750
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation GardenHose
open scoped Classical

theorem originalOuterResource_kind (r : Fin 3) (i : Fin 14) :
    (cczPreparedAuxPacketEquiv (CCZNodeAuxPacket.outer r i)).kind =
      if i.val < 5 then PreparationTreeKind.plus else PreparationTreeKind.zero := by decide +revert

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v))
variable (R : HonestPlacedNodeReplay (v:=v) node member split tr π)

/-- The verifier's original typed root key, including the terminal
lower-track CNOT updates in each ordered auxiliary bank. -/
noncomputable def originalPacketPad (p : CCZTreePacket depth) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    Pad (Positions v) :=
  let o := P.originalPacketKey p hDigits
  nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row

/-- An entire packet read from its independently addressed original
auxiliary job. -/
noncomputable def auxPacketBasis (x : Qubits ambient) (a : CCZNodeAuxPacket) : Report v :=
  P.decoderPacketReport x (.inr (node,a))

noncomputable def postFourOuter (K : CCZNodeAuxPacket → Pad (Positions v)) (x : Qubits ambient) : ℂ :=
  ∏ r : Fin 42,
    let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r
    let which := CCZNodeAuxPacket.outer a.1 a.2
    encrypt π (K which) (encodeWithTraps v (fun b (_ : Unit) => outerResourceSeed a.2 b))
      (P.auxPacketBasis node x which) ()

noncomputable def postFourSyndrome (K : CCZNodeAuxPacket → Pad (Positions v)) (x : Qubits ambient) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 3, let a := CCZNodeAuxPacket.checkX j c
    encrypt π (K a) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) (P.auxPacketBasis node x a) ()) *
  (∏ j : Fin 3, ∏ c : Fin 9, let a := CCZNodeAuxPacket.checkZ j c
    cipherBasis v π (K a) false (P.auxPacketBasis node x a))

noncomputable def postFourHadamards (K : CCZNodeAuxPacket → Pad (Positions v)) (x : Qubits ambient) : ℂ :=
  ∏ h : Fin 67, encryptedHadamardResource v π (K (CCZNodeAuxPacket.hadamard h 0)) (K (CCZNodeAuxPacket.hadamard h 1))
    (P.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 0)) (P.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 1))

/-- The exact quotient of the original preparation keys by the roles
already consumed before the native node. Data input, measured syndrome
and H endpoint keys are stated in the original physical job slots. -/
structure PostFourBasicPads (K : CCZNodeAuxPacket → Pad (Positions v)) : Prop where
  outer : ∀ j : Fin 42, let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
    R.initialKeys j = K (CCZNodeAuxPacket.outer a.1 a.2)
  checkX : ∀ j c, (syndromeReportKeys R.syndromeKeys).2 j c = K (CCZNodeAuxPacket.checkX j c)
  checkZ : ∀ j c, (syndromeReportKeys R.syndromeKeys).1 j c = K (CCZNodeAuxPacket.checkZ j c)
  decoderH : ∀ g, R.decoderKeys g = (K (CCZNodeAuxPacket.decoderH g 0),K (CCZNodeAuxPacket.decoderH g 1))
  useH : ∀ i (h : Fin 4) (s : Fin 2), (literalUseReplayAux split tr π (R.pads i) (R.decoded i)).hadamard h s =
    K (CCZNodeAuxPacket.useH i h s)

private theorem placedSyndromeFresh_postFour (K : CCZNodeAuxPacket → Pad (Positions v))
    (h : PostFourBasicPads node member split tr π R K) (x : Qubits ambient) :
    P.placedSyndromeFreshColumn node member π R.syndromeKeys x = P.postFourSyndrome node π K x := by
  unfold placedSyndromeFreshColumn syndromeFreshColumn postFourSyndrome
  dsimp only
  let q := P.syndromePlace node member
  have hX (j c : Fin 3) :
      (ambientPacketBasis q x).1 (syndromeXSite j c) = P.auxPacketBasis node x (CCZNodeAuxPacket.checkX j c) := by
    funext p
    rw [ambientPacketBasis_used]
    change packetBit (x (P.place (node.syndromePacket member (syndromeSites (.inr (.inl (j,c)))),finProdFinEquiv p))) = _
    have he : node.syndromePacket member (syndromeSites (.inr (.inl (j,c)))) =
        .inr (node,CCZNodeAuxPacket.checkX j c) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (j,c)))) with
        | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
        | .inr (.inl (r,t)) => CCZNodeAuxPacket.checkX r t
        | .inr (.inr (r,t)) => CCZNodeAuxPacket.checkZ r t) = _
      rw [Equiv.symm_apply_apply]
    rw [he]
    rfl
  have hZ (j : Fin 3) (c : Fin 9) :
      (ambientPacketBasis q x).1 (syndromeZSite j c) = P.auxPacketBasis node x (CCZNodeAuxPacket.checkZ j c) := by
    funext p
    rw [ambientPacketBasis_used]
    change packetBit (x (P.place (node.syndromePacket member (syndromeSites (.inr (.inr (j,c)))),finProdFinEquiv p))) = _
    have he : node.syndromePacket member (syndromeSites (.inr (.inr (j,c)))) =
        .inr (node,CCZNodeAuxPacket.checkZ j c) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (j,c)))) with
        | .inl (r,i) => CCZNodeAuxPacket.useOutput (member node i) i r
        | .inr (.inl (r,t)) => CCZNodeAuxPacket.checkX r t
        | .inr (.inr (r,t)) => CCZNodeAuxPacket.checkZ r t) = _
      rw [Equiv.symm_apply_apply]
    rw [he]
    rfl
  change (∏ j : Fin 3, ∏ c : Fin 3, encrypt π ((syndromeReportKeys R.syndromeKeys).2 j c)
    (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false)) ((ambientPacketBasis q x).1 (syndromeXSite j c)) ()) *
    (∏ j : Fin 3, ∏ c : Fin 9, cipherBasis v π ((syndromeReportKeys R.syndromeKeys).1 j c) false
      ((ambientPacketBasis q x).1 (syndromeZSite j c))) = _
  simp only [hX,hZ,h.checkX,h.checkZ]


private theorem placedOuter_postFour (K : CCZNodeAuxPacket → Pad (Positions v))
    (h : PostFourBasicPads node member split tr π R K) (x : Qubits ambient) :
    let q := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    encodeRegister v 42 π R.initialKeys
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis q x).1 () = P.postFourOuter node π K x := by
  intro q
  rw [initializeThreeOuterBlocks_cipher_product]
  unfold postFourOuter
  apply Finset.prod_congr rfl
  intro j _
  let e : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  let a := e.symm j
  rw [h.outer j]
  have he : (ambientPacketBasis q x).1 j = P.auxPacketBasis node x (CCZNodeAuxPacket.outer a.1 a.2) := by
    funext p
    rw [ambientPacketBasis_used]
    change packetBit (x (P.place (cczEncoderPacket node j,finProdFinEquiv p))) = _
    rfl
  rw [he]

/-- The fresh selected controlled member and the two lower-zero inputs
read in the original and independently addressed physical bank. -/
noncomputable def placedControlledAux (i : Fin 14) (g : Fin 3) (x : Qubits ambient) : ℂ :=
  let chosen := useDecodedBit (R.decoded i).2.2
  let aux := literalUseReplayAux split tr π (R.pads i) (R.decoded i)
  let m := member node i
  controlledResourceCipher split tr π (aux.left g) (aux.right g) (aux.output g) (chosen g)
    (fun j => P.auxPacketBasis node x (controlledUseResourceAddress node member i g (nativeControlledResourceRole split tr j)))
    (fun j => P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((m g,false,(tr j).1,(tr j).2),1)))

/-- The inactive partner of every selected controlled resource, in the
same independent original packet coordinates as the post-four-ary bank. -/
noncomputable def placedInactiveAux (i : Fin 14) (x : Qubits ambient) : Fin 3 → GadgetMemberEndpoint 2 → Report v :=
  fun g e => P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((!(member node i g),e.1),e.2))

private theorem invocationFresh_postFour (K : CCZNodeAuxPacket → Pad (Positions v))
    (h : PostFourBasicPads node member split tr π R K) (i : Fin 14) (x : Qubits ambient) :
    P.invocationFresh node member split tr π R i x =
      (∏ g : Fin 4, encryptedHadamardResource v π (K (CCZNodeAuxPacket.useH i g 0)) (K (CCZNodeAuxPacket.useH i g 1))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i g 0)) (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i g 1))) *
      ((∏ g : Fin 3, P.placedControlledAux node member split tr π R i g x) * R.inactive i (P.placedInactiveAux node member i x)) := by
  let chosen := useDecodedBit (R.decoded i).2.2
  let order := R.order i
  let a := (ambientPacketBasis (P.useBankPlace node member i) x).1
  let b := a ∘ nativeUseMemberPerm order
  let aux := literalUseReplayAux split tr π (R.pads i) (R.decoded i)
  have hMember : member node i = orderedNativeUseMembers chosen order := R.member_eq i
  have hH (g : Fin 4) (s : Fin 2) :
      b (useBankPacketIndex (.inr (.inl (g,s)))) = P.auxPacketBasis node x (CCZNodeAuxPacket.useH i g s) := by
    unfold b
    rw [Function.comp_apply,nativeUseMemberPerm_packet]
    change a (useBankPacketIndex (.inr (.inl (g,s)))) = _
    funext p
    unfold a
    rw [ambientPacketBasis_used,P.useBankPlace_packet]
    rfl
  have hOut (g : Fin 3) (r : Fin 4) :
      b (useBankPacketIndex (.inr (.inr (.inl (g,((chosen g,false,(tr r).1,(tr r).2),1)))))) =
        P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g (((member node i) g,false,(tr r).1,(tr r).2),1)) := by
    unfold b
    rw [Function.comp_apply,nativeUseMemberPerm_packet,hMember]
    funext p
    unfold a
    rw [ambientPacketBasis_used,P.useBankPlace_packet]
    rfl
  have hIn (g : Fin 3) (j : BellResourceSite (controlledInputSites split tr)) :
      b (nativeLocalUseWires split tr chosen i (cczUseControlCut g) (cczUseControlledRoleIndex g j.val)) =
      P.auxPacketBasis node x (controlledUseResourceAddress node member i g (nativeControlledResourceRole split tr j)) := by
    let s := cczUseControlCut g
    let r := cczUseControlledRoleIndex g j.val
    have hW : nativeLocalUseWires split tr (member node i) i s =
        (nativeLocalUseWires split tr chosen i s).trans (nativeUseMemberPerm order).toEmbedding := by
      rw [hMember]
      exact nativeLocalUseWires_ordered split tr chosen order i s
    change a ((nativeLocalUseWires split tr chosen i s).trans (nativeUseMemberPerm order).toEmbedding r) = _
    rw [← hW]
    funext p
    unfold a
    rw [ambientPacketBasis_used]
    have hRead := P.useReadPlace_eq_bank node member split tr i s
    have hRole := node.useReadBankRole_local member split tr i s
    change packetBit (x (P.useBankPlace node member i
      (nativeLocalUseWires split tr (member node i) i s r,finProdFinEquiv p))) = _
    have hRow : useReadBankWires node member split tr i s = nativeLocalUseWires split tr (member node i) i s := by
      unfold useReadBankWires nativeLocalUseWires
      rw [hRole]
    rw [← hRow]
    change packetBit (x (((useReadBankWires node member split tr i s).prodMap (Function.Embedding.refl _)).trans
      (P.useBankPlace node member i) (r,finProdFinEquiv p))) = _
    rw [← hRead]
    rw [P.useReadPlace_controlled_resource node member i split tr g j.val (nativeControlledResourceRole split tr j)
      (nativeControlledResourceRole_eq split tr j) (finProdFinEquiv p)]
    rfl
  have hInactive : literalUseInactiveBankBasis chosen b = P.placedInactiveAux node member i x := by
    funext g e
    change b (useBankPacketIndex (terminalInactiveSlot chosen (g,e))) = _
    unfold b
    rw [Function.comp_apply,nativeUseMemberPerm_packet]
    rcases e with ⟨⟨half,lo,j⟩,s⟩
    have hBit : xor (!chosen g) (order g) = !(member node i g) := by
      rw [hMember]
      change xor (!chosen g) (order g) = !(xor (chosen g) (order g))
      cases chosen g <;> cases order g <;> rfl
    change a (useBankPacketIndex (.inr (.inr (.inl (g,((xor (!chosen g) (order g),half,lo,j),s)))))) = _
    rw [hBit]
    funext p
    unfold a placedInactiveAux
    rw [ambientPacketBasis_used,P.useBankPlace_packet]
    rfl
  change literalLocalUseResourceTail split tr chosen i π aux 0 b * R.inactive i (literalUseInactiveBankBasis chosen b) = _
  have hPad (g : Fin 4) (s : Fin 2) : aux.hadamard g s = K (CCZNodeAuxPacket.useH i g s) := h.useH i g s
  unfold literalLocalUseResourceTail
  simp only [Fin.val_zero,Nat.zero_le,if_true,hH,hPad,hInactive,mul_assoc]
  apply congrArg (fun z : ℂ => _ * (z * _))
  apply Finset.prod_congr rfl
  intro g _
  unfold placedControlledAux
  apply congrArg₂ (controlledResourceCipher split tr π (aux.left g) (aux.right g) (aux.output g) (chosen g))
  · exact funext (hIn g)
  · exact funext (hOut g)

/-- The original addressed post-four-ary preparation factors make up
exactly the fresh node state. The remaining explicitly named kernels are
the prepared decorated member pair and its two lower zero inputs. -/
theorem honestPlacedNodeFresh_postFour (K : CCZNodeAuxPacket → Pad (Positions v))
    (h : PostFourBasicPads node member split tr π R K) (x : Qubits ambient) :
    P.honestPlacedNodeFresh node member split tr π R x =
      P.postFourOuter node π K x * P.postFourSyndrome node π K x *
      P.postFourHadamards node π K x *
      (∏ i : Fin 14, (∏ g : Fin 3, P.placedControlledAux node member split tr π R i g x) *
        R.inactive i (P.placedInactiveAux node member i x)) := by
  unfold honestPlacedNodeFresh nodeUnopenedResourceColumn
  dsimp only
  simp only [P.placedOuter_postFour node member split tr π R K h x,P.placedSyndromeFresh_postFour node member split tr π R K h x,
    P.invocationFresh_postFour node member split tr π R K h _ x,Finset.prod_mul_distrib,mul_one]
  have hDecoder : P.decoderFutureAmplitude node π R.decoderKeys 0 x =
      ∏ g : Fin 11, encryptedHadamardResource v π (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0)) (P.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1)) := by
    simp only [decoderFutureAmplitude,Fin.val_zero,Nat.zero_le,Finset.filter_true,decoderFreshAmplitude,h.decoderH,auxPacketBasis]
  have hH : P.postFourHadamards node π K x =
      (∏ i : Fin 14, ∏ g : Fin 4, encryptedHadamardResource v π (K (CCZNodeAuxPacket.useH i g 0))
        (K (CCZNodeAuxPacket.useH i g 1)) (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i g 0))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i g 1))) * P.decoderFutureAmplitude node π R.decoderKeys 0 x := by
    rw [hDecoder]
    unfold postFourHadamards
    let f (g : Fin 67) := encryptedHadamardResource v π (K (CCZNodeAuxPacket.hadamard g 0)) (K (CCZNodeAuxPacket.hadamard g 1))
      (P.auxPacketBasis node x (CCZNodeAuxPacket.hadamard g 0)) (P.auxPacketBasis node x (CCZNodeAuxPacket.hadamard g 1))
    change (∏ g, f g) = _
    rw [← Equiv.prod_comp CCZNodeAuxPacket.hadamardRoster f,Fintype.prod_sum_type,Fintype.prod_prod_type]
    rfl
  rw [hH]
  ac_rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
