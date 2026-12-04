import Theorems.Lem_QSampVerif_CCZNativeHonestSyndrome

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

private def syndromeCheckPacket : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9) → CCZNodeAuxPacket
  | .inl (i,j) => CCZNodeAuxPacket.checkX i j
  | .inr (i,j) => CCZNodeAuxPacket.checkZ i j

private theorem syndromeCheck_ne_useOutput (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9))
    (m : Fin 3 → Bool) (i : Fin 14) (j : Fin 3) : syndromeCheckPacket a ≠ CCZNodeAuxPacket.useOutput m i j := by
  rcases a with ⟨r,c⟩ | ⟨r,c⟩ <;> fin_cases j <;> (intro h; cases h)

private theorem syndromeCheck_ne_decoderH (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9))
    (g : Fin 11) (s : Fin 2) : syndromeCheckPacket a ≠ CCZNodeAuxPacket.decoderH g s := by
  rcases a with ⟨r,c⟩ | ⟨r,c⟩ <;> (intro h; cases h)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem syndromeCheck_outsideOuter (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) (p : Positions v) :
    P.place (.inr (node,syndromeCheckPacket a),finProdFinEquiv p) ∉ Set.range (P.outerDecoderPlace node member) := by
  rintro ⟨⟨r,j⟩,h⟩
  let k : Fin 3 × Fin 14 := finProdFinEquiv.symm r
  have he := congrArg Prod.fst (P.place.injective h)
  change node.decoderInputPacket member r = .inr (node,syndromeCheckPacket a) at he
  rw [← node.decoderWorkingPackets_zero member] at he
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 0 k) = _ at he
  rw [CCZNodeAuxPacket.decoderPacketAfter_zero] at he
  exact syndromeCheck_ne_useOutput a (member node k.2) k.2 k.1 (congrArg Prod.snd (Sum.inr.inj he.symm))

private theorem syndromeCheck_outsideBell (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) (g : Fin 11) (p : Positions v) :
    P.place (.inr (node,syndromeCheckPacket a),finProdFinEquiv p) ∉ Set.range (P.decoderBellPlace node member g) := by
  rintro ⟨⟨r,j⟩,h⟩
  have he := congrArg Prod.fst (P.place.injective h)
  change cczDecoderBellPacket node member g r = .inr (node,syndromeCheckPacket a) at he
  fin_cases r
  · change Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node)) = _ at he
    rw [cczDecoderBellPacketChoice_data] at he
    exact syndromeCheck_ne_useOutput a _ _ _ (congrArg Prod.snd (Sum.inr.inj he.symm))
  · change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _ at he
    rw [cczDecoderBellPacketChoice_first] at he
    exact syndromeCheck_ne_decoderH a g 0 (congrArg Prod.snd (Sum.inr.inj he.symm))

private theorem syndromeBasisReport_congr (x z : Qubits ambient)
    (h : ∀ (a : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 9)) (p : Positions v),
      z (P.place (.inr (node,syndromeCheckPacket a),finProdFinEquiv p)) =
        x (P.place (.inr (node,syndromeCheckPacket a),finProdFinEquiv p))) :
    P.syndromeBasisReport node member z = P.syndromeBasisReport node member x := by
  rw [P.syndromeBasisReport_eq node member z,P.syndromeBasisReport_eq node member x]
  let q := P.syndromePlace node member
  apply Prod.ext <;> funext i j p
  · change (ambientPacketBasis q z).1 (syndromeZSite i j) p = (ambientPacketBasis q x).1 (syndromeZSite i j) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hr : (node.syndromePacket member) (syndromeZSite i j) = .inr (node,CCZNodeAuxPacket.checkZ i j) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inr (i,j)))) with
        | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (z (P.place (node.syndromePacket member (syndromeZSite i j),finProdFinEquiv p))) =
      packetBit (x (P.place (node.syndromePacket member (syndromeZSite i j),finProdFinEquiv p)))
    rw [hr]
    exact congrArg packetBit (h (.inr (i,j)) p)
  · change (ambientPacketBasis q z).1 (syndromeXSite i j) p = (ambientPacketBasis q x).1 (syndromeXSite i j) p
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    have hr : (node.syndromePacket member) (syndromeXSite i j) = .inr (node,CCZNodeAuxPacket.checkX i j) := by
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inr (.inl (i,j)))) with
        | .inl (r,k) => CCZNodeAuxPacket.useOutput (member node k) k r
        | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkX r c
        | .inr (.inr (r,c)) => CCZNodeAuxPacket.checkZ r c) = _
      rw [Equiv.symm_apply_apply]
    change packetBit (z (P.place (node.syndromePacket member (syndromeXSite i j),finProdFinEquiv p))) =
      packetBit (x (P.place (node.syndromePacket member (syndromeXSite i j),finProdFinEquiv p)))
    rw [hr]
    exact congrArg packetBit (h (.inl (i,j)) p)

/-- An original syndrome report stays in untouched coordinates throughout
the inverse and the following eleven Bell commands. -/
theorem syndromeBasisReport_outerFiber (x : Qubits ambient) :
    P.syndromeBasisReport node member (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = P.syndromeBasisReport node member x := by
  apply P.syndromeBasisReport_congr node member x
  intro a p
  let q := P.outerDecoderPlace node member
  let z := P.outerDecoderFiberBase node member (ambientPacketBasis q x).2
  let j := P.place (.inr (node,syndromeCheckPacket a),finProdFinEquiv p)
  have hj := P.syndromeCheck_outsideOuter node member a p
  have h := ambientPacketBasis_unused q z ⟨j,hj⟩
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  rw [hz] at h
  exact h.symm

theorem syndromeBasisReport_bellFiber (g : Fin 11) (x : Qubits ambient) :
    P.syndromeBasisReport node member (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) x).2) = P.syndromeBasisReport node member x := by
  apply P.syndromeBasisReport_congr node member x
  intro a p
  exact P.decoderFiberBase_agrees node member g x _ (P.syndromeCheck_outsideBell node member a g p)

/-- The original fresh decoder resources survive the earlier syndrome measurement. -/
theorem decoderResource_outsideSyndrome (g : Fin 11) (s : Fin 2) (p : Positions v) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),finProdFinEquiv p) ∉ Set.range (P.syndromePlace node member) := by
  rintro ⟨⟨r,j⟩,h⟩
  have he := congrArg Prod.fst (P.place.injective h)
  change Sum.inr (node,match syndromeSites.symm r with
    | .inl (i,k) => CCZNodeAuxPacket.useOutput (member node k) k i
    | .inr (.inl (i,c)) => CCZNodeAuxPacket.checkX i c
    | .inr (.inr (i,c)) => CCZNodeAuxPacket.checkZ i c) = .inr (node,CCZNodeAuxPacket.decoderH g s) at he
  rcases hSite : syndromeSites.symm r with ⟨i,k⟩ | (⟨i,c⟩ | ⟨i,c⟩) <;> simp only [hSite] at he
  · have hh := congrArg Prod.snd (Sum.inr.inj he)
    fin_cases i
    · cases hh
    · cases hh
    · exact CCZNodeAuxPacket.useH_ne_decoderH k 3 g 1 s hh
  · exact syndromeCheck_ne_decoderH (.inl (i,c)) g s (congrArg Prod.snd (Sum.inr.inj he))
  · exact syndromeCheck_ne_decoderH (.inr (i,c)) g s (congrArg Prod.snd (Sum.inr.inj he))

/-- A canonical representative of the syndrome command's unmeasured fiber. -/
noncomputable def syndromeFiberBase (r : AmbientPacketReference (P.syndromePlace node member)) : Qubits ambient :=
  (ambientPacketBasis (P.syndromePlace node member)).symm (0,r)

theorem decoderFutureAmplitude_syndromeFiber (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (x : Qubits ambient) :
    P.decoderFutureAmplitude node π keys 0 (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = P.decoderFutureAmplitude node π keys 0 x := by
  unfold decoderFutureAmplitude
  apply Finset.prod_congr rfl
  intro g _
  let q := P.syndromePlace node member
  let z := P.syndromeFiberBase node member (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have h (s : Fin 2) : P.decoderPacketReport z (.inr (node,CCZNodeAuxPacket.decoderH g s)) =
      P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH g s)) := by
    funext p
    let j := P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),finProdFinEquiv p)
    have ho := ambientPacketBasis_unused q z ⟨j,P.decoderResource_outsideSyndrome node member g s p⟩
    rw [hz] at ho
    exact congrArg packetBit ho.symm
  unfold decoderFreshAmplitude
  exact congrArg₂ (encryptedHadamardResource v π (keys g).1 (keys g).2) (h 0) (h 1)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
