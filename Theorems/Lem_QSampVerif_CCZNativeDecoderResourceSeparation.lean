import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderStep

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection

namespace CCZNodeAuxPacket

private theorem decoderH_both_inj {g h : Fin 11} {s t : Fin 2} (e : decoderH g s = decoderH h t) : g = h ∧ s = t := by
  change hadamard (hadamardRoster (.inr g)) s = hadamard (hadamardRoster (.inr h)) t at e
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj e)))
  exact ⟨Sum.inr.inj (hadamardRoster.injective (congrArg Prod.fst he)),congrArg Prod.snd he⟩

private theorem originalPacket_ne_decoderH (member : Fin 3 → Bool) (i : Fin 14) (r : Fin 3) (g : Fin 11) (s : Fin 2) :
    useOutput member i r ≠ decoderH g s := by
  fin_cases r
  · intro h; cases h
  · intro h; cases h
  · exact useH_ne_decoderH i 3 g 1 s

end CCZNodeAuxPacket

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem bellPacket_role₀ (g : Fin 11) :
    let a := decoderHadamardWire g
    cczDecoderBellPacket node member g 0 = .inr (node,CCZNodeAuxPacket.useOutput (member node a.2) a.2 a.1) := by
  intro a
  change Sum.inr (node,(cczDecoderBellPacketChoice g 0).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_data]

private theorem bellPacket_role₁ (g : Fin 11) :
    cczDecoderBellPacket node member g 1 = .inr (node,CCZNodeAuxPacket.decoderH g 0) := by
  change Sum.inr (node,(cczDecoderBellPacketChoice g 1).selected (member node)) = _
  rw [cczDecoderBellPacketChoice_first]

/-- The decoder's eleven measurements use disjoint original data packets
and their own resources. They never read another report's physical wires. -/
theorem decoderBellPlace_disjoint {g h : Fin 11} (ne : g ≠ h) :
    Disjoint (Set.range (P.decoderBellPlace node member g)) (Set.range (P.decoderBellPlace node member h)) := by
  rw [Set.disjoint_left]
  rintro w ⟨⟨r,i⟩,hr⟩ ⟨⟨s,j⟩,hs⟩
  have e := congrArg Prod.fst (P.place.injective (hr.trans hs.symm))
  change cczDecoderBellPacket node member g r = cczDecoderBellPacket node member h s at e
  fin_cases r <;> fin_cases s
  · change cczDecoderBellPacket node member g 0 = cczDecoderBellPacket node member h 0 at e
    rw [bellPacket_role₀,bellPacket_role₀] at e
    exact ne (decoderHadamardWire.injective (CCZNodeAuxPacket.useOutput_injective (member node) (congrArg Prod.snd (Sum.inr.inj e))))
  · change cczDecoderBellPacket node member g 0 = cczDecoderBellPacket node member h 1 at e
    rw [bellPacket_role₀,bellPacket_role₁] at e
    exact CCZNodeAuxPacket.originalPacket_ne_decoderH _ _ _ _ _ (congrArg Prod.snd (Sum.inr.inj e))
  · change cczDecoderBellPacket node member g 1 = cczDecoderBellPacket node member h 0 at e
    rw [bellPacket_role₁,bellPacket_role₀] at e
    exact CCZNodeAuxPacket.originalPacket_ne_decoderH _ _ _ _ _ (congrArg Prod.snd (Sum.inr.inj e.symm))
  · change cczDecoderBellPacket node member g 1 = cczDecoderBellPacket node member h 1 at e
    rw [bellPacket_role₁,bellPacket_role₁] at e
    exact ne (CCZNodeAuxPacket.decoderH_both_inj (congrArg Prod.snd (Sum.inr.inj e))).1

/-- A fresh pair for a later decoder command is entirely outside the wires
of the current Bell read. -/
theorem decoderResource_outsideBell {g h : Fin 11} (ne : g ≠ h) (s : Fin 2) (j : Fin (3*7^v)) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH h s),j) ∉ Set.range (P.decoderBellPlace node member g) := by
  rintro ⟨⟨r,i⟩,hr⟩
  have e := congrArg Prod.fst (P.place.injective hr)
  change cczDecoderBellPacket node member g r = Sum.inr (node,CCZNodeAuxPacket.decoderH h s) at e
  fin_cases r
  · change cczDecoderBellPacket node member g 0 = _ at e
    rw [bellPacket_role₀] at e
    exact CCZNodeAuxPacket.originalPacket_ne_decoderH _ _ _ _ _ (congrArg Prod.snd (Sum.inr.inj e))
  · change cczDecoderBellPacket node member g 1 = _ at e
    rw [bellPacket_role₁] at e
    exact ne (CCZNodeAuxPacket.decoderH_both_inj (congrArg Prod.snd (Sum.inr.inj e))).1

/-- The representative of the same unmeasured basis fiber obtained by
setting the two currently measured packets to zero. -/
noncomputable def decoderFiberBase (g : Fin 11) (r : AmbientPacketReference (P.decoderBellPlace node member g)) : Qubits ambient :=
  (ambientPacketBasis (P.decoderBellPlace node member g)).symm (0,r)

theorem decoderFiberBase_agrees (g : Fin 11) (x : Qubits ambient)
    (j : Fin ambient) (hj : j ∉ Set.range (P.decoderBellPlace node member g)) :
    P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2 j = x j := by
  let q := P.decoderBellPlace node member g
  let z := P.decoderFiberBase node member g (ambientPacketBasis q x).2
  have hz : ambientPacketBasis q z = (0,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have h := ambientPacketBasis_unused q z ⟨j,hj⟩
  rw [hz] at h
  exact h.symm

noncomputable def decoderBasisBellReport (g : Fin 11) (x : Qubits ambient) : BellRecord v :=
  let a := ambientPacketBasis (P.decoderBellPlace node member g) x
  (a.1 0,a.1 1)

theorem decoderFiberBase_otherRaw {g h : Fin 11} (ne : g ≠ h) (x : Qubits ambient) :
    P.decoderBasisBellReport node member h
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2) =
      P.decoderBasisBellReport node member h x := by
  have hh (r : Fin 2) (p : Positions v) :
      (P.decoderBellPlace node member h) (r,finProdFinEquiv p) ∉ Set.range (P.decoderBellPlace node member g) :=
    fun hg => (Set.disjoint_left.mp (P.decoderBellPlace_disjoint node member ne)) hg ⟨_,rfl⟩
  let p := P.decoderBellPlace node member h
  let z := P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2
  have hAt (r : Fin 2) (j : Positions v) : (ambientPacketBasis p z).1 r j = (ambientPacketBasis p x).1 r j := by
    rw [ambientPacketBasis_used,ambientPacketBasis_used]
    exact congrArg packetBit (P.decoderFiberBase_agrees node member g x _ (hh r j))
  exact Prod.ext (funext (hAt 0)) (funext (hAt 1))

theorem decoderFiberBase_otherResource {g h : Fin 11} (ne : g ≠ h) (s : Fin 2) (x : Qubits ambient) :
    P.decoderPacketReport
      (P.decoderFiberBase node member g (ambientPacketBasis (P.decoderBellPlace node member g) x).2)
      (.inr (node,CCZNodeAuxPacket.decoderH h s)) = P.decoderPacketReport x (.inr (node,CCZNodeAuxPacket.decoderH h s)) := by
  funext p
  unfold decoderPacketReport
  rw [P.decoderFiberBase_agrees node member g x _ (P.decoderResource_outsideBell node member ne s (finProdFinEquiv p))]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
