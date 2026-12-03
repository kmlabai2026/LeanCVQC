import Theorems.Lem_QSampVerif_CCZNativeLayerTrapRejection
import Theorems.Lem_QSampVerif_CCZNativeLayerHistoryMass
import Theorems.Lem_QSampVerif_CCZUseChronologicalPads

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) × (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)
private abbrev Physical := Fin (14*59)
private abbrev Group := Fin (14*10)

/-- A physical read address selects one original invocation and its
grouped cut, forgetting only the within-group physical packet address. -/
noncomputable def nativeUseLayerPacketGroup (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : Physical) : Group :=
  let p := nativeUsePacketOrder split j
  finProdFinEquiv (p.1,p.2.groupRank)

private theorem groupEquiv_at (a : Fin 10) : nativeUseLayerGroup a = nativeUseGroupEquiv a := by
  unfold nativeUseLayerGroup
  exact congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt a.isLt))

private theorem slotGroup_rank (g : NativeUseGroup) (j : g.FaultPacket) :
    nativeUseGroupEquiv (nativeUseFaultPacketSlotEquiv ⟨g,j⟩).groupRank = g := by
  cases g with
  | hadamard h => fin_cases h <;> rfl
  | controlled c =>
    obtain ⟨i,b⟩ := j
    fin_cases c <;> rfl
  | direct d => fin_cases d <;> rfl

private theorem layerAddress_packetGroup (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : Physical) :
    nativeUseLayerAddress (nativeUseLayerPacketGroup split j) =
      ((nativeUsePacketOrder split j).1,(nativeUsePacketOrder split j).2.groupRank) :=
  finProdFinEquiv.symm_apply_apply _

/-- All earlier groups' packets precede every packet of the selected group. -/
theorem nativeUseLayerPacketGroup_mono (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    Monotone (nativeUseLayerPacketGroup split) := by
  intro j j' h
  let P : Physical ≃ Fin 14 × Fin 59 := finProdFinEquiv.symm
  let p := P j
  let p' := P j'
  have e₀ : j.val = p.2.val + 59*p.1.val := by
    exact (congrArg Fin.val (P.symm_apply_apply j)).symm
  have e₁ : j'.val = p'.2.val + 59*p'.1.val := by
    exact (congrArg Fin.val (P.symm_apply_apply j')).symm
  let a := (cczUseReadEquiv split p.2).groupRank
  let a' := (cczUseReadEquiv split p'.2).groupRank
  change a.val + 10*p.1.val ≤ a'.val + 10*p'.1.val
  change j.val ≤ j'.val at h
  have hp := p.2.isLt
  have hp' := p'.2.isLt
  have ha := a.isLt
  have ha' := a'.isLt
  by_cases same : p.1.val = p'.1.val
  · have hab : p.2 ≤ p'.2 := by
      change p.2.val ≤ p'.2.val
      omega
    have hRank : a.val ≤ a'.val := cczUseReadEquiv_groupRank_mono split hab
    omega
  · omega

private theorem packetGroup_of_slot (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (k : Group)
    (p : (nativeUseLayerGroup k).FaultPacket) :
    nativeUseLayerPacketGroup split ((nativeUsePacketOrder split).symm
      ((nativeUseLayerAddress k).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩)) = k := by
  let s := nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩
  have hRank : s.groupRank = (nativeUseLayerAddress k).2 := by
    apply nativeUseGroupEquiv.injective
    exact (slotGroup_rank (nativeUseLayerGroup k) p).trans ((nativeUseLayerGroup_eq_local k).trans (groupEquiv_at _))
  unfold nativeUseLayerPacketGroup
  rw [Equiv.apply_symm_apply]
  change finProdFinEquiv ((nativeUseLayerAddress k).1,s.groupRank) = k
  rw [hRank]
  exact finProdFinEquiv.apply_symm_apply k

private theorem packetSupport_of_group (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : Group, Q v k) (k : Group) (p : (nativeUseLayerGroup k).FaultPacket) :
    nativeUsePacketSupport v split q ((nativeUsePacketOrder split).symm
        ((nativeUseLayerAddress k).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩)) =
      (nativeUseFaultBasis (nativeUseLayerGroup k) p).flipSupport (nativeUseFaultPacket v (nativeUseLayerGroup k) (q k) p) := by
  unfold nativeUsePacketSupport
  rw [Equiv.apply_symm_apply]
  have hF := nativeUseLayerFaultAt_groupPacket v q k p
  have hB := nativeUseFaultBasis_eq_slotBasis (nativeUseLayerGroup k) p
  change (nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩).basis.flipSupport
    (nativeUseLayerFaultAt v q (nativeUseLayerAddress k).1
      (nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩)) = _
  rw [← hB]
  exact congrArg ((nativeUseFaultBasis (nativeUseLayerGroup k) p).flipSupport) hF

private theorem slot_cast {g h : NativeUseGroup} (e : g = h) (p : g.FaultPacket) :
    nativeUseFaultPacketSlotEquiv ⟨h,cast (congrArg NativeUseGroup.FaultPacket e) p⟩ =
      nativeUseFaultPacketSlotEquiv ⟨g,p⟩ := by
  cases e
  rfl

private theorem packet_of_group (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : Physical) :
    let k := nativeUseLayerPacketGroup split j
    ∃ p : (nativeUseLayerGroup k).FaultPacket,
      (nativeUsePacketOrder split).symm
        ((nativeUseLayerAddress k).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩) = j := by
  let k := nativeUseLayerPacketGroup split j
  let x := nativeUsePacketOrder split j
  let m := nativeUseFaultPacketSlotEquiv.symm x.2
  have hx : nativeUseFaultPacketSlotEquiv ⟨m.1,m.2⟩ = x.2 := nativeUseFaultPacketSlotEquiv.apply_symm_apply x.2
  have he := layerAddress_packetGroup split j
  have hg := slotGroup_rank m.1 m.2
  rw [hx] at hg
  have hGroup : m.1 = nativeUseLayerGroup k := by
    rw [nativeUseLayerGroup_eq_local k, groupEquiv_at, congrArg Prod.snd he]
    exact hg.symm
  refine ⟨cast (congrArg NativeUseGroup.FaultPacket hGroup) m.2, ?_⟩
  rw [slot_cast hGroup m.2, hx, congrArg Prod.fst he]
  exact (nativeUsePacketOrder split).symm_apply_apply j

/-- If the earliest high-weight actual slot is in a grouped cut, every
strictly earlier group is packetwise low-weight. A hit on that slot's
checked trap makes the entire current grouped row fail the trap condition. -/
theorem nativeUseLayer_firstHigh_groups (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : Group, Q v k) (j : Physical) (hFirst : nativeUseFirstHighPacket v split q = some j) :
    let k := nativeUseLayerPacketGroup split j
    (∀ t : Group, t < k → nativeUseGroupLowWeight v (nativeUseLayerGroup t) (q t)) ∧
    ∀ π : Equiv.Perm (Positions v),
      ¬ (nativeUsePacketSupport v split q j).map π.symm.toEmbedding ⊆ nativeUsePacketUnchecked v split j →
        ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) (q k) := by
  let k := nativeUseLayerPacketGroup split j
  have hEarly := (nativeUseFirstHighPacket_some v split q j hFirst).2
  constructor
  · intro t ht p
    let j' := (nativeUsePacketOrder split).symm
      ((nativeUseLayerAddress t).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup t,p⟩)
    have hAt : nativeUseLayerPacketGroup split j' = t := packetGroup_of_slot split t p
    have hLt : j' < j := by
      by_contra! hLe
      have hMono := nativeUseLayerPacketGroup_mono split hLe
      rw [hAt] at hMono
      exact (not_le_of_gt ht) hMono
    rw [← packetSupport_of_group v split q t p]
    exact hEarly j' hLt
  · intro π hTrap hGood
    obtain ⟨p,hp⟩ := packet_of_group split j
    have he := packetSupport_of_group v split q k p
    rw [hp] at he
    have hUnchecked : nativeUsePacketUnchecked v split j =
        (nativeUseFaultBasis (nativeUseLayerGroup k) p).unchecked := by
      unfold nativeUsePacketUnchecked
      rw [← hp, Equiv.apply_symm_apply, ← nativeUseFaultBasis_eq_slotBasis]
    rw [he,hUnchecked] at hTrap
    exact hTrap (hGood p)

end QSampVerif.CCZInjection
