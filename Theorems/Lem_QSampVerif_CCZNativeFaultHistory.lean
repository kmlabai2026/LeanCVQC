import Theorems.Lem_QSampVerif_CCZNativeGroupedVerifier

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation

private abbrev GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

private def onePacketPauli (v : ℕ) : Pad (Positions v) ≃ (Fin 1 → Pad (Positions v)) :=
  (Equiv.funUnique (Fin 1) (Pad (Positions v))).symm

/-- Decode a Fourier history into the original Pauli faults on packets at
their actual measurement cuts. The Bell fault slots are after their native
transversal CNOT. This is distinct from transporting original input pads. -/
def nativeUseGroupFaultEquiv (v : ℕ) (g : NativeUseGroup) :
    g.measuredPads v ≃ GroupWord v g × GroupWord v g :=
  match g with
  | .hadamard _ => ((onePacketPauli v).prodCongr (onePacketPauli v)).trans (bellFaultWordEquiv v 1)
  | .controlled _ => bellFaultWordEquiv v 8
  | .direct call => directWordPadEquiv v (if call = 0 then .x else .z)

abbrev NativeUseGroup.FaultPacket (g : NativeUseGroup) : Type :=
  match g with
  | .hadamard _ => Bool
  | .controlled _ => Fin 8 × Bool
  | .direct _ => Unit

private instance (g : NativeUseGroup) : Fintype g.FaultPacket := by
  cases g <;> dsimp [NativeUseGroup.FaultPacket] <;> infer_instance

/-- The actual measurement basis on each of the grouped physical packets. -/
def nativeUseFaultBasis (g : NativeUseGroup) : g.FaultPacket → MeasurementBasis :=
  match g with
  | .hadamard _ => fun b => if b then .z else .x
  | .controlled _ => fun j => if j.2 then .z else .x
  | .direct d => fun _ => if d = 0 then .x else .z

/-- Recover a measured packet's physical Pauli from the computational-word
Fourier label. The choice of packet uses only the public cut layout. -/
def nativeUseFaultPacket (v : ℕ) (g : NativeUseGroup)
    (q : GroupWord v g × GroupWord v g) : g.FaultPacket → Pad (Positions v) :=
  match g with
  | .hadamard call =>
    let a := (nativeUseGroupFaultEquiv v (.hadamard call)).symm q
    fun b => if b then a.2 else a.1
  | .controlled call =>
    let a := (nativeUseGroupFaultEquiv v (.controlled call)).symm q
    fun j => if j.2 then a.2 j.1 else a.1 j.1
  | .direct call => fun _ => (nativeUseGroupFaultEquiv v (.direct call)).symm q

/-- Recover the raw bit flip from the packed Fourier index at a Hadamard cut. -/
theorem nativeUseHadamardFault_flipMask (v : ℕ) (h : Fin 4)
    (q : GroupWord v (.hadamard h) × GroupWord v (.hadamard h)) (b : Bool) :
    (nativeUseFaultBasis (.hadamard h) b).flipMask (nativeUseFaultPacket v (.hadamard h) q b) =
      if b then ((packBellWords v 1).symm q.1 0).2 else ((packBellWords v 1).symm q.1 0).1 := by
  cases b <;> rfl

/-- The two layers of a controlled cut recover the physical flip on each
separate X/Z packet, with all original pair indices unchanged. -/
theorem nativeUseControlledFault_flipMask (v : ℕ) (c : Fin 3)
    (q : GroupWord v (.controlled c) × GroupWord v (.controlled c)) (i : Fin 8) (b : Bool) :
    (nativeUseFaultBasis (.controlled c) (i,b)).flipMask (nativeUseFaultPacket v (.controlled c) q (i,b)) =
      if b then ((packBellWords v 8).symm q.1 i).2 else ((packBellWords v 8).symm q.1 i).1 := by
  cases b <;> rfl

theorem nativeUseDirectFault_flipMask (v : ℕ) (d : Fin 3)
    (q : GroupWord v (.direct d) × GroupWord v (.direct d)) :
    (nativeUseFaultBasis (.direct d) ()).flipMask (nativeUseFaultPacket v (.direct d) q ()) =
      (useReportWord v).symm q.1 := by
  by_cases h : d = 0
  · simp only [nativeUseFaultBasis, nativeUseFaultPacket, nativeUseGroupFaultEquiv, h, if_true]
    rfl
  · simp only [nativeUseFaultBasis, nativeUseFaultPacket, nativeUseGroupFaultEquiv, h, if_false]
    rfl

def nativeUseGroupLowWeight (v : ℕ) (g : NativeUseGroup)
    (q : GroupWord v g × GroupWord v g) : Prop :=
  ∀ i : g.FaultPacket, ((nativeUseFaultBasis g i).flipSupport (nativeUseFaultPacket v g q i)).card < 3 ^ v

private theorem packBellWords_symm_zero (v n : ℕ) : (packBellWords v n).symm 0 = 0 := by
  apply (packBellWords v n).injective
  rw [Equiv.apply_symm_apply]
  funext i
  unfold packBellWords
  dsimp only [Equiv.coe_fn_mk]
  split <;> rfl

/-- A zero Fourier history is the genuinely clean measured history on every
actual packet. It satisfies the low-weight threshold for all code levels. -/
theorem nativeUseGroupLowWeight_zero (v : ℕ) (g : NativeUseGroup) :
    nativeUseGroupLowWeight v g (0,0) := by
  intro i
  have hz : (nativeUseFaultBasis g i).flipMask (nativeUseFaultPacket v g (0,0) i) = 0 := by
    cases g with
    | hadamard h =>
      rw [nativeUseHadamardFault_flipMask]
      change (if i then ((packBellWords v 1).symm 0 0).2 else ((packBellWords v 1).symm 0 0).1) = 0
      rw [packBellWords_symm_zero]
      cases i <;> rfl
    | controlled c =>
      rcases i with ⟨j,b⟩
      rw [nativeUseControlledFault_flipMask]
      change (if b then ((packBellWords v 8).symm 0 j).2 else ((packBellWords v 8).symm 0 j).1) = 0
      rw [packBellWords_symm_zero]
      cases b <;> rfl
    | direct d =>
      cases i
      rw [nativeUseDirectFault_flipMask]
      rfl
  simp only [MeasurementBasis.flipSupport, hz, Pi.zero_apply, ne_eq, not_true_eq_false,
    Finset.filter_false, Finset.card_empty]
  positivity


/-- The measured fault packets are the actual physical read slots of the
native schedule, including the two addressed members of each Bell pair. -/
def nativeUseFaultPacketSlotEquiv : (Σ g : NativeUseGroup, g.FaultPacket) ≃ UseReadSlot where
  toFun a := match a with
    | ⟨.hadamard h,b⟩ => .hadamard h b
    | ⟨.controlled c,(j,b)⟩ => .controlled c j b
    | ⟨.direct d,_⟩ => .direct d
  invFun a := match a with
    | .hadamard h b => ⟨.hadamard h,b⟩
    | .controlled c j b => ⟨.controlled c,(j,b)⟩
    | .direct d => ⟨.direct d,()⟩
  left_inv a := by rcases a with ⟨g,j⟩; cases g <;> rfl
  right_inv a := by cases a <;> rfl


theorem nativeUseFaultBasis_eq_slotBasis (g : NativeUseGroup) (j : g.FaultPacket) :
    nativeUseFaultBasis g j = (nativeUseFaultPacketSlotEquiv ⟨g,j⟩).basis := by
  cases g <;> rfl

private abbrev GroupFault (v : ℕ) (g : NativeUseGroup) := GroupWord v g × GroupWord v g

private noncomputable def layerGroupIndex : Fin (14*10) ≃ Fin 14 × NativeUseGroup :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin 14)).prodCongr nativeUseGroupEquiv)

private theorem layerGroupIndex_group (k : Fin (14*10)) :
    (layerGroupIndex k).2 = nativeUseLayerGroup k := rfl

private noncomputable def layerGroupFault (v : ℕ)
    (q : ∀ k : Fin (14*10), GroupFault v (nativeUseLayerGroup k))
    (i : Fin 14) (g : NativeUseGroup) : GroupFault v g :=
  let e := layerGroupIndex
  let k := e.symm (i,g)
  let h₁ := (layerGroupIndex_group k).symm
  let h₂ := congrArg Prod.snd (e.apply_symm_apply (i,g))
  cast (congrArg (GroupFault v) (h₁.trans h₂)) (q k)

/-- The Pauli fault on one original physical read slot in one of the fourteen
injections, recovered from the actual grouped ciphertext Fourier index. -/
noncomputable def nativeUseLayerFaultAt (v : ℕ)
    (q : ∀ k : Fin (14*10), GroupFault v (nativeUseLayerGroup k))
    (i : Fin 14) (s : UseReadSlot) : Pad (Positions v) :=
  let site := nativeUseFaultPacketSlotEquiv.symm s
  nativeUseFaultPacket v site.1 (layerGroupFault v q i site.1) site.2

/-- At the original slot of a grouped cut, the recovered physical fault
is exactly the selected packet of that cut's Fourier coordinates. -/
theorem nativeUseLayerFaultAt_groupPacket (v : ℕ)
    (q : ∀ k : Fin (14*10), GroupFault v (nativeUseLayerGroup k))
    (k : Fin (14*10)) (j : (nativeUseLayerGroup k).FaultPacket) :
    nativeUseLayerFaultAt v q (finProdFinEquiv.symm k).1
        (nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,j⟩) =
      nativeUseFaultPacket v (nativeUseLayerGroup k) (q k) j := by
  let e := layerGroupIndex
  have hEval : layerGroupFault v q (e k).1 (e k).2 = q k := by
    let K (t : Fin (14*10)) := GroupFault v (nativeUseLayerGroup t)
    have hCast {i j : Fin (14*10)} (h : i = j) : cast (congrArg K h) (q i) = q j := by cases h; rfl
    exact hCast (e.symm_apply_apply k)
  unfold nativeUseLayerFaultAt
  rw [nativeUseFaultPacketSlotEquiv.symm_apply_apply]
  exact congrArg (fun a => nativeUseFaultPacket v (nativeUseLayerGroup k) a j) hEval

/-- The low-weight condition on the grouped Fourier expansion is exactly the
packet-by-packet condition on all original 826 physical read slots. -/
theorem nativeUseLayerLowWeight_iff_original (v : ℕ)
    (q : ∀ k : Fin (14*10), GroupFault v (nativeUseLayerGroup k)) :
    (∀ k : Fin (14*10), nativeUseGroupLowWeight v (nativeUseLayerGroup k) (q k)) ↔
      ∀ (i : Fin 14) (s : UseReadSlot),
        (s.basis.flipSupport (nativeUseLayerFaultAt v q i s)).card < 3 ^ v := by
  have lift (g h : NativeUseGroup) (e : g = h) (x : GroupFault v g) :
      nativeUseGroupLowWeight v h (cast (congrArg (GroupFault v) e) x) ↔
        nativeUseGroupLowWeight v g x := by cases e; rfl
  have hGroups (i : Fin 14) (g : NativeUseGroup) :
      nativeUseGroupLowWeight v g (layerGroupFault v q i g) ↔
        nativeUseGroupLowWeight v (nativeUseLayerGroup (layerGroupIndex.symm (i,g)))
          (q (layerGroupIndex.symm (i,g))) := by
    let k := layerGroupIndex.symm (i,g)
    let hg := (layerGroupIndex_group k).symm.trans
      (congrArg Prod.snd (layerGroupIndex.apply_symm_apply (i,g)))
    exact lift _ _ hg (q k)
  have packet (i : Fin 14) (g : NativeUseGroup) (j : g.FaultPacket) :
      (((nativeUseFaultPacketSlotEquiv ⟨g,j⟩).basis).flipSupport
        (nativeUseLayerFaultAt v q i (nativeUseFaultPacketSlotEquiv ⟨g,j⟩))).card =
      ((nativeUseFaultBasis g j).flipSupport (nativeUseFaultPacket v g (layerGroupFault v q i g) j)).card := by
    rw [← nativeUseFaultBasis_eq_slotBasis]
    let F (site : Σ h : NativeUseGroup, h.FaultPacket) :=
      nativeUseFaultPacket v site.1 (layerGroupFault v q i site.1) site.2
    exact congrArg (fun f => ((nativeUseFaultBasis g j).flipSupport f).card)
      (congrArg F (nativeUseFaultPacketSlotEquiv.symm_apply_apply ⟨g,j⟩))
  constructor
  · intro low i s
    obtain ⟨⟨g,j⟩,rfl⟩ := nativeUseFaultPacketSlotEquiv.surjective s
    rw [packet]
    exact ((hGroups i g).2 (low _)) j
  · intro low k
    obtain ⟨⟨i,g⟩,rfl⟩ := layerGroupIndex.symm.surjective k
    apply (hGroups i g).1
    intro j
    rw [← packet]
    exact low _ _

/-- Every high-weight grouped label has a high-weight physical packet among
the original reads. This witness uses the Fourier history and no secret key. -/
theorem nativeUseLayer_existsHighPacket (v : ℕ)
    (q : ∀ k : Fin (14*10), GroupFault v (nativeUseLayerGroup k))
    (hHigh : ¬ ∀ k : Fin (14*10), nativeUseGroupLowWeight v (nativeUseLayerGroup k) (q k)) :
    ∃ (i : Fin 14) (s : UseReadSlot),
      3 ^ v ≤ (s.basis.flipSupport (nativeUseLayerFaultAt v q i s)).card := by
  have h := mt (nativeUseLayerLowWeight_iff_original v q).2 hHigh
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨s,hs⟩ := not_forall.mp hi
  exact ⟨i,s,Nat.le_of_not_lt hs⟩

end QSampVerif.CCZInjection
