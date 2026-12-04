import Theorems.Lem_QSampVerif_ProtocolTargetCompleteCCZPads
import Theorems.Lem_QSampVerif_CCZNativeFreshResourceMass

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical

private abbrev InactiveBasis (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v

private abbrev ControlledBasis (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  (BellResourceSite (controlledInputSites split tracks) → Report v) × (Fin 4 → Report v)

private def targetCCZBoolBranchEquiv (K : Type*) (selected : Bool) : (Bool → K) ≃ K × K where
  toFun f := (f selected,f (!selected))
  invFun p b := if b = selected then p.1 else p.2
  left_inv f := by funext b; cases selected <;> cases b <;> rfl
  right_inv p := by cases selected <;> rfl

private def targetCCZHadamardAuxEquiv (v : ℕ) : (Fin 4 × Fin 2 → Report v) ≃ (Fin 4 → BellRecord v) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ : Fin 4 =>
    {
      toFun := fun f => (f 0,f 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl })

private def targetCCZSelectedAuxEquiv (v : ℕ) (selected : Fin 3 → Bool) :
    (Fin 3 × GadgetEndpoint 2 → Report v) ≃
      (Fin 3 → GadgetMemberEndpoint 2 → Report v) × InactiveBasis v :=
  let members := Equiv.piCongrRight (fun g : Fin 3 =>
    (Equiv.arrowCongr (Equiv.prodAssoc Bool _ _) (Equiv.refl (Report v))).trans
      ((Equiv.curry _ _ _).trans (targetCCZBoolBranchEquiv _ (selected g))))
  (Equiv.curry _ _ _).trans (members.trans (Equiv.arrowProdEquivProdArrow _ _ _))

private noncomputable def targetCCZControlledAuxEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) :
    ((GadgetMemberEndpoint 2 → Report v) × (Fin 2 → Report v)) ≃ ControlledBasis v split tracks :=
  (Equiv.sumArrowEquivProdArrow (GadgetMemberEndpoint 2) (Fin 2) (Report v)).symm.trans
    ((Equiv.arrowCongr (controlledResourceEndpointEquiv split tracks).symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))

private noncomputable def targetCCZActiveAuxOrder (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) :
    ((Fin 4 → BellRecord v) × (Fin 3 → ControlledBasis v split tracks)) ≃
      NativeUseResourceTail v split tracks 0 10 where
  toFun p := (p.1 0,(),p.1 1,p.2 0,p.1 2,(),p.2 1,(),p.2 2,p.1 3,())
  invFun
    | (h₀,(),h₁,c₀,h₂,(),c₁,(),c₂,h₃,()) => (![h₀,h₁,h₂,h₃],![c₀,c₁,c₂])
  left_inv p := by
    apply Prod.ext <;> funext j <;> fin_cases j <;> rfl
  right_inv p := by
    obtain ⟨h₀,j₀,h₁,c₀,h₂,j₁,c₁,j₂,c₂,h₃,j₃⟩ := p
    cases j₀; cases j₁; cases j₂; cases j₃
    rfl

/-- Place the entire original auxiliary roster into the ten-read CCZ
layout, with selected resource members in the active bank and unopened
packets in a separate reference factor. -/
noncomputable def targetCCZLoadedAuxEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) :
    (TargetCCZAuxPacket → Report v) ≃ NativeUseResourceTail v split tracks 0 10 × InactiveBasis v := by
  let E := ((Equiv.arrowCongr targetCCZAuxPacketEquiv (Equiv.refl (Report v))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans ((targetCCZHadamardAuxEquiv v).prodCongr
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((targetCCZSelectedAuxEquiv v selected).prodCongr (Equiv.curry _ _ _))))
  let control := (Equiv.arrowProdEquivProdArrow (Fin 3) _ _).symm.trans
    (Equiv.piCongrRight (fun _ : Fin 3 => targetCCZControlledAuxEquiv v split tracks))
  let move : ((Fin 4 → BellRecord v) ×
      ((Fin 3 → GadgetMemberEndpoint 2 → Report v) × InactiveBasis v) × (Fin 3 → Fin 2 → Report v)) ≃
      ((Fin 4 → BellRecord v) × ((Fin 3 → GadgetMemberEndpoint 2 → Report v) × (Fin 3 → Fin 2 → Report v))) ×
        InactiveBasis v := {
    toFun := fun p => ((p.1,p.2.1.1,p.2.2),p.2.1.2)
    invFun := fun p => (p.1.1,(p.1.2.1,p.2),p.1.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let active := ((Equiv.refl (Fin 4 → BellRecord v)).prodCongr control).trans
    (targetCCZActiveAuxOrder v split tracks)
  exact E.trans (move.trans (active.prodCongr (Equiv.refl (InactiveBasis v))))

/-- The original incoming CCZ working packets, every prepared auxiliary
and arbitrary outside reference form the exact loaded input chart. -/
noncomputable def targetCCZLoadedInputEquiv (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (R : Type*) :
    ((Fin 6 ⊕ TargetCCZAuxPacket → Report v) × R) ≃
      NativeUseRegister v split tracks 0 (InactiveBasis v × R) := by
  let E := ((Equiv.sumArrowEquivProdArrow (Fin 6) TargetCCZAuxPacket (Report v)).trans
    ((Equiv.refl (Fin 6 → Report v)).prodCongr (targetCCZLoadedAuxEquiv v split tracks selected))).prodCongr (Equiv.refl R)
  refine E.trans ?_
  exact {
    toFun := fun p => (p.1.1,p.1.2.1,(fun j => j.elim0),p.1.2.2,p.2)
    invFun := fun p => ((p.1,p.2.1,p.2.2.2.1),p.2.2.2.2)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨u,t,l,r⟩
      have h : (fun j : Fin 0 => j.elim0) = l := funext fun j => j.elim0
      rw [← h]
      rfl }

/-- Express the actual ambient prepared input in the local loaded
reference used by the original native CCZ pad transports. -/
noncomputable def targetCCZLoadedPlacedInputEquiv {v ambient : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient) :
    Qubits ambient ≃ NativeUseRegister v split tracks 0
      (InactiveBasis v × AmbientPacketReference (targetCCZLocalBankPlace place)) :=
  let whole := ambientPacketBasis (targetCCZLocalBankPlace place)
  let bank := Equiv.arrowCongr (useBankPacketIndex.symm.trans targetCCZLocalBank) (Equiv.refl (Report v))
  (whole.trans (bank.prodCongr (Equiv.refl _))).trans (targetCCZLoadedInputEquiv v split tracks selected _)

theorem targetCCZLoadedAuxEquiv_inactive (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (bank : TargetCCZAuxPacket → Report v) (g : Fin 3) (r : GadgetMemberEndpoint 2) :
    (targetCCZLoadedAuxEquiv v split tracks selected bank).2 g r =
      bank (.gadget g ((!(selected g),r.1),r.2)) := rfl

/-- Read the four H resource pairs and three controlled banks back from
their chronological loaded coordinates. -/
noncomputable def targetCCZLoadedAuxByGate (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (tail : NativeUseResourceTail v split tracks 0 10) :
    (Fin 4 → BellRecord v) ×
      (Fin 3 → (BellResourceSite (controlledInputSites split tracks) → Report v) × (Fin 4 → Report v)) :=
  (targetCCZActiveAuxOrder v split tracks).symm tail

/-- Each original fresh H endpoint is recovered from the exact gate
packet of the loaded resource chart. -/
theorem targetCCZLoadedAuxEquiv_symm_hadamard (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (aux : NativeUseResourceTail v split tracks 0 10 × InactiveBasis v) (g : Fin 4) (r : Fin 2) :
    let active := targetCCZLoadedAuxByGate v split tracks aux.1
    (targetCCZLoadedAuxEquiv v split tracks selected).symm aux (.hadamard g r) = ![(active.1 g).1,(active.1 g).2] r :=
  rfl

/-- The inverse loaded chart uses the controlled bank at its physical
port for the selected member, and the untouched coordinate for the
other member. -/
theorem targetCCZLoadedAuxEquiv_symm_gadget (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (aux : NativeUseResourceTail v split tracks 0 10 × InactiveBasis v) (g : Fin 3) (b : Bool) (r : GadgetMemberEndpoint 2) :
    let active := targetCCZLoadedAuxByGate v split tracks aux.1
    let group := active.2 g
    (targetCCZLoadedAuxEquiv v split tracks selected).symm aux (.gadget g ((b,r.1),r.2)) =
      if b = selected g then controlledResourceReindex split tracks group.1 group.2 (.inl r)
      else aux.2 g r := by
  intro active group
  change (if b = selected g then fun u => controlledResourceReindex split tracks group.1 group.2 (.inl u)
    else aux.2 g) r = _
  by_cases h : b = selected g <;> simp only [h,if_true,if_false]

/-- Lower-track zeros are the matching lower endpoints of the controlled
bank and retain their original packet order. -/
theorem targetCCZLoadedAuxEquiv_symm_lower (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (aux : NativeUseResourceTail v split tracks 0 10 × InactiveBasis v) (g : Fin 3) (r : Fin 2) :
    let active := targetCCZLoadedAuxByGate v split tracks aux.1
    let group := active.2 g
    (targetCCZLoadedAuxEquiv v split tracks selected).symm aux (.lower g r) =
      controlledResourceReindex split tracks group.1 group.2 (.inr r) :=
  rfl

/-- The working field reads the actual incoming physical row. The
first three are the retained magic packets and the last three the
original live data operands. -/
theorem targetCCZLoadedPlacedInputEquiv_working {v ambient : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (r : Fin 6) (p : Positions v) :
    (targetCCZLoadedPlacedInputEquiv split tracks selected place x).1 r p =
      packetBit (x (place (.inl r,finProdFinEquiv p))) := by
  change (ambientPacketBasis (targetCCZLocalBankPlace place) x).1 (useBankPacketIndex (.inl r)) p = _
  rw [ambientPacketBasis_used]
  change packetBit (x (place (targetCCZLocalBank (useBankPacketIndex.symm (useBankPacketIndex (.inl r))),
    finProdFinEquiv p))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The reference field reads the unopened member at its original
physical wire. -/
theorem targetCCZLoadedPlacedInputEquiv_inactive {v ambient : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (place : (Fin 6 ⊕ TargetCCZAuxPacket) × Fin (3*7^v) ↪ Fin ambient)
    (x : Qubits ambient) (g : Fin 3) (r : GadgetMemberEndpoint 2) (p : Positions v) :
    (targetCCZLoadedPlacedInputEquiv split tracks selected place x).2.2.2.1 g r p =
      packetBit (x (place (.inr (.gadget g ((!(selected g),r.1),r.2)),finProdFinEquiv p))) := by
  let a := TargetCCZAuxPacket.gadget g ((!(selected g),r.1),r.2)
  change (ambientPacketBasis (targetCCZLocalBankPlace place) x).1
      (useBankPacketIndex (targetCCZLocalBank.symm (.inr a))) p = _
  rw [ambientPacketBasis_used]
  change packetBit (x (place (targetCCZLocalBank
    (useBankPacketIndex.symm (useBankPacketIndex (targetCCZLocalBank.symm (.inr a)))),finProdFinEquiv p))) = _
  rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

end QSampVerif
