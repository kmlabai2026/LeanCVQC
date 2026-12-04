import Theorems.Lem_QSampVerif_ProtocolTargetCCZLoadedInputChart

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms TrapCode CCZInjection Distillation TriorthogonalCCZ GardenHose
open scoped Classical

/-- The basis of every original fresh CCZ packet before member selection. -/
abbrev TargetCCZGateFreshBasis (v : ℕ) := RegisterBasis v 3 × (TargetCCZAuxPacket → Report v)

/-- The lower outputs and the entirely unopened member survive the local
CCZ read and are carried as a joint reference in later gates. -/
abbrev TargetCCZGateRetiredBasis (v : ℕ) := RegisterBasis v 6 × (Fin 3 → GadgetMemberEndpoint 2 → Report v)

private abbrev OutsideBasis {n : ℕ} (v : ℕ) (operand : Fin 3 ↪ Fin n) := OutsideSelection operand → Report v
private abbrev Inactive (v : ℕ) := Fin 3 → GadgetMemberEndpoint 2 → Report v

private def targetCCZInputWorkingEquiv (v : ℕ) :
    (RegisterBasis v 3 × RegisterBasis v 3) ≃ RegisterBasis v 6 :=
  (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) (Report v)).symm.trans
    (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (Equiv.refl _))

private def targetCCZInputJoinEquiv {v : ℕ} {R : Type*} :
    (RegisterBasis v 6 × (TargetCCZAuxPacket → Report v)) × R ≃
      ((Fin 6 ⊕ TargetCCZAuxPacket → Report v) × R) :=
  ((Equiv.sumArrowEquivProdArrow _ _ (Report v)).symm).prodCongr (Equiv.refl R)

/-- Focus the named compiled operands, load the actual prepared magic
and auxiliary bank, and carry every other packet to the outside factor. -/
noncomputable def targetCCZSelectedRegisterInput {n : ℕ} (v : ℕ) (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (R : Type*) :
    (RegisterBasis v n × TargetCCZGateFreshBasis v × R) ≃
      NativeUseRegister v split tracks 0 (Inactive v × (OutsideBasis v operand × R)) := by
  let focus := (selectedRegister operand (Report v)).prodCongr (Equiv.refl (TargetCCZGateFreshBasis v × R))
  let order : ((RegisterBasis v 3 × OutsideBasis v operand) × TargetCCZGateFreshBasis v × R) ≃
      ((RegisterBasis v 3 × RegisterBasis v 3) × (TargetCCZAuxPacket → Report v)) × (OutsideBasis v operand × R) :=
    { toFun := fun p => (((p.2.1.1,p.1.1),p.2.1.2),(p.1.2,p.2.2))
      invFun := fun p => ((p.1.1.2,p.2.1),((p.1.1.1,p.1.2),p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let working := ((targetCCZInputWorkingEquiv v).prodCongr (Equiv.refl (TargetCCZAuxPacket → Report v))).prodCongr
    (Equiv.refl (OutsideBasis v operand × R))
  exact focus.trans (order.trans (working.trans (targetCCZInputJoinEquiv.trans
    (targetCCZLoadedInputEquiv v split tracks selected _))))

theorem targetCCZSelectedRegisterInput_at {n : ℕ} (v : ℕ) (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) {R : Type*}
    (x : RegisterBasis v n × TargetCCZGateFreshBasis v × R) :
    let p := targetCCZSelectedRegisterInput v operand split tracks selected R x
    let F : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
    (∀ r, p.1 (F (.inl r)) = x.2.1.1 r) ∧ (∀ r, p.1 (F (.inr r)) = x.1 (operand r)) ∧
      p.2.2.2.2 = ((selectedRegister operand (Report v) x.1).2,x.2.2) := by
  intro p F
  let pairs := Sum.elim x.2.1.1 ((selectedRegister operand (Report v) x.1).1)
  refine ⟨fun r => ?_,fun r => ?_,rfl⟩
  · change pairs (F.symm (F (.inl r))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change pairs (F.symm (F (.inr r))) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem targetCCZSelectedRegisterInput_resources {n : ℕ} (v : ℕ) (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) {R : Type*}
    (x : RegisterBasis v n × TargetCCZGateFreshBasis v × R) :
    let p := targetCCZSelectedRegisterInput v operand split tracks selected R x
    (p.2.1,p.2.2.2.1) = targetCCZLoadedAuxEquiv v split tracks selected x.2.1.2 :=
  rfl

/-- Put the three original CCZ survivors back into their named operands.
The new reference contains exactly the retired lower rows, the unopened
members, and the previous reference. -/
noncomputable def targetCCZSelectedRegisterOutput {n : ℕ} (v : ℕ) (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (R : Type*) :
    NativeUseRegister v split tracks 10 (Inactive v × (OutsideBasis v operand × R)) ≃
      (RegisterBasis v n × TargetCCZGateRetiredBasis v × R) := by
  let strip : NativeUseRegister v split tracks 10 (Inactive v × (OutsideBasis v operand × R)) ≃
      ((RegisterBasis v 3 × OutsideBasis v operand) × TargetCCZGateRetiredBasis v × R) :=
    { toFun := fun p => ((p.1,p.2.2.2.2.1),(p.2.2.1,p.2.2.2.1),p.2.2.2.2.2)
      invFun := fun p => (p.1.1,(),p.2.1.1,p.2.1.2,p.1.2,p.2.2)
      left_inv := fun p => by obtain ⟨a,tail,b,c,d,e⟩ := p; cases tail; rfl
      right_inv := fun _ => rfl }
  exact strip.trans ((selectedRegister operand (Report v)).symm.prodCongr (Equiv.refl _))

theorem targetCCZSelectedRegisterOutput_at {n : ℕ} (v : ℕ) (operand : Fin 3 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) {R : Type*}
    (x : NativeUseRegister v split tracks 10 (Inactive v × (OutsideBasis v operand × R))) :
    let p := targetCCZSelectedRegisterOutput v operand split tracks R x
    selectedRegister operand (Report v) p.1 = (x.1,x.2.2.2.2.1) ∧
      p.2 = ((x.2.2.1,x.2.2.2.1),x.2.2.2.2.2) := by
  intro p
  refine ⟨?_,rfl⟩
  exact (selectedRegister operand (Report v)).apply_symm_apply _

end QSampVerif
