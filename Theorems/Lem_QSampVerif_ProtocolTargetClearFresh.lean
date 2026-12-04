import Theorems.Lem_QSampVerif_ProtocolTargetChronologicalBasis
import Theorems.Lem_QSampVerif_ProtocolTargetFreshResource
import Theorems.Lem_QSampVerif_TriorthogonalHonestOutput

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private theorem targetMember_involution (b o : Bool) : xor (xor b o) o = b := by
  cases b <;> cases o <;> rfl

/-- The private member order simply renames the existing auxiliary
coordinates of one target CCZ. -/
def targetCCZFreshAuxRoleEquiv (order : Fin 3 → Bool) : UseBankAux ≃ TargetCCZAuxPacket where
  toFun := targetCCZFreshAuxRole order
  invFun
    | .hadamard g r => .inl (g,r)
    | .gadget g ((b,t),r) => .inr (.inl (g,((xor b (order g),t),r)))
    | .lower g r => .inr (.inr (g,r))
  left_inv p := by
    rcases p with ⟨g,r⟩ | (⟨g,⟨⟨b,t⟩,r⟩⟩ | ⟨g,r⟩)
    · rfl
    · exact congrArg (fun c => (.inr (.inl (g,((c,t),r))) : UseBankAux)) (targetMember_involution b (order g))
    · rfl
  right_inv p := by
    cases p with
    | hadamard g r => rfl
    | gadget g p =>
      obtain ⟨⟨b,t⟩,r⟩ := p
      exact congrArg (fun c => TargetCCZAuxPacket.gadget g ((c,t),r)) (targetMember_involution b (order g))
    | lower g r => rfl

/-- The clear column of an original complete fresh auxiliary bank.
It retains both decorated members of each pair on their physical
packet addresses. -/
noncomputable def targetClearCCZAux {v : ℕ} (order : Fin 3 → Bool)
    (x : TargetCCZAuxPacket → Report v) : ℂ :=
  targetCCZPreparedAuxColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
    (Sum.elim (fun _ => 0) (x ∘ targetCCZFreshAuxRole order) ∘ useBankPacketIndex.symm)

theorem targetClearCCZAux_mass (v : ℕ) (order : Fin 3 → Bool) :
    nativePlainMass (targetClearCCZAux (v := v) order) = 1 := by
  let : DecidableEq ((Fin 3 × GadgetEndpoint 2) ⊕ (Fin 3 × Fin 2)) := instDecidableEqSum
  let E := Equiv.arrowCongr (targetCCZFreshAuxRoleEquiv order).symm (Equiv.refl (Report v))
  let f (a : UseBankAux → Report v) :=
    ‖targetCCZPreparedAuxColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩)
      (Sum.elim (fun _ => 0) a ∘ useBankPacketIndex.symm)‖^2
  change (∑ x : TargetCCZAuxPacket → Report v, f (E x)) = 1
  exact (E.sum_comp f).trans (targetCCZPreparedAux_weight (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (fun _ => 0))

/-- The clean original six working input packets consist of the
verified magic triple and the data selected from the current live
register. The fresh resource factor also includes every auxiliary. -/
noncomputable def targetClearCCZFresh {v : ℕ} (order : Fin 3 → Bool)
    (x : TargetCCZGateFreshBasis v) : ℂ :=
  authenticatedMagicColumn (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) x.1 * targetClearCCZAux order x.2

theorem targetClearCCZFresh_mass (v : ℕ) (order : Fin 3 → Bool) :
    nativePlainMass (targetClearCCZFresh (v := v) order) = 1 := by
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [targetClearCCZFresh,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [authenticatedMagicColumn_weight,one_mul]
  exact targetClearCCZAux_mass v order

end QSampVerif
