import Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestClearProduct
import Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartGeometry

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

variable {v depth ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun v depth ambient)

private abbrev Roots := Fin (cczRootJobIndices R.jobs).length

/-- The unopened CCZ leaves, every actual node's prepared supplies, and the fresh target groups at the original entry. -/
abbrev OriginalCCZForestStartGroup (lam : ℕ) (C : TargetCircuit) :=
  ((R.Roots × Fin (14^depth)) ⊕ (R.Roots × CCZTreeNode depth × CCZPreparedAuxJob)) ⊕ OriginalTargetFreshGroup lam C

def originalCCZForestStartRole : R.OriginalCCZForestStartGroup lam C → Type
  | .inl (.inl _) => Fin 3
  | .inl (.inr (_,_,a)) => Fin a.kind.logicalWires
  | .inr a => originalTargetFreshRole a

instance (g : R.OriginalCCZForestStartGroup lam C) : Fintype (R.originalCCZForestStartRole g) := by
  rcases g with (p|⟨j,n,a⟩)|a
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype (Fin a.kind.logicalWires))
  · exact inferInstanceAs (Fintype (originalTargetFreshRole a))

instance (g : R.OriginalCCZForestStartGroup lam C) : DecidableEq (R.originalCCZForestStartRole g) := by
  rcases g with (p|⟨j,n,a⟩)|a
  · exact inferInstanceAs (DecidableEq (Fin 3))
  · exact inferInstanceAs (DecidableEq (Fin a.kind.logicalWires))
  · exact inferInstanceAs (DecidableEq (originalTargetFreshRole a))

/-- The grouped original start register uses exactly the physical forest packet indices. -/
def originalCCZForestStartGroupEquiv :
    (Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) ≃ R.OriginalCCZForestSlot lam C where
  toFun
    | ⟨.inl (.inl (j,l)),r⟩ => .inl (j,.inl (l,r))
    | ⟨.inl (.inr (j,n,a)),r⟩ => .inl (j,.inr (n,a.nodePacket r))
    | ⟨.inr a,r⟩ => .inr (originalTargetFreshGroupEquiv lam C ⟨a,r⟩)
  invFun
    | .inl (j,.inl (l,r)) => ⟨.inl (.inl (j,l)),r⟩
    | .inl (j,.inr (n,p)) =>
        let a := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv p)
        ⟨.inl (.inr (j,n,a.1)),a.2⟩
    | .inr p =>
        let a := (originalTargetFreshGroupEquiv lam C).symm p
        ⟨.inr a.1,a.2⟩
  left_inv := by
    rintro ⟨(⟨j,l⟩|⟨j,n,a⟩)|a,r⟩
    · rfl
    · let f (u : Σ a : CCZPreparedAuxJob, Fin a.kind.logicalWires) :
          Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g :=
        ⟨.inl (.inr (j,n,u.1)),u.2⟩
      change f (cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv (a.nodePacket r))) = f ⟨a,r⟩
      have he : cczPreparedAuxPacketEquiv (a.nodePacket (r : Fin a.kind.logicalWires)) =
          cczPreparedAuxJobEquiv ⟨a,r⟩ := a.nodePacket_chart r
      exact congrArg f ((congrArg cczPreparedAuxJobEquiv.symm he).trans (cczPreparedAuxJobEquiv.symm_apply_apply _))
    · let f (u : Σ a : OriginalTargetFreshGroup lam C, originalTargetFreshRole a) :
          Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g :=
        ⟨.inr u.1,u.2⟩
      exact congrArg f ((originalTargetFreshGroupEquiv lam C).symm_apply_apply ⟨a,r⟩)
  right_inv := by
    rintro (⟨j,⟨l,r⟩|⟨n,p⟩⟩|p)
    · rfl
    · let u := cczPreparedAuxJobEquiv.symm (cczPreparedAuxPacketEquiv p)
      change Sum.inl (j,Sum.inr (n,u.1.nodePacket u.2)) = Sum.inl (j,Sum.inr (n,p))
      have he : u.1.nodePacket u.2 = p := by
        apply cczPreparedAuxPacketEquiv.injective
        exact (u.1.nodePacket_chart u.2).trans (cczPreparedAuxJobEquiv.apply_symm_apply _)
      rw [he]
    · exact congrArg Sum.inr ((originalTargetFreshGroupEquiv lam C).apply_symm_apply p)

variable (member : R.Roots → CCZPublicMembers depth)

private def originalCCZForestFullStartEquiv :
    R.OriginalCCZForestSlot lam C ≃ R.originalCCZForestSlots lam C 0 member :=
  ⟨fun a => ⟨a,by rw [R.originalCCZForestSlots_zero]; trivial⟩,Subtype.val,fun _ => rfl,fun a => Subtype.ext rfl⟩

abbrev originalCCZForestStartCount :=
  let S := R.originalCCZForestSlots lam C 0 member
  @Fintype.card S (R.originalCCZForestSlotsFintype S)

def originalCCZForestStartIndex :
    (Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) ≃
      Fin (R.originalCCZForestStartCount (lam := lam) (C := C) member) :=
  (R.originalCCZForestStartGroupEquiv.trans (R.originalCCZForestFullStartEquiv member)).trans
    (R.originalCCZForestSlotsIndex (R.originalCCZForestSlots lam C 0 member))

theorem originalCCZForestStartIndex_wire
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (a : Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) (u : Fin (3*7^v)) :
    R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 member)
      (R.originalCCZForestStartIndex member a,u) = geom (R.originalCCZForestStartGroupEquiv a,u) := by
  let S := R.originalCCZForestSlots lam C 0 member
  let x := R.originalCCZForestFullStartEquiv member (R.originalCCZForestStartGroupEquiv a)
  exact congrArg (fun b : S => geom (b.val,u)) ((R.originalCCZForestSlotsIndex S).symm_apply_apply x)

/-- The start forest under-pad clear column, with one independent factor for each original actual resource group. -/
def originalCCZForestStartClearProduct
    (ψ : (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ) :
    RegisterBasis v (R.originalCCZForestStartCount (lam := lam) (C := C) member) → ℂ :=
  fun x => ∏ g, ψ g (fun r => x (R.originalCCZForestStartIndex member ⟨g,r⟩))

theorem originalCCZForestStartClearProduct_weight
    (ψ : (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ)
    (hNorm : ∀ g, nativePlainMass (ψ g) = 1) :
    nativePlainMass (R.originalCCZForestStartClearProduct member ψ) = 1 := by
  let E := (R.originalCCZForestStartIndex (lam := lam) (C := C) member).symm.arrowCongr (Equiv.refl (Report v))
  let f (x : (Σ g : R.OriginalCCZForestStartGroup lam C, R.originalCCZForestStartRole g) → Report v) :=
    ∏ g, ψ g (fun r => x ⟨g,r⟩)
  calc
    _ = nativePlainMass f := E.sum_comp (fun x => ‖f x‖^2)
    _ = ∏ g, nativePlainMass (ψ g) := originalCCZPacketProduct_weight ψ
    _ = 1 := Finset.prod_eq_one (fun g _ => hNorm g)

theorem originalCCZForestStartClearProduct_pad (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v (R.originalCCZForestStartCount (lam := lam) (C := C) member))
    (ψ : (g : R.OriginalCCZForestStartGroup lam C) → (R.originalCCZForestStartRole g → Report v) → ℂ)
    (x : RegisterBasis v (R.originalCCZForestStartCount (lam := lam) (C := C) member)) :
    let E := R.originalCCZForestStartIndex (lam := lam) (C := C) member
    (packetBankPadMatrix π k *ᵥ R.originalCCZForestStartClearProduct member ψ) x =
      ∏ g, (packetBankPadMatrix π (fun r => k (E ⟨g,r⟩)) *ᵥ ψ g) (fun r => x (E ⟨g,r⟩)) := by
  intro E
  let f := R.originalCCZForestStartClearProduct member ψ
  have hf : (fun z => f (z ∘ E.symm)) = fun z => ∏ g, ψ g (fun r => z ⟨g,r⟩) := by
    funext z
    unfold f originalCCZForestStartClearProduct
    apply Finset.prod_congr rfl
    intro g _
    apply congrArg (ψ g)
    funext r
    exact congrArg z (E.symm_apply_apply ⟨g,r⟩)
  change (packetBankPadMatrix π k *ᵥ f) x = _
  rw [packetBankPadMatrix_at_equiv E π k f x,hf,originalCCZPacketProduct_pad]
  rfl

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun
