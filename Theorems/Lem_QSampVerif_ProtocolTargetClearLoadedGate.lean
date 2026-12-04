import Theorems.Lem_QSampVerif_ProtocolTargetClearGateState
import Theorems.Lem_QSampVerif_NativePacketPlainComposition

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

abbrev TargetGateLivePast (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ) :=
  RegisterBasis v (Width lam C) × targetGatePastBasis v lam C R i

/-- The loaded clear gate input keeps an arbitrary live and retired
amplitude with the original unopened normalized resource product. -/
noncomputable def targetClearLoadedGate {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ψ : TargetGateLivePast v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) : ℂ :=
  targetClearGateFuture v lam C orders i (Last lam C-i) x.2.1 * ψ (x.1,x.2.2)

private theorem targetClearGateFuture_reindex_length {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : ℕ) {a b : ℕ} (e : a = b) (x : targetGateFutureBasis v lam C i a) :
    targetClearGateFuture v lam C orders i a x =
      targetClearGateFuture v lam C orders i b (cast (congrArg (targetGateFutureBasis v lam C i) e) x) := by
  cases e
  rfl

/-- Open the head of the original future bank without touching the
arbitrary live and retired amplitude. -/
theorem targetClearLoadedGate_open {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (orders : ℕ → Fin 3 → Bool) (i : Fin (Last lam C)) (ψ : TargetGateLivePast v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) :
    let z := targetGateBoundaryOpen R i x
    targetClearLoadedGate orders i ψ x =
      (targetClearGateFresh v lam C orders i z.2.1 *
        targetClearGateFuture v lam C orders (i.val+1) (Last lam C-(i.val+1)) z.2.2.1) *
        ψ (z.1,z.2.2.2) := by
  intro z
  unfold targetClearLoadedGate
  have h := targetClearGateFuture_reindex_length orders i (targetGateRemaining_succ i) x.2.1
  exact congrArg (· * ψ (x.1,x.2.2)) h

/-- Loading the unopened original bank changes no clear mass. -/
theorem targetClearLoadedGate_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    nativePlainMass (targetClearLoadedGate orders i ψ) = nativePlainMass ψ := by
  let E : TargetGateBoundaryBasis v lam C R i ≃
      targetGateFutureBasis v lam C i (Last lam C-i) × TargetGateLivePast v lam C R i :=
    { toFun := fun x => (x.2.1,x.1,x.2.2)
      invFun := fun x => (x.2.1,x.1,x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let φ (z : targetGateFutureBasis v lam C i (Last lam C-i) × TargetGateLivePast v lam C R i) :=
    targetClearGateFuture v lam C orders i (Last lam C-i) z.1 * ψ z.2
  change nativePlainMass (φ ∘ E) = _
  rw [nativePlainMass_comp_equiv]
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [φ,norm_mul,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  change nativePlainMass (targetClearGateFuture v lam C orders i (Last lam C-i)) * nativePlainMass ψ = _
  rw [targetClearGateFuture_mass,one_mul]
  rfl

end QSampVerif
