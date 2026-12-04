import Theorems.Lem_QSampVerif_NativePacketPauliRefinement

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open CCZInjection Distillation
open scoped Matrix

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Label (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k

/-- A strict raw-word tape can be separated at any chronological block
boundary while retaining the actual decoder fiber at each cut. -/
noncomputable def nativePacketOutcomeConcat (m : ℕ → ℕ) (raw : ∀ k, Word m k)
    (accept : ∀ k, Word m k → Finset (Word m k)) :
    (k left right : ℕ) →
      (FutureUseOutcomes m raw accept k left × FutureUseOutcomes m raw accept (physicalReadPathEnd k left) right) ≃
        FutureUseOutcomes m raw accept k (right+left)
  | _,0,_ => Equiv.punitProd _
  | k,left+1,right => (Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl ↥(accept k (raw k))).prodCongr (nativePacketOutcomeConcat m raw accept (k+1) left right))

/-- The exact same chronological boundary splits the Pauli labels. -/
def nativePacketLabelConcat (m : ℕ → ℕ) :
    (k left right : ℕ) → (FutureUseMasks m k left × FutureUseMasks m (physicalReadPathEnd k left) right) ≃
      FutureUseMasks m k (right+left)
  | _,0,_ => Equiv.punitProd _
  | k,left+1,right => (Equiv.prodAssoc _ _ _).trans
      ((Equiv.refl (Label m k)).prodCongr (nativePacketLabelConcat m (k+1) left right))

theorem nativePacketPlainConcat_end (k left right : ℕ) :
    physicalReadPathEnd k (right+left) = physicalReadPathEnd (physicalReadPathEnd k left) right := by
  rw [physicalReadPathEnd_eq_add,physicalReadPathEnd_eq_add,physicalReadPathEnd_eq_add]
  omega

/-- Compose two successive original under-pad windows on each exact
compatible row. The common ciphertext coefficient can be composed
separately since neither window consults it. -/
theorem nativePacketPlainConcat_eq {C : ℕ → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (m : ℕ → ℕ) (U : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (raw : ∀ k, Word m k) (accept : ∀ k, Word m k → Finset (Word m k))
    (k left right : ℕ) (q : FutureUseMasks m k left) (p : FutureUseMasks m (physicalReadPathEnd k left) right)
    (y : FutureUseOutcomes m raw accept k left)
    (z : FutureUseOutcomes m raw accept (physicalReadPathEnd k left) right) (ψ : C k → ℂ) :
    loadedSuffixPlain m C U raw accept k (right+left) (nativePacketLabelConcat m k left right (q,p))
      (nativePacketOutcomeConcat m raw accept k left right (y,z)) ψ =
      loadedSuffixPlain m C U raw accept (physicalReadPathEnd k left) right p z
        (loadedSuffixPlain m C U raw accept k left q y ψ) ∘
          Equiv.cast (congrArg C (nativePacketPlainConcat_end k left right)) := by
  induction left generalizing k with
  | zero => rfl
  | succ left ih =>
    let ψ' := measuredWordSlice (A := C (k+1)) ((y.1 : Word m k)+q.1.1) *ᵥ (U k *ᵥ ψ)
    change loadedSuffixPlain m C U raw accept (k+1) (right+left)
      (nativePacketLabelConcat m (k+1) left right (q.2,p))
      (nativePacketOutcomeConcat m raw accept (k+1) left right (y.2,z)) ψ' = _
    exact ih (k+1) q.2 p y.2 z ψ'

/-- Reindexing the surviving register preserves the clear branch mass. -/
theorem nativePlainMass_comp_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℂ) : nativePlainMass (f ∘ e) = nativePlainMass f :=
  Equiv.sum_comp e (fun b => ‖f b‖^2)

end QSampVerif.NativeFixedTranscript
