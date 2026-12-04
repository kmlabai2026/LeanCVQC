import Theorems.Lem_QSampVerif_NativeMBQCOriginalInitialPadCoins
import Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyAverage

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

/-- Original ideal retained source labels together with the independent
four-bit seed assigned to that particular original source slot. -/
def OriginalIdealPreparationPadCoin (computational : Bool) : Type :=
  match computational with
  | true => Bool × Qubits 4
  | false => (Fin 4 × Bool) × Qubits 4

/-- The original seed coordinates unused in the long key calculation. -/
def OriginalIdealPreparationSparePadCoin (computational : Bool) : Type :=
  match computational with
  | true => Bool
  | false => Qubits 3

instance (b : Bool) : Fintype (OriginalIdealPreparationPadCoin b) := by cases b <;> unfold OriginalIdealPreparationPadCoin <;> infer_instance
instance (b : Bool) : Fintype (OriginalIdealPreparationSparePadCoin b) := by cases b <;> unfold OriginalIdealPreparationSparePadCoin <;> infer_instance
instance (b : Bool) : Nonempty (OriginalIdealPreparationSparePadCoin b) := by cases b <;> unfold OriginalIdealPreparationSparePadCoin <;> infer_instance

/-- The exact original post-retention key of one ideal source label. -/
def originalIdealPreparationPadKey : (b : Bool) → OriginalIdealPreparationPadCoin b → Key
  | true, (label,seed) => rspInitialPadKeyOfCoins (.computational label) seed
  | false, ((choice,label),seed) => rspInitialPadKeyOfCoins (.equatorial (rspEquatorPhase choice label)) seed

/-- The original initial source-pad relations are invertible at each
actual slot, in both source modes. -/
def originalIdealPreparationPadCoinEquiv : (b : Bool) →
    OriginalIdealPreparationPadCoin b ≃ Key × OriginalIdealPreparationSparePadCoin b
  | true => originalComputationalPadCoins
  | false => originalEquatorialPadCoins

theorem originalIdealPreparationPadCoinEquiv_key (b : Bool) (q : OriginalIdealPreparationPadCoin b) :
    (originalIdealPreparationPadCoinEquiv b q).1 = originalIdealPreparationPadKey b q := by
  cases b with
  | false =>
    obtain ⟨⟨choice,label⟩,seed⟩ := q
    exact originalEquatorialPadCoins_key choice label seed
  | true =>
    obtain ⟨label,seed⟩ := q
    exact originalComputationalPadCoins_key label seed

/-- An arbitrary original roster of ideal independent retained labels
and original four-bit seed words has uniform long keys jointly, with
all unused original seed bits retained in the second coordinate. -/
def originalIdealPreparationPadTableEquiv {I : Type} (computational : I → Bool) :
    (∀ i, OriginalIdealPreparationPadCoin (computational i)) ≃
      (I → Key) × (∀ i, OriginalIdealPreparationSparePadCoin (computational i)) :=
  (Equiv.piCongrRight (fun i => originalIdealPreparationPadCoinEquiv (computational i))).trans
    { toFun := fun a => (fun i => (a i).1,fun i => (a i).2)
      invFun := fun a i => (a.1 i,a.2 i)
      left_inv := fun a => by funext i; exact Prod.eta (a i)
      right_inv := fun _ => rfl }

theorem originalIdealPreparationPadTableEquiv_key {I : Type} (computational : I → Bool)
    (q : ∀ i, OriginalIdealPreparationPadCoin (computational i)) :
    (originalIdealPreparationPadTableEquiv computational q).1 =
      fun i => originalIdealPreparationPadKey (computational i) (q i) :=
  funext fun i => originalIdealPreparationPadCoinEquiv_key (computational i) (q i)

/-- Uniform averaging of the original ideal long source-pad calculation
retains the same exact joint input law on all original positions. -/
theorem originalIdealPreparationPadTable_average {I : Type} [Fintype I] {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y] (computational : I → Bool) (f : (I → Key) → Y) :
    (Fintype.card (∀ i, OriginalIdealPreparationPadCoin (computational i)) : ℂ)⁻¹ •
      (∑ q : ∀ i, OriginalIdealPreparationPadCoin (computational i),
        f (fun i => originalIdealPreparationPadKey (computational i) (q i))) =
      (Fintype.card (I → Key) : ℂ)⁻¹ • (∑ key : I → Key, f key) := by
  let Spare := ∀ i, OriginalIdealPreparationSparePadCoin (computational i)
  let E := originalIdealPreparationPadTableEquiv computational
  let g (q : ∀ i, OriginalIdealPreparationPadCoin (computational i)) :=
    f (fun i => originalIdealPreparationPadKey (computational i) (q i))
  have hGroup (key : I → Key) (spare : Spare) : g (E.symm (key,spare)) = f key := by
    unfold g
    rw [← originalIdealPreparationPadTableEquiv_key,show E (E.symm (key,spare)) = (key,spare) from E.apply_symm_apply _]
  change (Fintype.card (∀ i, OriginalIdealPreparationPadCoin (computational i)) : ℂ)⁻¹ • (∑ q, g q) = _
  rw [nativeMBQCUniform_reindex_split E g (fun key (_ : Spare) => f key) hGroup]
  have hCard : (Fintype.card Spare : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hOne (key : I → Key) : (Fintype.card Spare : ℂ)⁻¹ • (∑ _ : Spare, f key) = f key := by
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hCard,one_smul]
  apply congrArg (fun M : Y => (Fintype.card (I → Key) : ℂ)⁻¹ • M)
  apply Finset.sum_congr rfl
  intro key _
  exact hOne key

end

end QSampVerif.HNTest
