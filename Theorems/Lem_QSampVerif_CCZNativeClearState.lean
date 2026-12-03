import Theorems.Lem_QSampVerif_CCZNativeRetiredControlledFrame
import Theorems.Lem_QSampVerif_CCZNativeLogicalFrames

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

/-- The clear initial resource at the actual selected native group. A
direct measurement contributes a single trivial resource coordinate. -/
noncomputable def nativeUseClearResource (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (g : NativeUseGroup) → g.resources v split tr → ℂ
  | .hadamard _, x => encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2
  | .controlled c, x => controlledResourceCipher split tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
      (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (useDecodedBit b.2.2 c) x.1 x.2
  | .direct _, _ => 1

/-- Exactly the unused clear native resource tensor at a chronological
boundary. The source supplies these physical packets in this order. -/
noncomputable def nativeUseClearResourceTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) :
    (s h : ℕ) → NativeUseResourceTail v split tr s h → ℂ
  | _, 0, _ => 1
  | s, h+1, x => nativeUseClearResource v split tr b (nativeUseLayerGroup s) x.1 *
      nativeUseClearResourceTail v split tr b (s+1) h x.2

private def splitClearLower (v m : ℕ) : RegisterBasis v ((m+1)*2) ≃ RegisterBasis v (m*2) × RegisterBasis v 2 :=
  (Equiv.arrowCongr (finCongr (Nat.succ_mul m 2)) (Equiv.refl (Report v))).trans
    (splitRetiredPackets v (m*2)).symm

/-- Append a pair of retired packets using the physical lower-bank order. -/
def appendClearLower (v m : ℕ) : RegisterBasis v (m*2) × RegisterBasis v 2 ≃ RegisterBasis v ((m+1)*2) :=
  (splitClearLower v m).symm

/-- The product state of logically zero, physically encoded lower tracks
retired so far. The last pair occupies the final two packet addresses. -/
noncomputable def nativeUseClearLower (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) :
    (m : ℕ) → RegisterBasis v (m * 2) → ℂ
  | 0, _ => 1
  | m+1, x =>
    let z := splitClearLower v m x
    nativeUseClearLower v tr m z.1 *
      encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) z.2

/-- Retiring a clear zero lower pair is exactly the next chronological
tensor product, with no averaging or projection on old lower packets. -/
theorem nativeUseClearLower_append (v m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (a : RegisterBasis v (m*2)) (b : RegisterBasis v 2) :
    nativeUseClearLower v tr (m+1) (appendClearLower v m (a,b)) =
      nativeUseClearLower v tr m a *
        encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩) b := by
  rw [nativeUseClearLower, appendClearLower, Equiv.apply_symm_apply]

/-- A bank of retired clear lower tracks has unit weight at every stage. -/
theorem nativeUseClearLower_weight (v m : ℕ) (tr : Fin 4 ≃ Bool × Fin 2) :
    (∑ x : RegisterBasis v (m*2), star (nativeUseClearLower v tr m x) * nativeUseClearLower v tr m x) = 1 := by
  induction m with
  | zero => simp [nativeUseClearLower]
  | succ m ih =>
    let L := encodedCNOTLowerTrack v tr (Equiv.refl _) (fun _ => ⟨0,0⟩)
    let E := appendClearLower v m
    have hLo : (∑ x, star (L x) * L x) = 1 := encodedCNOTLowerTrack_weight v tr (Equiv.refl _) _
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type]
    have hProduct (a : RegisterBasis v (m*2)) (b : RegisterBasis v 2) :
        star (nativeUseClearLower v tr (m+1) (E (a,b))) *
          nativeUseClearLower v tr (m+1) (E (a,b)) =
        (star (nativeUseClearLower v tr m a) * nativeUseClearLower v tr m a) * (star (L b) * L b) := by
      rw [nativeUseClearLower_append, star_mul]
      ring
    simp only [hProduct, ← Finset.mul_sum, hLo, mul_one, ih]

private theorem lowerCount_eq_pairs (s : Fin 11) :
    (nativeUseLowerCount s / 2) * 2 = nativeUseLowerCount s := by
  fin_cases s <;> decide

/-- Clear working state, unopened resource tail, and the already retired
lower zero tracks at the actual chronological stage. -/
noncomputable def nativeUseClearBoundary {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (φ : Qubits (nativeUseWorkingCount s) → Ref → ℂ) :
    NativeUseRegister v split tr s Ref → ℂ := fun x =>
  let lower := x.2.2.1 ∘ (finCongr (lowerCount_eq_pairs s))
  nativeUseClearResourceTail v split tr b s (10-s) x.2.1 *
    nativeUseClearLower v tr (nativeUseLowerCount s / 2) lower *
      encodeRegister v (nativeUseWorkingCount s) (Equiv.refl _) (fun _ => ⟨0,0⟩) φ x.1 x.2.2.2

/-- The end of the exact native clear chronology exposes only the encoded
logical working result, three retired normalized lower tracks, and reference. -/
theorem nativeUseClearBoundary_finished {Ref : Type*}
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (φ : Qubits 3 → Ref → ℂ)
    (a : RegisterBasis v 3) (lower : RegisterBasis v 6) (r : Ref) :
    nativeUseClearBoundary v split tr b 10 φ (a,(),lower,r) =
      nativeUseClearLower v tr 3 lower * encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r := by
  change (1 : ℂ) * nativeUseClearLower v tr 3 lower *
    encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r = _
  rw [one_mul]

end QSampVerif.CCZInjection
