import Theorems.Lem_QSampVerif_CCZNativeLowWeightBellSlice
import Theorems.Lem_QSampVerif_CCZNativeClearRows

set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev OneBellWord (v : ℕ) := Fin (1 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private theorem decodeBell_reindex_unpadded (v : ℕ) (π : Equiv.Perm (Positions v)) (raw : BellRecord v) :
    decodeBell v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π,raw.2 ∘ π) =
      decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw := by
  simp only [decodeBell, cnotPadUpdate, add_zero, decodeRawX, decodeRawZ, rawXIndex, rawZIndex,
    Equiv.coe_refl, Function.comp_id]

private theorem preparePhysicalBellRead_loadedHadamard_apply {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (φ : RegisterBasis v n → Ref → ℂ) (w : OneBellWord v) (a : RegisterBasis v n) (r : Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let ψ (s : LoadedHadamardBasis v n Ref) :=
      φ s.2.1 s.2.2 * encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ s.1.1 s.1.2
    let raw := (packBellWords v 1).symm w 0
    (preparePhysicalBellRead v 1 π P *ᵥ ψ) (w,(a,r)) =
      physicalHadamardAt v n (Equiv.refl _) i ⟨0,0⟩ ⟨0,0⟩ (raw.1 ∘ π, raw.2 ∘ π) φ a r := by
  dsimp only
  rw [preparePhysicalBellRead_clear_rows]
  let y := bellClearWordEquiv v 1 π w
  let a₀ := (packBellWords v 1).symm y
  have h : y = packBellWords v 1 a₀ := ((packBellWords v 1).apply_symm_apply y).symm
  have hRaw := bellClearWordEquiv_unpack v 1 π w 0
  change (preparePhysicalBellRead v 1 (Equiv.refl _) (loadedHadamardPreparation v n i Ref) *ᵥ _) (y,(a,r)) = _
  rw [h]
  rw [preparePhysicalBellRead_apply_physicalReport]
  have hA : a₀ 0 = (((packBellWords v 1).symm w 0).1 ∘ π, ((packBellWords v 1).symm w 0).2 ∘ π) := hRaw
  simp only [sequentialBellReads, Fin.cons_zero, loadedHadamardPreparation_initialized, hA,
    physicalHadamardAt, measureRawPair]
  rfl

/-- An actual initialized clear H resource, placed at the selected data wire,
gives exactly the intended logical H under its decoded output frame. The
coefficient depends on the shifted raw report and the fixed Bell label alone. -/
theorem loadedHadamard_nativeSlice_lowWeight {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (φ : Qubits n → Ref → ℂ) (w : OneBellWord v) (b : BellLabel) (e f : Pad (Positions v))
    (hW : w ∈ strictBellWords v 1 π (fun _ => b))
    (he : ((MeasurementBasis.x).flipSupport e).card < 3 ^ v)
    (hf : ((MeasurementBasis.z).flipSupport f).card < 3 ^ v) (a : RegisterBasis v n) (r : Ref) :
    let P := loadedHadamardPreparation v n i Ref
    let zero := (⟨0,0⟩ : Pad (Positions v))
    let ψ (s : LoadedHadamardBasis v n Ref) :=
      encodeRegister v n (Equiv.refl _) (fun _ => zero) φ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2
    let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
    let raw := (packBellWords v 1).symm y 0
    let rd : BellRecord v := (raw.1 ∘ π, raw.2 ∘ π)
    (preparePhysicalBellRead v 1 π P *ᵥ ψ) (y,(a,r)) =
      if (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f then
        authenticatedHadamardCoeff v (Equiv.refl _) zero zero zero rd b *
          encodeRegister v n (Equiv.refl _)
            (Function.update (fun _ => zero) i (absorbLogicalFrame (Equiv.refl _) zero b.1 b.2))
            (logicalHadamardAt i φ) a r
      else 0 := by
  dsimp only
  rw [preparePhysicalBellRead_loadedHadamard_apply, physicalHadamardAt_factor, decodeBell_reindex_unpadded]
  let y := w + bellPacketFaultWord v 1 (fun _ => e) (fun _ => f)
  let raw := (packBellWords v 1).symm y 0
  let h := strictBellWords_shifted_lowWeight v 1 π (fun _ => e) (fun _ => f) w (fun _ => b)
    (fun _ => he) (fun _ => hf) hW
  have heq : bellPairHistoryPasses v 1 π (fun _ => e) (fun _ => f) ↔
      (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f :=
    ⟨fun h => h 0, fun h _ => h⟩
  by_cases hp : (MeasurementBasis.x).undetectedFlip v π e ∧ (MeasurementBasis.z).undetectedFlip v π f
  · rw [if_pos hp]
    have hd := h.trans (if_pos (heq.2 hp))
    have hOne : decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw = some b := (decodeBellPairs_eq_some v 1 π _ _ _ _).1 hd 0
    rw [hOne]
  · rw [if_neg hp]
    have hd := h.trans (if_neg (mt heq.1 hp))
    have hOne : decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw = none := by
      cases hD : decodeBell v π ⟨0,0⟩ ⟨0,0⟩ raw with
      | none => rfl
      | some b' =>
        have hb : decodeBellPairs v 1 π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
            ((packBellWords v 1).symm y) = some (fun _ => b') := by
          apply (decodeBellPairs_eq_some v 1 π _ _ _ _).2
          intro j
          rw [Subsingleton.elim j (0 : Fin 1)]
          exact hD
        rw [hd] at hb
        cases hb
    rw [hOne]

alias loadedHadamardPhysicalRead_apply := preparePhysicalBellRead_loadedHadamard_apply

end QSampVerif.CCZInjection
