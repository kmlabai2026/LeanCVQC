import Theorems.Lem_QSampVerif_CCZNativeGroupGain
import Theorems.Lem_QSampVerif_CCZNativeLowWeightBellSlice

set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev Word (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- The shifted hidden read no longer has any decoded Bell label when a
fault touches a checked trap. The original word need only have passed
its strict read, with no assumption about the fault weight. -/
theorem nativeBell_shifted_decode_trap_zero (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v))
    (w : Fin (n * (3 * 7^v + 3 * 7^v)) → ZMod 2) (b : Fin n → BellLabel)
    (hW : w ∈ strictBellWords v n π b)
    (hTrap : ¬ ∀ i, ((MeasurementBasis.x).flipSupport (e i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (f i)).map π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked) :
    decodeBellPairs v n π (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      ((packBellWords v n).symm (w + bellPacketFaultWord v n e f)) = none := by
  by_contra h
  exact hTrap (strictBellWords_shifted_support v n π e f w b hW h)

/-- The shifted original X or Z read cannot decode after a fault hits a
checked trap, irrespective of its action on the data block. -/
theorem nativeDirect_shifted_decode_trap_zero (v : ℕ) (B : MeasurementBasis)
    (π : Equiv.Perm (Positions v)) (e : Pad (Positions v))
    (w : Fin (3 * 7^v) → ZMod 2) (b : Bool)
    (hW : w ∈ strictUseMeasurementWords B v π b)
    (hTrap : ¬ (B.flipSupport e).map π.symm.toEmbedding ⊆ B.unchecked) :
    B.decode v π ⟨0,0⟩ ((useReportWord v).symm (w + (directWordPad v B e).1)) = none := by
  let raw := (useReportWord v).symm w
  have hAccept : B.decode v π ⟨0,0⟩ raw = some b := by
    simpa only [strictUseMeasurementWords, Finset.mem_filter, Finset.mem_univ, true_and, raw] using hW
  have hWord : (useReportWord v).symm (w + (directWordPad v B e).1) = raw + B.flipMask e := by
    apply (useReportWord v).injective
    rw [Equiv.apply_symm_apply]
    change w + (directWordPad v B e).1 = useReportWord v raw + useReportWord v (B.flipMask e)
    rw [(useReportWord v).apply_symm_apply w]
    cases B <;> rfl
  rw [hWord]
  by_contra h
  exact hTrap (shiftedUnpaddedWord_support_of_decode v B π e raw
    (hAccept ▸ Option.some_ne_none b) h)

/-- Every original packet in the grouped Fourier cut avoids its measured
trap, stated with the same permutation and support as the tail budget. -/
def nativeUseGroupAvoidsTrap (v : ℕ) (π : Equiv.Perm (Positions v))
    (g : NativeUseGroup) (q : Word v g × Word v g) : Prop :=
  ∀ i : g.FaultPacket, ((nativeUseFaultBasis g i).flipSupport (nativeUseFaultPacket v g q i)).map
    π.symm.toEmbedding ⊆ (nativeUseFaultBasis g i).unchecked

theorem nativeUseHadamard_avoidsTrap (v : ℕ) (π : Equiv.Perm (Positions v)) (h : Fin 4)
    (q : Word v (.hadamard h) × Word v (.hadamard h)) :
    nativeUseGroupAvoidsTrap v π (.hadamard h) q ↔
      ((MeasurementBasis.x).flipSupport (nativeUseFaultPacket v (.hadamard h) q false)).map
        π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (nativeUseFaultPacket v (.hadamard h) q true)).map
        π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked := by
  constructor
  · intro h
    exact ⟨h false,h true⟩
  · rintro ⟨hx,hz⟩ i
    cases i <;> assumption

theorem nativeUseControlled_avoidsTrap (v : ℕ) (π : Equiv.Perm (Positions v)) (c : Fin 3)
    (q : Word v (.controlled c) × Word v (.controlled c)) :
    nativeUseGroupAvoidsTrap v π (.controlled c) q ↔ ∀ i : Fin 8,
      ((MeasurementBasis.x).flipSupport (nativeUseFaultPacket v (.controlled c) q (i,false))).map
        π.symm.toEmbedding ⊆ (MeasurementBasis.x).unchecked ∧
      ((MeasurementBasis.z).flipSupport (nativeUseFaultPacket v (.controlled c) q (i,true))).map
        π.symm.toEmbedding ⊆ (MeasurementBasis.z).unchecked := by
  constructor
  · intro h i
    exact ⟨h (i,false),h (i,true)⟩
  · rintro h ⟨i,x⟩
    cases x
    · exact (h i).1
    · exact (h i).2

theorem nativeUseDirect_avoidsTrap (v : ℕ) (π : Equiv.Perm (Positions v)) (d : Fin 3)
    (q : Word v (.direct d) × Word v (.direct d)) :
    nativeUseGroupAvoidsTrap v π (.direct d) q ↔
      ((nativeUseFaultBasis (.direct d) ()).flipSupport (nativeUseFaultPacket v (.direct d) q ())).map
        π.symm.toEmbedding ⊆ (nativeUseFaultBasis (.direct d) ()).unchecked :=
  ⟨fun h => h (), fun h i => by cases i; exact h⟩

end QSampVerif.CCZInjection
