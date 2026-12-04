import Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeClean
import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadReference

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix

attribute [local irreducible] nativeOriginalSyndromePadTape nativeOriginalSyndromeRetainedInput

private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Wires (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient

private theorem syndromeAmplitudeDensity_scale {A : Type*} (c : ℂ) (ξ : A → ℂ) :
    amplitudeDensity (c • ξ) = (c * star c) • amplitudeDensity ξ := by
  ext a b
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.smul_apply,Pi.star_apply,
    Matrix.smul_apply,smul_eq_mul,star_mul]
  ac_rfl

private theorem originalSyndromeReferencePad_at {v : ℕ} (d : RegisterKeys v 42) :
    let z := zeroSyndromePads v
    let m := nativeOriginalSyndromeMaskEquiv v
    let p := (nativeOriginalSyndromePadTape v).symm (m z,d)
    let t := runSyndromeKeys p
    syndromeReportKeys t = z ∧ syndromeDataKeys t = d := by
  intro z m p t
  have h := nativeOriginalSyndromePadTape_symm (m z,d)
  change (m (syndromeReportKeys t),syndromeDataKeys t) = (m z,d) at h
  exact ⟨m.injective (congrArg Prod.fst h),congrArg Prod.snd h⟩

/-- The original syndrome row scalar with the measured input key removed.
It depends on the clear accepted word and the ciphertext Pauli history. -/
noncomputable def originalSyndromeReferenceScalar {v : ℕ}
    (π : Equiv.Perm (Positions v)) (y : Word v) (q : Keys v) : ℂ :=
  let z := zeroSyndromePads v
  referenceSyndromeAmplitude v π z q (nativeOriginalSyndromeWord v (y+(nativeOriginalSyndromeMaskEquiv v z).1))

/-- The actual low all-good syndrome row has a scalar independent of the
42 retained original live keys and an unchanged authenticated data row. -/
theorem nativeOriginalSyndromeClean_retainedDensity {v ambient : ℕ} {Out : Type*}
    (place : Wires v ambient) (π : Equiv.Perm (Positions v)) (d : RegisterKeys v 42)
    (φ : Blocks Logical → AmbientPacketReference place → ℂ)
    (K : (Word v × Word v) → Matrix Out (RegisterBasis v 42 × AmbientPacketReference place) ℂ)
    (y : Word v) (q : Keys v) (hAccept : y ∈ nativeOriginalSyndromeAccept v π) :
    let m := nativeOriginalSyndromeMaskEquiv v
    let ψ := nativeOriginalSyndromeRetainedInput place π d
      (syndromeReadProduct (sourceClearSyndromeData v φ) (clearSyndromeAncillas v))
    let α := originalSyndromeReferenceScalar π y q
    let η (u : RegisterBasis v 42 × AmbientPacketReference place) :=
      applyRegisterPads π d (sourceClearSyndromeData v φ) u.1 u.2
    amplitudeDensity (retainedDecodedPauliBranch K y (m q) *ᵥ ψ) =
      if compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q)
      then (α * star α) • amplitudeDensity (K (m q) *ᵥ η) else 0 := by
  intro m ψ α η
  let z := zeroSyndromePads v
  let p := (nativeOriginalSyndromePadTape v).symm (m z,d)
  obtain ⟨hZ,hD⟩ := originalSyndromeReferencePad_at d
  change syndromeReportKeys (runSyndromeKeys p) = z at hZ
  change syndromeDataKeys (runSyndromeKeys p) = d at hD
  have h := nativeOriginalSyndromeClean_density place π p φ K y q hAccept
  dsimp only at h
  rw [hZ,hD] at h
  rw [h]
  split_ifs
  · change amplitudeDensity (K (m q) *ᵥ (α • η)) = _
    rw [Matrix.mulVec_smul,syndromeAmplitudeDensity_scale]
  · rfl

/-- In the original one-bad syndrome row the same measured scalar is
independent of the retained key. The coherent coefficient of the
single physical working coordinate stays in the carried reference. -/
theorem nativeOriginalSyndromeOneBad_retainedDensity {v ambient : ℕ} {Out : Type*}
    (place : Wires v ambient) (π : Equiv.Perm (Positions v)) (d : RegisterKeys v 42)
    (bad : Fin 14) (M : AmbientPacketReference place → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (φ : Blocks Logical → AmbientPacketReference place → ℂ)
    (K : (Word v × Word v) → Matrix Out (RegisterBasis v 42 × AmbientPacketReference place) ℂ)
    (y : Word v) (q : Keys v) (hAccept : y ∈ nativeOriginalSyndromeAccept v π) :
    let m := nativeOriginalSyndromeMaskEquiv v
    let D := sourceClearSyndromeData v φ
    let Q := unpermuteSyndromeFlips π q
    let ψ := nativeOriginalSyndromeRetainedInput place π d
      (syndromeReadProduct (fun a r => syndromeLiveOperator bad (M r) D a r) (clearSyndromeAncillas v))
    let α := originalSyndromeReferenceScalar π y q
    let η (u : RegisterBasis v 42 × AmbientPacketReference place) :=
      oneBadCoefficient v bad (M u.2) Q *
        applyRegisterPads π d (syndromeLivePauli bad (reconstructedTriple bad Q) D) u.1 u.2
    amplitudeDensity (retainedDecodedPauliBranch K y (m q) *ᵥ ψ) =
      (α * star α) • amplitudeDensity (K (m q) *ᵥ η) := by
  intro m D Q ψ α η
  let z := zeroSyndromePads v
  let p := (nativeOriginalSyndromePadTape v).symm (m z,d)
  obtain ⟨hZ,hD⟩ := originalSyndromeReferencePad_at d
  change syndromeReportKeys (runSyndromeKeys p) = z at hZ
  change syndromeDataKeys (runSyndromeKeys p) = d at hD
  have h := nativeOriginalSyndromeOneBad_reference_density place π bad M p φ K y q hAccept
  dsimp only at h
  rw [hZ,hD] at h
  rw [h]
  have hη : (fun u : RegisterBasis v 42 × AmbientPacketReference place =>
      oneBadCoefficient v bad (M u.2) Q *
        (α * applyRegisterPads π d (syndromeLivePauli bad (reconstructedTriple bad Q) D) u.1 u.2)) = α • η := by
    funext u
    exact mul_left_comm _ _ _
  change amplitudeDensity (K (m q) *ᵥ (fun u => oneBadCoefficient v bad (M u.2) Q *
      (α * applyRegisterPads π d (syndromeLivePauli bad (reconstructedTriple bad Q) D) u.1 u.2))) = _
  rw [hη,Matrix.mulVec_smul,syndromeAmplitudeDensity_scale]

end QSampVerif.TriorthogonalCCZ
