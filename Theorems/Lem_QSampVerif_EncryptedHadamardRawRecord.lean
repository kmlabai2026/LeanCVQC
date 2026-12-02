import Theorems.Lem_QSampVerif_BellRawRecordUniform
import Theorems.Lem_QSampVerif_EncryptedHadamard

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

private theorem logicalBellPairs_one {Ref : Type*} (ψ : BellLabel → Ref → ℂ)
    (b : BellLabel) (r : Ref) :
    logicalBellPairs 1 (fun u => ψ (u 0)) (fun _ => b) r = logicalBell ψ b r := by
  unfold logicalBellPairs
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) BellLabel).symm]
  simp only [Equiv.funUnique, Equiv.piUnique_symm_apply, Fin.prod_univ_one,
    logicalBellKernel, logicalBell, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ y : Bool, if y = xor i b.2 then hadamard b.1 i * ψ (i,y) r else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Native homomorphic H consumption, with its actual raw X/Z reports retained.
Only the two measured packet pads are averaged here. -/
noncomputable def encryptedHadamardRawDensity {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (eX eZ : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (u w : Report v × Ref) : ℂ :=
  (Fintype.card (BellPads v 1) : ℂ)⁻¹ * ∑ C : BellPads v 1,
    let K := bellPads v 1 C
    let p i := (K i).1
    let q i := (K i).2
    let h := attackedBellPairs v 1 π p q (fun _ => eX) (fun _ => eZ)
      (fun x => hadamardMagicInput v π k ψ (x 0)) (fun _ => raw)
    if decodeBellPairs v 1 π p q (fun _ => raw) = some (fun _ => b) then h u * star (h w) else 0

/-- At each original raw report, the literal H injection with a fixed low-weight
history gives the ideal H and the exact updated live key, or yields rejection. -/
theorem encryptedHadamardRawDensity_eq {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → Ref → ℂ)
    (eX eZ : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (u w : Report v × Ref)
    (heX : (MeasurementBasis.x.flipSupport eX).card < 3 ^ v)
    (heZ : (MeasurementBasis.z.flipSupport eZ).card < 3 ^ v) :
    encryptedHadamardRawDensity v π k ψ eX eZ raw b u w =
      if MeasurementBasis.x.undetectedFlip v π eX ∧ MeasurementBasis.z.undetectedFlip v π eZ then
        let k' := absorbLogicalFrame π k b.1 b.2
        let φ o t := ∑ d, hadamard o d * ψ d t
        (Fintype.card (BellRecord v) : ℂ)⁻¹ * ((4 : ℂ)⁻¹ *
          (encrypt π k' (encodeWithTraps v φ) u.1 u.2 *
            star (encrypt π k' (encodeWithTraps v φ) w.1 w.2)))
      else 0 := by
  let hψ := hadamardMagicInput v π k ψ
  let U (x : Fin 1 → BellLabel) := hψ (x 0)
  let a (_ : Fin 1) := raw
  let z (_ : Fin 1) := b
  have he : bellPairHistoryPasses v 1 π (fun _ => eX) (fun _ => eZ) ↔
      MeasurementBasis.x.undetectedFlip v π eX ∧ MeasurementBasis.z.undetectedFlip v π eZ :=
    ⟨fun h => h 0, fun h _ => h⟩
  have h := sumAttackedBellPairs_rawDensity v 1 π (fun _ => eX) (fun _ => eZ)
    U a z u w (fun _ => heX) (fun _ => heZ)
  by_cases hPass : MeasurementBasis.x.undetectedFlip v π eX ∧ MeasurementBasis.z.undetectedFlip v π eZ
  · rw [if_pos (he.2 hPass)] at h
    rw [if_pos hPass]
    have hRaw : encryptedHadamardRawDensity v π k ψ eX eZ raw b u w =
        honestRawBellDensity v 1 π U a z u w :=
      congrArg ((Fintype.card (BellPads v 1) : ℂ)⁻¹ * ·) h
    rw [hRaw, honestRawBellDensity_uniform, logicalBellPairs_one, logicalBellPairs_one]
    have hc : Fintype.card (Fin 1 → BellRecord v) = Fintype.card (BellRecord v) :=
      Fintype.card_congr (Equiv.funUnique (Fin 1) (BellRecord v))
    rw [hc]
    let p : Pad (Positions v) := ⟨0,0⟩
    have hBell := reportDensity_encryptedBell v π p p hψ b u w
    rw [← hBell]
    have hIdeal := reportDensity_encryptedHadamard v π p p k ψ b u.1 w.1 u.2 w.2
    simpa only [Prod.eta] using congrArg ((Fintype.card (BellRecord v) : ℂ)⁻¹ * ·) hIdeal
  · rw [if_neg (mt he.1 hPass)] at h
    rw [if_neg hPass]
    exact (congrArg ((Fintype.card (BellPads v 1) : ℂ)⁻¹ * ·) h).trans (mul_zero _)

end QSampVerif.TrapCode
