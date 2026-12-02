import Theorems.Lem_QSampVerif_TriorthogonalLocalOverlap
import Theorems.Lem_QSampVerif_DistillationJointBudget

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open Distillation TrapCode
open scoped Matrix MatrixOrder ComplexOrder Kronecker Classical

/-- The Section 10 coefficient multiplies the entire accepted branch by the
normalized compressed trace. For inconsistent checks it is zero. -/
noncomputable def oneBadCoefficient (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v) : ℂ :=
  let R := reconstructedTriple i Q
  if compatibleSyndromes i R Q then (8 : ℂ)⁻¹ *
    Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ * (K * coordinateEncoder v)) else 0

theorem oneBadCoefficient_sq_le (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v) :
    ‖oneBadCoefficient v i K Q‖ ^ 2 ≤ (∑ b : Fin 3 → Bool, ∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2) / 8 := by
  unfold oneBadCoefficient
  dsimp only
  split
  · exact normalizedSyndromeTrace_sq_le v _ K
  · simp
    positivity

/-- The actual one-bad CCZ coefficients preserve the full joint Kraus bound on the
remaining bad registers. This is the source's normalized partial-trace inequality,
using the exactly checked coordinate isometry and without fixing the remaining history. -/
theorem oneBadCoefficient_joint_budget {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]
    [DecidableEq S] (v : ℕ) (i : Fin 14)
    (K : J → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (C : J → Matrix T S ℂ) (Q : J → SyndromeFlips v)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1) :
    (∑ j, ‖oneBadCoefficient v i (K j) (Q j)‖ ^ 2 • ((C j)ᴴ * C j)) ≤ 1 := by
  let E (j : J) := (C j)ᴴ * C j
  let D (b : Fin 3 → Bool) (j : J) := ∑ y, ‖(K j * coordinateEncoder v) y b‖ ^ 2
  have hColumn (b : Fin 3 → Bool) : (∑ j, D b j • E j) ≤ (1 : Matrix S S ℂ) := by
    have h := jointKraus_partial_mass_bound (fun y => coordinateEncoder v y b)
      (coordinateEncoder_column_weight v b) K C hJoint
    exact h
  have hSum : (∑ b : Fin 3 → Bool, ∑ j, D b j • E j) ≤ ∑ _ : Fin 3 → Bool, (1 : Matrix S S ℂ) :=
    Finset.sum_le_sum fun b _ => hColumn b
  have hMean : ((1 : ℝ) / 8) • (∑ b : Fin 3 → Bool, ∑ j, D b j • E j) ≤ (1 : Matrix S S ℂ) := by
    have he : ((1 : ℝ) / 8) • (∑ _ : Fin 3 → Bool, (1 : Matrix S S ℂ)) = (1 : Matrix S S ℂ) := by
      ext a b
      simp only [Matrix.smul_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Matrix.one_apply]
      by_cases hab : a = b <;> norm_num [hab, Complex.real_smul]
    apply Matrix.le_iff.mpr
    rw [← he, ← smul_sub]
    exact (Matrix.le_iff.mp hSum).smul (by norm_num)
  have hDistribute : ((1 : ℝ) / 8) • (∑ b : Fin 3 → Bool, ∑ j, D b j • E j) =
      ∑ j, ((∑ b : Fin 3 → Bool, D b j) / 8) • E j := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    ring
  rw [hDistribute] at hMean
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hMean
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact (Matrix.posSemidef_conjTranspose_mul_self (C j)).smul
    (sub_nonneg.mpr (oneBadCoefficient_sq_le v i (K j) (Q j)))

/-- Each individual branch weight lies in the unit interval when its local Kraus
operator is contractive, with no normalization by a syndrome outcome probability. -/
theorem oneBadCoefficient_sq_unit (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v)
    (hK : Kᴴ * K ≤ 1) : ‖oneBadCoefficient v i K Q‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, (oneBadCoefficient_sq_le v i K Q).trans ?_⟩
  have hFamily : (∑ _ : Unit, Kᴴ * K) ≤ 1 := by simpa using hK
  have hColumn (b : Fin 3 → Bool) : (∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2) ≤ 1 := by
    have h := kraus_Born_contract (fun _ : Unit => K) hFamily (fun y => coordinateEncoder v y b)
    rw [coordinateEncoder_column_weight] at h
    simpa only [Fintype.sum_unique, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  apply (div_le_iff₀ (show (0 : ℝ) < 8 by norm_num)).mpr
  calc
    _ ≤ ∑ _ : Fin 3 → Bool, (1 : ℝ) := Finset.sum_le_sum (fun b _ => hColumn b)
    _ = _ := by norm_num

/-- The complete native syndrome branch is the subnormalized honest reconstructed
density times the squared one-bad coefficient, including arbitrary reference entries. -/
theorem acceptedSyndromeDensity_ratio {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (a b : CoordinateTriple v) (r s : Ref) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let A out t := ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
      extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
      coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) out t
    let B out t := referenceSyndromeAmplitude v π k q raw *
      coordinatePauli R (encodeTrapCoordinate v ψ) out t
    A a r * star (A b s) = (↑(‖oneBadCoefficient v i K Q‖ ^ 2) : ℂ) * (B a r * star (B b s)) := by
  dsimp only
  let Q := unpermuteSyndromeFlips π q
  let R := reconstructedTriple i Q
  let A (out : CoordinateTriple v) (t : Ref) := ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
    extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
    coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) out t
  let B (out : CoordinateTriple v) (t : Ref) := referenceSyndromeAmplitude v π k q raw *
    coordinatePauli R (encodeTrapCoordinate v ψ) out t
  have ha (out : CoordinateTriple v) (t : Ref) : A out t = oneBadCoefficient v i K Q * B out t := by
    unfold A
    rw [acceptedSyndromeOperator v π i k q raw h K ψ out t]
    change (if compatibleSyndromes i R Q then _ * B out t else 0) = _
    unfold oneBadCoefficient
    dsimp only
    by_cases hR : compatibleSyndromes i (reconstructedTriple i Q) Q
    · have h' : compatibleSyndromes i R Q := hR
      rw [if_pos h', if_pos hR]
    · have h' : ¬compatibleSyndromes i R Q := hR
      rw [if_neg h', if_neg hR, zero_mul]
  let c := oneBadCoefficient v i K Q
  change A a r * star (A b s) = (↑(‖c‖ ^ 2) : ℂ) * (B a r * star (B b s))
  have hc : (↑(‖c‖ ^ 2) : ℂ) = c * star c := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj c).symm
  rw [ha, ha, star_mul, hc]
  change (c * B a r) * (star (B b s) * star c) = (c * star c) * (B a r * star (B b s))
  ring

end QSampVerif.TriorthogonalCCZ
