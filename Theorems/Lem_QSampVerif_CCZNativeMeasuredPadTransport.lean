import Theorems.Lem_QSampVerif_CCZNativeLoadedRounds
import Theorems.Lem_QSampVerif_DistillationPhysicalOuterStep

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private theorem useReportWord_dot (v : ℕ) (p q : Report v) :
    useReportWord v p ⬝ᵥ useReportWord v q = p ⬝ᵥ q :=
  Equiv.sum_comp finProdFinEquiv.symm (fun i => p i * q i)

private theorem useReportWord_add (v : ℕ) (p q : Report v) :
    useReportWord v (p + q) = useReportWord v p + useReportWord v q := rfl

/-- Move an original direct packet pad through the actual prescribed X or Z
measurement on arbitrary entangled amplitudes. Only a pad-dependent global
phase is removed by passing to dyads. -/
theorem nativeDirectRead_pad_transport {Ref : Type*} (v : ℕ)
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (ψ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    basis.amplitude (encrypt π p ψ) raw r =
      PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
        measuredBasisPad (directWordPad v basis p)
          (fun x => basis.amplitude ψ ((useReportWord v).symm x.1 ∘ π) x.2) (useReportWord v raw,r) := by
  let p₀ := (padComponents (Positions v)).symm p
  let k := useBasisPad v basis p₀
  have h := useBasisPad_amplitude v basis π p₀ ψ raw r
  change basis.amplitude (encrypt π ((padComponents (Positions v)) p₀) ψ) raw r =
    PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) * _
  simp only [p₀, Equiv.apply_symm_apply] at h ⊢
  rw [h]
  change PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
      (PauliBinary.sign (k.2 ⬝ᵥ (raw + k.1)) * basis.amplitude ψ ((raw + k.1) ∘ π) r) =
    PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
      (PauliBinary.sign (useReportWord v k.2 ⬝ᵥ (useReportWord v raw + useReportWord v k.1)) *
        basis.amplitude ψ ((useReportWord v).symm (useReportWord v raw + useReportWord v k.1) ∘ π) r)
  rw [← useReportWord_add, useReportWord_dot, Equiv.symm_apply_apply]

private theorem packBellWords_dot (v n : ℕ) (p q : Fin n → BellRecord v) :
    packBellWords v n p ⬝ᵥ packBellWords v n q =
      ∑ i, ((p i).1 ⬝ᵥ (q i).1 + (p i).2 ⬝ᵥ (q i).2) := by
  let e : Fin n × Fin (3 * 7 ^ v + 3 * 7 ^ v) ≃ Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) :=
    finProdFinEquiv
  let f : Fin (3 * 7 ^ v) ⊕ Fin (3 * 7 ^ v) ≃ Fin (3 * 7 ^ v + 3 * 7 ^ v) :=
    finSumFinEquiv
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => (packBellWords v n p) j * (packBellWords v n q) j),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp f (fun j => (packBellWords v n p) (e (i,j)) * (packBellWords v n q) (e (i,j))),
    Fintype.sum_sum_type]
  simp only [packBellWords, Equiv.coe_fn_mk, e, f, Equiv.symm_apply_apply]
  exact congrArg₂ (· + ·) (useReportWord_dot v (p i).1 (q i).1)
    (useReportWord_dot v (p i).2 (q i).2)

private theorem sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  classical
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro u s hu ih
    rw [Finset.sum_insert hu, Finset.prod_insert hu, PauliBinary.sign_add, ih]

/-- Transport both pads through each actual Bell CNOT and its X/Z reads.
The full initial reference can contain every future loaded resource, and the
retained raw report remains in original physical packet coordinates. -/
theorem nativeBellRead_pad_transport {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n (encryptBellPackets v n π p q ψ) raw r =
      PauliBinary.sign (∑ i, let P := (cnotPadUpdate (p i) (q i)).1; P.x ⬝ᵥ P.z) *
        measuredBasisPad (physicalBellWordPad v n p q)
          (fun x => measureRawPairs v n ψ (fun i =>
            let a := (packBellWords v n).symm x.1 i
            (a.1 ∘ π,a.2 ∘ π)) x.2) (packBellWords v n raw,r) := by
  rw [measureRawPairs_orientedPads]
  let P i := (cnotPadUpdate (p i) (q i)).1
  let Q i := (cnotPadUpdate (p i) (q i)).2
  let k := physicalBellWordPad v n p q
  let y := packBellWords v n raw + k.1
  change (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (P i).x) *
      PauliBinary.sign ((Q i).z ⬝ᵥ ((raw i).2 + (Q i).x))) * _ =
    PauliBinary.sign (∑ i, (P i).x ⬝ᵥ (P i).z) *
      (PauliBinary.sign (k.2 ⬝ᵥ y) * measureRawPairs v n ψ
        (fun i => let a := (packBellWords v n).symm y i; (a.1 ∘ π,a.2 ∘ π)) r)
  rw [physicalBellWordPad_orient v n π p q raw, ← mul_assoc]
  apply congrArg (· * measureRawPairs v n ψ (orientBellReports π p q raw) r)
  have h1 : k.1 = packBellWords v n (fun i => ((P i).z,(Q i).x)) := by
    rfl
  have h2 : k.2 = packBellWords v n (fun i => ((P i).x,(Q i).z)) := by
    rfl
  rw [show y = packBellWords v n raw + k.1 from rfl, h1, ← packBellWords_add, h2,
    packBellWords_dot, sign_sum, sign_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, PauliBinary.sign_add, dotProduct_add]
  rw [dotProduct_comm (P i).x (raw i).1]
  let θ := PauliBinary.sign ((P i).x ⬝ᵥ (P i).z)
  have h (u : ZMod 2) : u + u = 0 := (by decide : ∀ u : ZMod 2, u + u = 0) u
  have unit : θ * θ = 1 := by
    dsimp only [θ]
    rw [← PauliBinary.sign_add, h, PauliBinary.sign_zero]
  calc
    _ = (θ * θ) * (PauliBinary.sign ((raw i).1 ⬝ᵥ (P i).x) *
        (PauliBinary.sign ((Q i).z ⬝ᵥ (raw i).2) * PauliBinary.sign ((Q i).z ⬝ᵥ (Q i).x))) := by
      rw [unit, one_mul]
    _ = _ := by
      dsimp only [θ]
      ring

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m

private theorem rawWord_mulVec_retainedPaddedBranch {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (Word m × B) (Word m × A) ℂ) (p : Key m) (raw : Word m)
    (ψ : Word m × A → ℂ) :
    (fun b => (M *ᵥ measuredBasisPad p ψ) (raw,b)) =
      retainedPaddedBranch M (raw + p.1) p *ᵥ ψ := by
  funext b
  let e := (Equiv.addRight p.1).prodCongr (Equiv.refl A)
  let f := fun x => M (raw,b) x * measuredBasisPad p ψ x
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl
  intro x _
  have hh : p.1 + p.1 = 0 := funext fun j =>
    (by decide : ∀ z : ZMod 2, z + z = 0) (p.1 j)
  change M (raw,b) (x.1 + p.1,x.2) *
    (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1 + p.1)) * ψ (x.1 + p.1 + p.1,x.2)) =
      M (raw + p.1 + p.1,b) (x.1 + p.1,x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * ψ x
  simp only [add_assoc, hh, add_zero, mul_assoc]

private theorem cutAmplitudeDensity_mulVec {A B : Type*} [Fintype A]
    (K : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (K *ᵥ ψ) = K * amplitudeDensity ψ * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact accepted physical output at the retained original raw word. The
incoming outer operator moves through the native transport, freshly consumed
pad signs cancel, and each Fourier coefficient stays outside the sum of all
compatible hidden measurements. Future pads may be held fixed in prepared. -/
theorem loadedRawRead_sharedResidual {m : ℕ} {C A B : Type*}
    [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A]
    (W : Matrix (Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (Word m × B) (Word m × A) ℂ)
    (accept : Word m → Finset (Word m)) (raw : Word m)
    (seed : Key m → C → ℂ) (prepared : Word m × A → ℂ)
    (phase : Key m → ZMod 2)
    (hPrep : ∀ p, W *ᵥ seed p = PauliBinary.sign (phase p) • measuredBasisPad p prepared) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (Key m) : ℂ)⁻¹ •
      (∑ p : Key m, if raw + p.1 ∈ accept raw then
        amplitudeDensity (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b))
      else 0) =
    ∑ q : Key m, let R₀ := retainedPauliResidual (keepMeasuredWord J) q raw
      R₀ * (∑ y ∈ accept raw, let L := measuredWordSlice (A := A) (y + q.1)
        L * amplitudeDensity prepared * Lᴴ) * R₀ᴴ := by
  let J := M * (W * G * Wᴴ)
  let idMat : Matrix (Word m × A) (Word m × A) ℂ := 1
  let ρ := amplitudeDensity prepared
  have hEach (p : Key m) : (if raw + p.1 ∈ accept raw then
      amplitudeDensity (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b)) else 0) =
      acceptingPhysicalRoundAt idMat (keepMeasuredWord J) accept raw p ρ := by
    rw [acceptingPhysicalRoundAt_keepMeasuredWord]
    by_cases h : raw + p.1 ∈ accept raw
    · rw [if_pos h, if_pos h]
      have he := carriedOperator_transport W hW G M (seed p)
      have hAmplitude : (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b)) =
          PauliBinary.sign (phase p) • (retainedPaddedBranch J (raw + p.1) p *ᵥ prepared) := by
        rw [← he, hPrep p, Matrix.mulVec_smul]
        exact congrArg (PauliBinary.sign (phase p) • ·)
          (rawWord_mulVec_retainedPaddedBranch J p raw prepared)
      rw [hAmplitude, amplitudeDensity_sign, cutAmplitudeDensity_mulVec]
      simp only [idMat, Matrix.mul_one, ρ]
    · simp only [if_neg h]
  calc
    _ = acceptingPhysicalRound idMat (keepMeasuredWord J) accept raw ρ := by
      rw [acceptingPhysicalRound_average]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hEach]
    _ = acceptingTwirlRound idMat (keepMeasuredWord J) accept raw ρ := by
      rw [acceptingPhysicalRound_eq_twirl]
    _ = _ := by
      simpa only [idMat, Matrix.mul_one] using
        acceptingTwirlRound_sharedResidual idMat (keepMeasuredWord J) accept raw ρ

end QSampVerif.CCZInjection
