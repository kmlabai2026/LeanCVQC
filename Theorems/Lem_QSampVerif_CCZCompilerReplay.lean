import Theorems.Lem_QSampVerif_CCZUseChronologicalPads

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation TrapCode
open scoped Matrix Classical

private theorem followUsePath_comp_encode {P L : ℕ → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module ℂ (P i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (actual : ∀ i, P i →ₗ[ℂ] P (i + 1)) (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (encode : ∀ i, L i →ₗ[ℂ] P i) (w : ℕ → ℂ)
    (h : ∀ i ρ, actual i (encode i ρ) = w i • encode (i + 1) (ideal i ρ))
    (init : L 0 →ₗ[ℂ] P 0) (hInit : encode 0 = init) (n : ℕ) :
    (followUsePath actual n).comp init =
      (∏ i ∈ Finset.range n, w i) • (encode n).comp (followUsePath ideal n) := by
  rw [← hInit]
  ext ρ
  exact followUsePath_encode actual ideal encode w h n ρ

/-- Average the original coherent read keys on a fixed raw-report trajectory,
then compose the encrypted cut equations in their chronological order. -/
theorem averagedOriginalPads_replayEncoded {Orig Live Discard : Type*}
    [Fintype Orig] [Fintype Live] [Fintype Discard]
    {V A R L : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (m : ℕ → ℕ) (n : ℕ) (E : Orig ≃ Live × (∀ i : Fin n, ((Fin (m i) → ZMod 2) × (Fin (m i) → ZMod 2))) × Discard)
    (round : Live → Discard → ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (init : L 0 →ₗ[ℂ] Matrix (V 0) (V 0) ℂ)
    (encode : Live → Discard → ∀ i, L i →ₗ[ℂ] Matrix (V i) (V i) ℂ)
    (weight : Live → Discard → ℕ → ℂ)
    (hInit : ∀ live discarded, encode live discarded 0 = init)
    (hCut : ∀ live discarded i ρ,
      let a := round live discarded i
      acceptingTwirlRound a.prepare a.attack a.accept a.raw (encode live discarded i ρ) =
        weight live discarded i • encode live discarded (i + 1) (ideal i ρ)) :
    (((Fintype.card Orig : ℂ)⁻¹ • (∑ o, let p := E o
      followUsePathAt (fun i k =>
        let a := round p.1 p.2.2 i
        acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p.2.1)) :
          Matrix (V 0) (V 0) ℂ →ₗ[ℂ] Matrix (V n) (V n) ℂ).comp init =
      ((Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
        (∑ live, ∑ discarded, (∏ i ∈ Finset.range n, weight live discarded i) •
          (encode live discarded n).comp (followUsePath ideal n)) := by
  rw [averagedOriginalPads_eq_twirl m n E round]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro live _
  apply Finset.sum_congr rfl
  intro discarded _
  let actual i :=
    let a := round live discarded i
    acceptingTwirlRound a.prepare a.attack a.accept a.raw
  have hPath := followUsePath_comp_encode actual ideal (encode live discarded)
    (weight live discarded) (hCut live discarded) init (hInit live discarded) n
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using
    (DFunLike.congr_fun hPath ρ)

/-- Compose the physical 826-read original-pad average with per-round encrypted
instrument equations, at fixed raw reports. The logical state and its live
encryption can change type between reads. The hypothesis at each cut allows an
arbitrary, jointly held reference and a retained ciphertext residual. -/
theorem originalUseLayerPads_replayEncoded {v : ℕ} {V A R L : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (round : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) →
       ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (3 * 7 ^ v))
    (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (init : L 0 →ₗ[ℂ] Matrix (V 0) (V 0) ℂ)
    (encode : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) →
      ∀ i, L i →ₗ[ℂ] Matrix (V i) (V i) ℂ)
    (weight : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) → ℕ → ℂ)
    (hInit : ∀ live discarded, encode live discarded 0 = init)
    (hCut : ∀ live discarded i ρ,
      let a := round live discarded i
      acceptingTwirlRound a.prepare a.attack a.accept a.raw (encode live discarded i ρ) =
        weight live discarded i • encode live discarded (i + 1) (ideal i ρ)) :
    (((Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let p := originalUseTwirlPadEquiv split tr π h c t o
        followUsePathAt (fun i k =>
          let a := round p.1 p.2.2 i
          acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) (14 * 59) p.2.1)) :
        Matrix (V 0) (V 0) ℂ →ₗ[ℂ] Matrix (V (14 * 59)) (V (14 * 59)) ℂ).comp init =
      ((Fintype.card (Fin 14 → Fin 3 → Report v × Report v) : ℂ)⁻¹ *
        (Fintype.card (Fin 14 → UseDiscardedPads (Report v × Report v)) : ℂ)⁻¹) •
        (∑ live, ∑ discarded,
          (∏ i ∈ Finset.range (14 * 59), weight live discarded i) •
            (encode live discarded (14 * 59)).comp (followUsePath ideal (14 * 59))) :=
  averagedOriginalPads_replayEncoded (fun _ => 3 * 7 ^ v) (14 * 59)
    (originalUseTwirlPadEquiv split tr π h c t) round ideal init encode weight hInit hCut

end QSampVerif.CCZInjection
