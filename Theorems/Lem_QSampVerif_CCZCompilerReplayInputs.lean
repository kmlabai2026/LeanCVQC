import Theorems.Lem_QSampVerif_CCZUseChronologicalPads

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation TrapCode
open scoped Matrix Classical
private abbrev WordPad (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

/-- Keep the live and discarded keys in the initialization of the original
physical branch until all measured keys have been averaged. This permits the
initial encoded state and auxiliary preparation to depend on the two retained
key tables, with no independence requirement on the input quantum registers. -/
theorem averagedOriginalPads_replayEncoded_inputs {Orig Live Discard : Type*}
    [Fintype Orig] [Fintype Live] [Fintype Discard]
    {V A R L : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (m : ℕ → ℕ) (n : ℕ) (E : Orig ≃ Live × (∀ i : Fin n, WordPad (m i)) × Discard)
    (round : Live → Discard → ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (encode : Live → Discard → ∀ i, L i →ₗ[ℂ] Matrix (V i) (V i) ℂ)
    (weight : Live → Discard → ℕ → ℂ)
    (hCut : ∀ live discarded i ρ,
      let a := round live discarded i
      acceptingTwirlRound a.prepare a.attack a.accept a.raw (encode live discarded i ρ) =
        weight live discarded i • encode live discarded (i + 1) (ideal i ρ))
    (ρ : L 0) :
    (Fintype.card Orig : ℂ)⁻¹ • (∑ o, let p := E o
      followUsePathAt (fun i k =>
        let a := round p.1 p.2.2 i
        acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p.2.1
          (encode p.1 p.2.2 0 ρ)) =
      ((Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
        (∑ live, ∑ discarded, (∏ i ∈ Finset.range n, weight live discarded i) •
          encode live discarded n (followUsePath ideal n ρ)) := by
  let P := ∀ i : Fin n, WordPad (m i)
  let F (l : Live) (d : Discard) (p : P) := followUsePathAt (fun i k =>
    let a := round l d i
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p (encode l d 0 ρ)
  let b := (Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹
  let z := ∏ i ∈ Finset.range n, (Fintype.card (WordPad (m i)) : ℂ)⁻¹
  have hSize : (Fintype.card P : ℂ)⁻¹ = z := by
    unfold P z
    rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    exact Fin.prod_univ_eq_prod_range (fun i => (Fintype.card (WordPad (m i)) : ℂ)⁻¹) n
  have hOrig : (Fintype.card Orig : ℂ)⁻¹ = b * z := by
    rw [Fintype.card_congr E]
    simp only [b, ← hSize, Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
    ring
  change (Fintype.card Orig : ℂ)⁻¹ • (∑ o, F (E o).1 (E o).2.2 (E o).2.1) = _
  rw [Equiv.sum_comp E (fun p => F p.1 p.2.2 p.2.1), hOrig]
  simp only [Fintype.sum_prod_type]
  have hComm : (∑ l : Live, ∑ p : P, ∑ d : Discard, F l d p) =
      ∑ l : Live, ∑ d : Discard, ∑ p : P, F l d p :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hComm, ← smul_smul]
  apply congrArg (b • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  let actual i :=
    let a := round l d i
    acceptingTwirlRound a.prepare a.attack a.accept a.raw
  have hValue := DFunLike.congr_fun (freshUsePath_eq_twirl m (round l d) n) (encode l d 0 ρ)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply] at hValue
  exact hValue.trans (followUsePath_encode actual ideal (encode l d) (weight l d) (hCut l d) n ρ)

/-- Linear-map form of the live-key-dependent replay equation. -/
theorem averagedOriginalPads_replayEncoded_inputs_linear {Orig Live Discard : Type*}
    [Fintype Orig] [Fintype Live] [Fintype Discard]
    {V A R L : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (m : ℕ → ℕ) (n : ℕ) (E : Orig ≃ Live × (∀ i : Fin n, WordPad (m i)) × Discard)
    (round : Live → Discard → ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (encode : Live → Discard → ∀ i, L i →ₗ[ℂ] Matrix (V i) (V i) ℂ)
    (weight : Live → Discard → ℕ → ℂ)
    (hCut : ∀ live discarded i ρ,
      let a := round live discarded i
      acceptingTwirlRound a.prepare a.attack a.accept a.raw (encode live discarded i ρ) =
        weight live discarded i • encode live discarded (i + 1) (ideal i ρ)) :
    (Fintype.card Orig : ℂ)⁻¹ • (∑ o, let p := E o
      (followUsePathAt (fun i k =>
        let a := round p.1 p.2.2 i
        acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p.2.1).comp
          (encode p.1 p.2.2 0)) =
      ((Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
        (∑ live, ∑ discarded, (∏ i ∈ Finset.range n, weight live discarded i) •
          (encode live discarded n).comp (followUsePath ideal n)) := by
  apply LinearMap.ext
  intro ρ
  simpa only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply] using
    averagedOriginalPads_replayEncoded_inputs m n E round ideal encode weight hCut ρ

/-- The original joint key average for the full 826-read layer, permitting
live output pads and discarded endpoint pads to affect the initial state. -/
theorem originalUseLayerPads_replayEncoded_inputs {v : ℕ} {V A R L : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    [∀ i, AddCommMonoid (L i)] [∀ i, Module ℂ (L i)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (round : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) →
       ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (3 * 7 ^ v))
    (ideal : ∀ i, L i →ₗ[ℂ] L (i + 1))
    (encode : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) →
      ∀ i, L i →ₗ[ℂ] Matrix (V i) (V i) ℂ)
    (weight : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) → ℕ → ℂ)
    (hCut : ∀ live discarded i ρ,
      let a := round live discarded i
      acceptingTwirlRound a.prepare a.attack a.accept a.raw (encode live discarded i ρ) =
        weight live discarded i • encode live discarded (i + 1) (ideal i ρ)) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let p := originalUseTwirlPadEquiv split tr π h c t o
        (followUsePathAt (fun i k =>
          let a := round p.1 p.2.2 i
          acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) (14 * 59) p.2.1).comp
            (encode p.1 p.2.2 0)) =
      ((Fintype.card (Fin 14 → Fin 3 → Report v × Report v) : ℂ)⁻¹ *
        (Fintype.card (Fin 14 → UseDiscardedPads (Report v × Report v)) : ℂ)⁻¹) •
        (∑ live, ∑ discarded,
          (∏ i ∈ Finset.range (14 * 59), weight live discarded i) •
            (encode live discarded (14 * 59)).comp (followUsePath ideal (14 * 59))) :=
  averagedOriginalPads_replayEncoded_inputs_linear (fun _ => 3 * 7 ^ v) (14 * 59)
    (originalUseTwirlPadEquiv split tr π h c t) round ideal encode weight hCut

end QSampVerif.CCZInjection
