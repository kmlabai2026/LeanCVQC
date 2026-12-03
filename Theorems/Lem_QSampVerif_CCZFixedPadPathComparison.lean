import Theorems.Lem_QSampVerif_CCZDeferredPhysicalPath
import Mathlib.LinearAlgebra.Matrix.ToLin
import Theorems.Lem_QSampVerif_CCZCompilerReplayInputs

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation
open scoped Matrix Classical

universe u

private abbrev ReadWord (m : ℕ) := Fin m → ZMod 2
private abbrev ReadMasks (m : ℕ) := ReadWord m × ReadWord m

/-- On a successful fixed raw view, the pad-indexed density path used by the
original chronological twirl equals the corresponding amplitude path on all
live registers. Each cut selects its unique accepted unpadded word. -/
theorem followUsePathAt_eq_physicalKraus {V A : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (ReadWord (m i)) (m i))
    (M : ∀ i, Matrix (ReadWord (m i) × V (i + 1)) (ReadWord (m i) × A i) ℂ)
    (hAttack : ∀ i, (round i).attack = keepMeasuredWord (M i))
    (n : ℕ) (p : ∀ i : Fin n, ReadMasks (m i)) (ρ : Matrix (V 0) (V 0) ℂ)
    (hAccept : ∀ i : Fin n, (round i).raw + (p i).1 ∈ (round i).accept (round i).raw) :
    let K : Matrix (V n) (V 0) ℂ := LinearMap.toMatrix' (followUsePathAt (V := fun i => V i → ℂ) (fun i k =>
      (selectedPhysicalReadKraus (round i) k ((round i).raw + k.1)).mulVecLin) n p)
    followUsePathAt (fun i k => let a := round i
      acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p ρ = K * ρ * Kᴴ := by
  dsimp only
  induction n with
  | zero => simp [followUsePathAt]
  | succ n ih =>
    let a := round n
    let k : ReadMasks (m n) := p (Fin.last n)
    let P := selectedPhysicalReadKraus a k (a.raw + k.1)
    let T : Matrix (V n) (V 0) ℂ := LinearMap.toMatrix' (followUsePathAt (V := fun i => V i → ℂ) (fun i k =>
      (selectedPhysicalReadKraus (round i) k ((round i).raw + k.1)).mulVecLin) n (fun i => p i.castSucc))
    let σ := followUsePathAt (fun i k => let a := round i
      acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n (fun i => p i.castSucc) ρ
    have hNow : a.raw + k.1 ∈ a.accept a.raw := hAccept (Fin.last n)
    simp only [followUsePathAt, LinearMap.comp_apply, LinearMap.toMatrix'_comp]
    rw [show (selectedPhysicalReadKraus a k (a.raw + k.1)).mulVecLin = Matrix.toLin' P by rfl,
      LinearMap.toMatrix'_toLin']
    change acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k σ = (P * T) * ρ * (P * T)ᴴ
    rw [acceptingPhysicalRoundAt_selectedKraus a (M n) (hAttack n), if_pos hNow]
    have hσ : σ = T * ρ * Tᴴ := ih (fun i => p i.castSucc) (fun i => hAccept i.castSucc)
    rw [hσ]
    simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A raw trajectory with any failed strict check has zero accepted
contribution, including its full private quantum reference. -/
theorem followUsePathAt_eq_zero_on_reject {V A : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (ReadWord (m i)) (m i))
    (M : ∀ i, Matrix (ReadWord (m i) × V (i + 1)) (ReadWord (m i) × A i) ℂ)
    (hAttack : ∀ i, (round i).attack = keepMeasuredWord (M i))
    (n : ℕ) (p : ∀ i : Fin n, ReadMasks (m i)) (ρ : Matrix (V 0) (V 0) ℂ)
    (hReject : ¬ ∀ i : Fin n, (round i).raw + (p i).1 ∈ (round i).accept (round i).raw) :
    followUsePathAt (fun i k => let a := round i
      acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p ρ = 0 := by
  induction n with
  | zero => exact (hReject (fun i => i.elim0)).elim
  | succ n ih =>
    let Accept (i : Fin (n + 1)) := (round i).raw + (p i).1 ∈ (round i).accept (round i).raw
    by_cases hNow : Accept (Fin.last n)
    · have hPrev : ¬ ∀ i : Fin n, Accept i.castSucc := by
        intro h
        apply hReject
        intro i
        exact Fin.lastCases (motive := Accept) hNow h i
      rw [followUsePathAt, LinearMap.comp_apply, ih (fun i => p i.castSucc) hPrev, map_zero]
    · let a := round n
      let k : ReadMasks (m n) := p (Fin.last n)
      have hBad : a.raw + k.1 ∉ a.accept a.raw := hNow
      rw [followUsePathAt, LinearMap.comp_apply,
        acceptingPhysicalRoundAt_selectedKraus a (M n) (hAttack n), if_neg hBad]

/-- The selected physical amplitude map of a fixed original-key branch. -/
noncomputable def fixedPadUseKraus {V A : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (ReadWord (m i)) (m i))
    (n : ℕ) (p : ∀ i : Fin n, ReadMasks (m i)) : Matrix (V n) (V 0) ℂ :=
  LinearMap.toMatrix' (followUsePathAt (fun i k =>
    (selectedPhysicalReadKraus (round i) k ((round i).raw + k.1)).mulVecLin) n p)

/-- Exact chronological replay with the original pads sampled once. Strict
verifier checks select the physical Kraus product of an actual raw view.
Initial ciphertext preparation may depend on the live and discarded keys. -/
theorem averagedOriginalPads_eq_twirledKraus {Orig Live Discard : Type*}
    [Fintype Orig] [Fintype Live] [Fintype Discard] {V A : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (n : ℕ) (E : Orig ≃ Live × (∀ i : Fin n, ReadMasks (m i)) × Discard)
    (round : Live → Discard → ∀ i,
      UseFreshRound (V i) (A i) (V (i+1)) (ReadWord (m i)) (m i))
    (M : Live → Discard → ∀ i,
      Matrix (ReadWord (m i) × V (i+1)) (ReadWord (m i) × A i) ℂ)
    (hAttack : ∀ l d i, (round l d i).attack = keepMeasuredWord (M l d i))
    (ρ : Live → Discard → Matrix (V 0) (V 0) ℂ) :
    (Fintype.card Orig : ℂ)⁻¹ •
      (∑ o, let p := E o
        let r := round p.1 p.2.2
        if ∀ i : Fin n, (r i).raw + (p.2.1 i).1 ∈ (r i).accept (r i).raw then
          let K := fixedPadUseKraus m r n p.2.1
          K * ρ p.1 p.2.2 * Kᴴ
        else 0) =
      ((Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
        (∑ l, ∑ d, followUsePath (fun i => let a := round l d i
          acceptingTwirlRound a.prepare a.attack a.accept a.raw) n (ρ l d)) := by
  let L (i : ℕ) := Live → Discard → Matrix (V i) (V i) ℂ
  let eval (l : Live) (d : Discard) (i : ℕ) : L i →ₗ[ℂ] Matrix (V i) (V i) ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Discard => Matrix (V i) (V i) ℂ) d).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : Live => Discard → Matrix (V i) (V i) ℂ) l)
  let actual (l : Live) (d : Discard) (i : ℕ) :=
    let a := round l d i
    acceptingTwirlRound a.prepare a.attack a.accept a.raw
  let all (i : ℕ) : L i →ₗ[ℂ] L (i+1) := LinearMap.pi fun l =>
    LinearMap.pi fun d => (actual l d i).comp (eval l d i)
  have hCut (l : Live) (d : Discard) (i : ℕ) (ω : L i) :
      actual l d i (eval l d i ω) = (1 : ℂ) • eval l d (i+1) (all i ω) := by
    rw [one_smul]
    rfl
  have hEval (l : Live) (d : Discard) (h : ℕ) :
      eval l d h (followUsePath all h ρ) = followUsePath (actual l d) h (ρ l d) := by
    induction h with
    | zero => rfl
    | succ h ih =>
      change actual l d h (eval l d h (followUsePath all h ρ)) =
        actual l d h (followUsePath (actual l d) h (ρ l d))
      rw [ih]
  have hAvg := DFunLike.congr_fun
    (averagedOriginalPads_replayEncoded_inputs_linear m n E round all eval (fun _ _ _ => 1) hCut) ρ
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    Finset.prod_const_one, one_smul, hEval] at hAvg
  refine Eq.trans ?_ hAvg
  apply congrArg ((Fintype.card Orig : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro o _
  let p := E o
  let r := round p.1 p.2.2
  by_cases h : ∀ i : Fin n, (r i).raw + (p.2.1 i).1 ∈ (r i).accept (r i).raw
  · rw [if_pos h]
    exact (followUsePathAt_eq_physicalKraus m r (M p.1 p.2.2) (hAttack p.1 p.2.2) n p.2.1 (ρ p.1 p.2.2) h).symm
  · rw [if_neg h]
    exact (followUsePathAt_eq_zero_on_reject m r (M p.1 p.2.2) (hAttack p.1 p.2.2) n p.2.1 (ρ p.1 p.2.2) h).symm

end QSampVerif.CCZInjection
