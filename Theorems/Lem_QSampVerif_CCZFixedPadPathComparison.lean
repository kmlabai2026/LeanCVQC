import Theorems.Lem_QSampVerif_CCZDeferredPhysicalPath
import Mathlib.LinearAlgebra.Matrix.ToLin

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

end QSampVerif.CCZInjection
