import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationTickets

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

noncomputable section

private abbrev KeepTest (bits : ℕ) := Qubits bits × Qubits (bits+120)

/-- The actual graph prefix takes its first-axis coins from the original
retained attempt times, including marked positions in that prefix. -/
def nativeSourceOriginalGraphAxisClock (pick : ℕ → Bool) (K N m : ℕ) :
    Fin (min m (rspSourceKeepWindows pick K N).before.length) ↪ Fin N :=
  (Fin.castLEEmb (Nat.min_le_right _ _)).trans (nativeSourceRetainedAttemptEmbedding pick K N)

theorem nativeSourceOriginalGraphAxisClock_attempt (pick : ℕ → Bool) (K N m : ℕ)
    (i : Fin (min m (rspSourceKeepWindows pick K N).before.length)) :
    (nativeSourceOriginalGraphAxisClock pick K N m i).val =
      ((rspSourceKeepWindows pick K N).before.get (i.castLE (Nat.min_le_right _ _))).2 := rfl

/-- Average the original setup by first fixing the keep/test field,
then averaging the independently sampled graph first-axis field and
its exact complement at those original retained attempt times. -/
theorem nativeSourceSetupComputation_originalGraphAverage {S : QFHEScheme} {κ L bits N : ℕ}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (calibration defect m : ℕ) (modes : List RSPComputationMode)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (tags : Fin N → Fin 8 → Axis)
    (read : (Fin N → NativeSourceSetupWithoutTags bits) → Y) :
    let B := Fin N → KeepTest bits
    let pick (bg : B) := rspIndexedChoice calibration modes.length defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes bits N (fun i => (bg i,fun _ => false)) tags) cipher)
    let I (bg : B) := Fin (min m (rspSourceKeepWindows (pick bg) modes.length N).before.length)
    let e (bg : B) := nativeSourceOriginalGraphAxisClock (pick bg) modes.length N m
    let Other (bg : B) := {j : Fin N // j ∉ Set.range (e bg)}
    (Fintype.card (Fin N → NativeSourceSetupWithoutTags bits) : ℂ)⁻¹ • ∑ tape, read tape =
      (Fintype.card B : ℂ)⁻¹ • ∑ bg : B,
        (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ • ∑ active : I bg → Qubits 2,
          (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ • ∑ other : Other bg → Qubits 2,
            read (fun i => (bg i,(nativeSourceComputationTicketSplit (e bg)).symm (active,other) i)) := by
  intro B pick I e Other
  let Setup := Fin N → NativeSourceSetupWithoutTags bits
  let Ax := Fin N → Qubits 2
  let split : Setup ≃ B × Ax := Equiv.arrowProdEquivProdArrow _ _ _
  have hCard : Fintype.card Setup = Fintype.card B * Fintype.card Ax := by
    rw [Fintype.card_congr split, Fintype.card_prod]
  let value (bg : B) (a : I bg → Qubits 2) (b : Other bg → Qubits 2) :=
    read (fun i => (bg i,(nativeSourceComputationTicketSplit (e bg)).symm (a,b) i))
  have hSplit : (∑ tape : Setup, read tape) = ∑ bg : B, ∑ a, ∑ b, value bg a b := by
    refine (nativeSourceSetupComputation_sum e read).trans (Finset.sum_congr rfl fun bg _ => ?_)
    exact Finset.sum_congr (by ext a; simp) (fun _ _ => rfl)
  have hEach (bg : B) : Fintype.card Ax = Fintype.card (I bg → Qubits 2) * Fintype.card (Other bg → Qubits 2) := by
    rw [Fintype.card_congr (nativeSourceComputationTicketSplit (e bg)),Fintype.card_prod]
  let cB := (Fintype.card B : ℂ)⁻¹
  let cA := (Fintype.card Ax : ℂ)⁻¹
  have hScale : (Fintype.card Setup : ℂ)⁻¹ = cB*cA := by
    rw [hCard,Nat.cast_mul,mul_inv_rev,mul_comm]
  change (Fintype.card Setup : ℂ)⁻¹ • (∑ tape : Setup, read tape) = cB • ∑ bg : B,
    (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ • ∑ a : I bg → Qubits 2,
      (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ • ∑ b : Other bg → Qubits 2, value bg a b
  rw [hSplit,hScale,← smul_smul,Finset.smul_sum]
  refine congrArg (cB • ·) (Finset.sum_congr rfl fun bg _ => ?_)
  have hScaleBg : cA = (Fintype.card (I bg → Qubits 2) : ℂ)⁻¹ * (Fintype.card (Other bg → Qubits 2) : ℂ)⁻¹ := by
    unfold cA
    rw [hEach bg,Nat.cast_mul,mul_inv_rev,mul_comm]
  rw [hScaleBg,← smul_smul,Finset.smul_sum]

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
