import Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAxisAverage
import Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceReticket

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 11700

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4

/-- The exact independent first-axis replacement in the original setup
is the same reticketing that the physical graph witness reads. The
keep/test fields, tag axes, ciphertext coins and complementary
first-axis tape are shared at the actual attempt clocks. -/
theorem nativeSourceSetupComputation_graphReticket {S : QFHEScheme} {κ L bits N m : ℕ}
    (e : Fin m ↪ Fin N) (site : Fin m ↪ ℕ) (hSite : ∀ j, site j = (e j).val)
    (bg : Fin N → Qubits bits × Qubits (bits+120)) (tags : Fin N → Fin 8 → Axis)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (base : Fin m → Qubits 2)
    (outside : {j : Fin N // j ∉ Set.range e} → Qubits 2) (tickets : Fin m → Ticket) :
    let E := nativeSourceComputationTicketSplit e
    let coins (active : Fin m → Qubits 2) := rspSourceSectionCoins
      (nativeSourceSetupFromTagAxes bits N (fun j => (bg j,E.symm (active,outside) j)) tags) cipher
    coins (fun j => (tickets j).1.1) = originalGraphReticketCoins site tickets (coins base) := by
  intro E coins
  let fresh (j : Fin m) := (tickets j).1.1
  have hAt (active : Fin m → Qubits 2) (j : Fin m) : E.symm (active,outside) (e j) = active j := by
    rw [← nativeSourceComputationTicketSplit_at e (E.symm (active,outside)) j,show nativeSourceComputationTicketSplit e = E from rfl,
      E.apply_symm_apply]
  have hOff (active : Fin m → Qubits 2) (j : {i : Fin N // i ∉ Set.range e}) :
      E.symm (active,outside) j.val = outside j := by
    rw [← nativeSourceComputationTicketSplit_outside e (E.symm (active,outside)) j,show nativeSourceComputationTicketSplit e = E from rfl,
      E.apply_symm_apply]
  funext i
  by_cases hi : i ∈ Set.range site
  · obtain ⟨j,rfl⟩ := hi
    have hFresh : Function.extend site fresh (fun a => (coins base a).equatorial) (site j) = fresh j :=
      site.injective.extend_apply fresh _ j
    unfold originalGraphReticketCoins
    change coins fresh (site j) = {coins base (site j) with equatorial :=
      (Function.extend site fresh (fun a => (coins base a).equatorial) (site j))}
    rw [hFresh,hSite]
    unfold coins
    rw [rspSourceSectionCoins_fin,rspSourceSectionCoins_fin]
    simp only [nativeSourceSetupFromTagAxes,hAt]
    rfl
  · have hCoin : coins fresh i = coins base i := by
      by_cases hb : i < N
      · let j : Fin N := ⟨i,hb⟩
        have hOut : j ∉ Set.range e := by
          rintro ⟨k,hk⟩
          exact hi ⟨k,(hSite k).trans (congrArg Fin.val hk)⟩
        change coins fresh j.val = coins base j.val
        unfold coins
        rw [rspSourceSectionCoins_fin,rspSourceSectionCoins_fin]
        have h := (hOff fresh ⟨j,hOut⟩).trans (hOff base ⟨j,hOut⟩).symm
        simp only [nativeSourceSetupFromTagAxes,h]
      · unfold coins rspSourceSectionCoins
        simp only [dif_neg hb]
    unfold originalGraphReticketCoins
    rw [Function.extend_apply' _ _ _ hi,hCoin]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
