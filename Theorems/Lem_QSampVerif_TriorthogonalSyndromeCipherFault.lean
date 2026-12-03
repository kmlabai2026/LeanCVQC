import Theorems.Lem_QSampVerif_TriorthogonalSyndromeWord
import Theorems.Lem_QSampVerif_TriorthogonalPauliExpansion

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1100000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode
open scoped Matrix Classical

private abbrev Data (v : ℕ) := Fin 3 → Fin 14 → Report v
private abbrev X (v : ℕ) := Fin 3 → Fin 3 → Report v
private abbrev Z (v : ℕ) := Fin 3 → Fin 9 → Report v

private def selectedAdd {v : ℕ} (bad : Fin 14) (a : CoordinateTriple v) (p : Data v) : Data v :=
  fun j i => p j i + if i = bad then a j else 0

private theorem pack_data {v : ℕ} (p : Data v) (x : X v) (z : Z v) (r : Fin 3) (i : Fin 14) :
    syndromePacketWord p x z (syndromeDataSite r i) = p r i := by
  funext u
  simp [syndromePacketWord,syndromeDataSite,syndromeBinaryWord]

private theorem pack_x {v : ℕ} (p : Data v) (x : X v) (z : Z v) (r c : Fin 3) :
    syndromePacketWord p x z (syndromeXSite r c) = x r c := by
  funext u
  simp [syndromePacketWord,syndromeXSite,syndromeBinaryWord]

private theorem pack_z {v : ℕ} (p : Data v) (x : X v) (z : Z v) (r : Fin 3) (c : Fin 9) :
    syndromePacketWord p x z (syndromeZSite r c) = z r c := by
  funext u
  simp [syndromePacketWord,syndromeZSite,syndromeBinaryWord]

/-- Apply the selected-coordinate Pauli to the actual 78-wire ciphertext
before the syndrome CNOTs, retaining the rest of the amplitude. -/
noncomputable def syndromeCipherDataFault {Ref : Type*} {v : ℕ} (bad : Fin 14)
    (P : CoordinateFrame v) (φ : RegisterBasis v 78 → Ref → ℂ) : RegisterBasis v 78 → Ref → ℂ :=
  fun a r =>
    let p : Data v := fun row col => a (syndromeDataSite row col)
    let x : X v := fun row c => a (syndromeXSite row c)
    let z : Z v := fun row c => a (syndromeZSite row c)
    (∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j bad + P.1 j))) * φ (syndromePacketWord (selectedAdd bad P.1 p) x z) r

private theorem phase_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ j ∈ s, f j) = ∏ j ∈ s, sign (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert a s hs ih => rw [Finset.sum_insert hs,Finset.prod_insert hs,sign_add,ih]

private theorem xPairing {v : ℕ} (bad : Fin 14) (p : Report v) (x : Fin 3 → Report v) :
    p ⬝ᵥ (fun u => xCheckShift (fun c => x c u) bad) = ∑ c, xCheckFlip bad p c ⬝ᵥ x c := by
  simp only [xCheckShift,xCheckFlip,gatherMasks_single,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem selectedAdd_phase {v : ℕ} (bad : Fin 14) (P : CoordinateFrame v) (p : Data v) (x : X v) :
    let px (r : Fin 3) (i : Fin 14) (u : Positions v) := p r i u + xCheckShift (fun c => x r c u) i
    (∏ j : Fin 3, sign (P.2 j ⬝ᵥ (px j bad + P.1 j))) =
      (∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j bad + P.1 j))) *
        ∏ j : Fin 3, ∏ c : Fin 3, sign (xCheckFlip bad (P.2 j) c ⬝ᵥ x j c) := by
  dsimp only
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have h : (fun u => p j bad u + xCheckShift (fun c => x j c u) bad) + P.1 j =
      (p j bad + P.1 j) + fun u => xCheckShift (fun c => x j c u) bad := by
    funext u
    change p j bad u + xCheckShift (fun c => x j c u) bad + P.1 j u =
      p j bad u + P.1 j u + xCheckShift (fun c => x j c u) bad
    exact add_right_comm _ _ _
  rw [h,dotProduct_add,xPairing bad (P.2 j) (x j),sign_add,phase_sum]

private theorem selectedAdd_preimage {v : ℕ} (bad : Fin 14) (a : CoordinateTriple v)
    (p : Data v) (x : X v) :
    selectedAdd bad a (fun j i u => p j i u + xCheckShift (fun c => x j c u) i) =
      (fun j i u => selectedAdd bad a p j i u + xCheckShift (fun c => x j c u) i) := by
  funext j i u
  unfold selectedAdd
  simp only [Pi.add_apply]
  ac_rfl

private theorem zReport_cancel {v : ℕ} (bad : Fin 14) (a : CoordinateTriple v) (p : Data v) (z : Z v) :
    (fun j c u => z j c u + zCheckSyndrome (fun i => p j i u) c) =
      fun j c u => (z j c + zCheckFlip bad (a j) c) u + zCheckSyndrome (fun i => selectedAdd bad a p j i u) c := by
  funext j c u
  have he : (fun i => selectedAdd bad a p j i u) = (fun i => p j i u) + Pi.single bad (a j u) := by
    funext i
    by_cases hi : i = bad <;> simp [selectedAdd,hi]
  rw [he]
  unfold zCheckSyndrome
  rw [dotProduct_add]
  have h := (singleCoordinateSyndrome bad (a j u) 0).1 c
  unfold zCheckSyndrome at h
  rw [h]
  simp only [zCheckFlip,gatherMasks_single,Pi.add_apply]
  change z j c u + _ = (z j c u + zCheck c bad * a j u) + (_ + zCheck c bad * a j u)
  have hh (t : ZMod 2) : t+t = 0 := by decide +revert
  rw [show ∀ l s t : ZMod 2, (l+s)+(t+s) = l+t+(s+s) from fun _ _ _ => by ac_rfl,hh,add_zero]

/-- Literal physical syndrome covariance. Only the flagged data triple
changes. Its X components propagate to the incident Z packets and its Z
components to phases on the incident X packets, at each physical site. -/
theorem runSyndromeCipher_localPauli {Ref : Type*} {v : ℕ} (bad : Fin 14)
    (P : CoordinateFrame v) (φ : RegisterBasis v 78 → Ref → ℂ)
    (p : Data v) (x : X v) (z : Z v) (r : Ref) :
    runSyndromeCipher (syndromeCipherDataFault bad P φ) (syndromePacketWord p x z) r =
      (∏ j : Fin 3, sign (P.2 j ⬝ᵥ (p j bad + P.1 j))) *
        (∏ j : Fin 3, ∏ c : Fin 3, sign (xCheckFlip bad (P.2 j) c ⬝ᵥ x j c)) *
        runSyndromeCipher φ (syndromePacketWord (selectedAdd bad P.1 p) x
          (fun j c => z j c + zCheckFlip bad (P.1 j) c)) r := by
  rw [runSyndromeCipher_packet_pullback,runSyndromeCipher_packet_pullback]
  unfold syndromeCipherDataFault
  simp only [pack_data,pack_x,pack_z]
  rw [selectedAdd_preimage,selectedAdd_phase,zReport_cancel]

end QSampVerif.TriorthogonalCCZ
