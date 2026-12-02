import Theorems.Lem_QSampVerif_TriorthogonalOneBad

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode GardenHose
open scoped Matrix Classical

private theorem add_binary_cancel (x : ZMod 2) : x + x = 0 := by decide +revert

private theorem zIndex_after_physical_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw shift a : Report v) :
    rawZIndex π k (raw + shift) + a = rawZIndex π k raw + (a + shift ∘ π) := by
  funext i
  change raw (π i) + shift (π i) + k.x (π i) + a i = raw (π i) + k.x (π i) + (a i + shift (π i))
  abel

private theorem xIndex_after_physical_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw shift a : Report v) :
    rawXIndex π k (raw + shift) + a = rawXIndex π k raw + (a + shift ∘ π) := by
  funext i
  change raw (π i) + shift (π i) + k.z (π i) + a i = raw (π i) + k.z (π i) + (a i + shift (π i))
  abel

private theorem fourier_phaseShift {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (z : BinaryWord ι) (φ : BinaryWord ι → Ref → ℂ) (y : BinaryWord ι) (r : Ref) :
    fourier (frame (z, 0) φ) y r = fourier φ (y + z) r := by
  rw [fourier_frame]
  simp [frame]

/-- A compatible Z-syndrome branch has the same fine-grained encrypted ancilla amplitude
as the honest branch, times a phase depending only on the fixed syndrome-register Pauli,
the consumed key, and its raw report. The propagated data mask does not enter that phase. -/
theorem compatibleZReport_amplitude {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (a raw : Report v)
    (h : a + q.x ∘ π ∈ trapXSupport v)
    (ψ : Bool → Ref → ℂ) (r : Ref) :
    frame (q.z, q.x) (encrypt π k (frame (0, a) (encodeWithTraps v ψ))) raw r =
      sign ((q.z ⬝ᵥ (raw + q.x)) + (k.z ⬝ᵥ q.x)) *
        encrypt π k (encodeWithTraps v ψ) raw r := by
  have hStable := trapSupports_stabilize v (a + q.x ∘ π) 0 h (trapZSupport v).zero_mem ψ
  have ha (b : Report v) : encodeWithTraps v ψ (b + (a + q.x ∘ π)) r = encodeWithTraps v ψ b r := by
    have he := congrFun (congrFun hStable b) r
    simpa [frame] using he
  unfold frame encrypt
  simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
  rw [zIndex_after_physical_shift, ha]
  have hPhase : (k.z ⬝ᵥ (raw + q.x + k.x)) = (k.z ⬝ᵥ (raw + k.x)) + (k.z ⬝ᵥ q.x) := by
    rw [add_right_comm raw q.x k.x, dotProduct_add]
  rw [hPhase, sign_add, sign_add]
  ring

/-- A compatible X-syndrome branch obeys the same exact fine-grained statement, with
the measured phase error exchanged with the measured bit flip. -/
theorem compatibleXReport_amplitude {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (b raw : Report v)
    (h : b + q.z ∘ π ∈ trapZSupport v)
    (ψ : Bool → Ref → ℂ) (r : Ref) :
    fourier (frame (q.z, q.x) (encrypt π k (frame (b, 0) (encodeWithTraps v ψ)))) raw r =
      sign ((q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x)) *
        fourier (encrypt π k (encodeWithTraps v ψ)) raw r := by
  have hStable := trapSupports_stabilize v 0 (b + q.z ∘ π) (trapXSupport v).zero_mem h ψ
  have ha (y : Report v) :
      fourier (encodeWithTraps v ψ) (y + (b + q.z ∘ π)) r =
        fourier (encodeWithTraps v ψ) y r := by
    exact (fourier_phaseShift _ _ _ _).symm.trans (congrArg (fun φ => fourier φ y r) hStable)
  rw [fourier_frame]
  change sign (q.x ⬝ᵥ q.z) *
      (sign (q.x ⬝ᵥ (raw + q.z)) *
        fourier (encrypt π k (frame (b, 0) (encodeWithTraps v ψ))) (raw + q.z) r) = _
  rw [fourier_encrypt, fourier_phaseShift, xIndex_after_physical_shift, ha,
    fourier_encrypt π k (encodeWithTraps v ψ) raw r]
  have hPhase : (q.x ⬝ᵥ q.z) + (q.x ⬝ᵥ (raw + q.z)) + ((raw + q.z) ⬝ᵥ k.x) =
      (q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x) + (raw ⬝ᵥ k.x) := by
    rw [dotProduct_add, add_dotProduct]
    calc
      _ = ((q.x ⬝ᵥ q.z) + (q.x ⬝ᵥ q.z)) +
          ((q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x) + (raw ⬝ᵥ k.x)) := by abel
      _ = _ := by rw [add_binary_cancel, zero_add]
  rw [← mul_assoc, ← mul_assoc, ← sign_add, ← mul_assoc, ← sign_add, hPhase,
    sign_add, mul_assoc]

private noncomputable def ancillaZ (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1
private noncomputable def ancillaX (b : Bool) (_ : Unit) : ℂ := QAlgorithms.hadamard b false

private theorem encrypt_identity {Ref : Type*} (v : ℕ) (φ : Report v → Ref → ℂ) :
    encrypt (Equiv.refl (Positions v)) (⟨0, 0⟩ : Pad (Positions v)) φ = φ := by
  funext u r
  simp [encrypt, rawZIndex]

private theorem bareZero_supported (v : ℕ) (w : Report v)
    (h : encodeWithTraps v ancillaZ w () ≠ 0) : w ∈ trapXSupport v := by
  let p : Pad (Positions v) := ⟨0, 0⟩
  have h' : encrypt (Equiv.refl (Positions v)) p (encodeWithTraps v ancillaZ) w () ≠ 0 := by
    rw [encrypt_identity]
    exact h
  have hs := zeroAncillaReport v (Equiv.refl (Positions v)) p w h'
  have hm := (decodeRawZ_zero_iff v (Equiv.refl (Positions v)) p w).mp hs
  simpa [rawZIndex, p] using hm

private theorem barePlus_supported (v : ℕ) (w : Report v)
    (h : fourier (encodeWithTraps v ancillaX) w () ≠ 0) : w ∈ trapZSupport v := by
  let p : Pad (Positions v) := ⟨0, 0⟩
  have h' : fourier (encrypt (Equiv.refl (Positions v)) p (encodeWithTraps v ancillaX)) w () ≠ 0 := by
    rw [encrypt_identity]
    exact h
  have hs := plusAncillaReport v (Equiv.refl (Positions v)) p w h'
  have hm := (decodeRawX_zero_iff v (Equiv.refl (Positions v)) p w).mp hs
  simpa [rawXIndex, p] using hm

/-- At a raw report decoded as zero, an incompatible propagated X label gives zero
physical amplitude. Otherwise the fixed measured-register phase is all that remains. -/
theorem acceptedZSyndrome_amplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (a raw : Report v)
    (h : decodeRawZ (strictDecZ (Steane.checks v)) π k raw = some false) :
    frame (q.z, q.x) (encrypt π k (frame (0, a) (encodeWithTraps v ancillaZ))) raw () =
      if a + q.x ∘ π ∈ trapXSupport v then
        sign ((q.z ⬝ᵥ (raw + q.x)) + (k.z ⬝ᵥ q.x)) *
          encrypt π k (encodeWithTraps v ancillaZ) raw () else 0 := by
  by_cases hm : a + q.x ∘ π ∈ trapXSupport v
  · rw [if_pos hm]
    exact compatibleZReport_amplitude v π k q a raw hm ancillaZ ()
  · rw [if_neg hm]
    have hRaw := (decodeRawZ_zero_iff v π k raw).mp h
    have hZero : encodeWithTraps v ancillaZ (rawZIndex π k raw + (a + q.x ∘ π)) () = 0 := by
      by_contra! hn
      exact hm (supportShift_of_two_reports _ _ _ hRaw (bareZero_supported v _ hn))
    unfold frame encrypt
    simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
    rw [zIndex_after_physical_shift, hZero, mul_zero, mul_zero]

/-- For an accepted X report, the analogous support test eliminates an incompatible
propagated Z label, and the surviving report phase is independent of that data label. -/
theorem acceptedXSyndrome_amplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (b raw : Report v)
    (h : decodeRawX (strictDecX (Steane.checks v)) π k raw = some false) :
    fourier (frame (q.z, q.x) (encrypt π k (frame (b, 0) (encodeWithTraps v ancillaX)))) raw () =
      if b + q.z ∘ π ∈ trapZSupport v then
        sign ((q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x)) *
          fourier (encrypt π k (encodeWithTraps v ancillaX)) raw () else 0 := by
  by_cases hm : b + q.z ∘ π ∈ trapZSupport v
  · rw [if_pos hm]
    exact compatibleXReport_amplitude v π k q b raw hm ancillaX ()
  · rw [if_neg hm]
    have hRaw := (decodeRawX_zero_iff v π k raw).mp h
    have hZero : fourier (encodeWithTraps v ancillaX) (rawXIndex π k raw + (b + q.z ∘ π)) () = 0 := by
      by_contra! hn
      exact hm (supportShift_of_two_reports _ _ _ hRaw (barePlus_supported v _ hn))
    rw [fourier_frame]
    change sign (q.x ⬝ᵥ q.z) *
      (sign (q.x ⬝ᵥ (raw + q.z)) *
        fourier (encrypt π k (frame (b, 0) (encodeWithTraps v ancillaX))) (raw + q.z) ()) = _
    rw [fourier_encrypt, fourier_phaseShift, xIndex_after_physical_shift, hZero]
    simp

/-- The Z-check and X-check registers, grouped by outer block and check row. -/
abbrev SyndromeRegisters (A : Type*) :=
  (Fin 3 → Fin 9 → A) × (Fin 3 → Fin 3 → A)

/-- Express the outcome-flipping components of the fixed measured-register Pauli in the
plaintext coordinate system used in the selected-check reconstruction. -/
def unpermuteSyndromeFlips {v : ℕ} (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) : SyndromeFlips v :=
  (fun r c => (q.1 r c).x ∘ π, fun r c => (q.2 r c).z ∘ π)

/-- The strict trap and code decoders must report zero for all 36 syndrome registers. -/
def zeroSyndromeAccepted (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) : Prop :=
  (∀ j c, decodeRawZ (strictDecZ (Steane.checks v)) π (k.1 j c) (raw.1 j c) = some false) ∧
  (∀ j c, decodeRawX (strictDecX (Steane.checks v)) π (k.2 j c) (raw.2 j c) = some false)

/-- Post-extraction product of the actual syndrome ancilla amplitudes on a fixed raw report. -/
noncomputable def extractedSyndromeAmplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 9,
    frame ((q.1 j c).z, (q.1 j c).x)
      (encrypt π (k.1 j c) (frame (0, zCheckFlip i (P.1 j) c) (encodeWithTraps v ancillaZ)))
        (raw.1 j c) ()) *
  (∏ j : Fin 3, ∏ c : Fin 3,
    fourier (frame ((q.2 j c).z, (q.2 j c).x)
      (encrypt π (k.2 j c) (frame (xCheckFlip i (P.2 j) c, 0) (encodeWithTraps v ancillaX))))
        (raw.2 j c) ())

/-- Product of honest raw amplitudes and phases from the fixed measured-register Pauli.
These phases are independent of the coherent input component. -/
noncomputable def referenceSyndromeAmplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 9,
    sign (((q.1 j c).z ⬝ᵥ (raw.1 j c + (q.1 j c).x)) + ((k.1 j c).z ⬝ᵥ (q.1 j c).x)) *
      encrypt π (k.1 j c) (encodeWithTraps v ancillaZ) (raw.1 j c) ()) *
  (∏ j : Fin 3, ∏ c : Fin 3,
    sign (((q.2 j c).x ⬝ᵥ raw.2 j c) + ((q.2 j c).z ⬝ᵥ (k.2 j c).x)) *
      fourier (encrypt π (k.2 j c) (encodeWithTraps v ancillaX)) (raw.2 j c) ())

theorem extractedSyndromeAmplitude_accepted (v : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw) :
    extractedSyndromeAmplitude v π i P k q raw =
      if compatibleSyndromes i P (unpermuteSyndromeFlips π q)
      then referenceSyndromeAmplitude v π k q raw else 0 := by
  have hz (j : Fin 3) (c : Fin 9) :=
    acceptedZSyndrome_amplitude v π (k.1 j c) (q.1 j c) (zCheckFlip i (P.1 j) c) (raw.1 j c) (h.1 j c)
  have hx (j c : Fin 3) :=
    acceptedXSyndrome_amplitude v π (k.2 j c) (q.2 j c) (xCheckFlip i (P.2 j) c) (raw.2 j c) (h.2 j c)
  by_cases hp : compatibleSyndromes i P (unpermuteSyndromeFlips π q)
  · have hZ (j : Fin 3) (c : Fin 9) : zCheckFlip i (P.1 j) c + (q.1 j c).x ∘ π ∈ trapXSupport v :=
      hp.1 j c
    have hX (j c : Fin 3) : xCheckFlip i (P.2 j) c + (q.2 j c).z ∘ π ∈ trapZSupport v :=
      hp.2 j c
    simp only [extractedSyndromeAmplitude, hz, hx, hZ, hX, hp, if_true, referenceSyndromeAmplitude]
  · rw [if_neg hp]
    unfold compatibleSyndromes unpermuteSyndromeFlips at hp
    dsimp only at hp
    rw [not_and_or] at hp
    push Not at hp
    rcases hp with ⟨j, c, hn⟩ | ⟨j, c, hn⟩
    · unfold extractedSyndromeAmplitude
      exact mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ c) ((hz j c).trans (if_neg hn)))))
    · unfold extractedSyndromeAmplitude
      exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ c) ((hx j c).trans (if_neg hn)))))

/-- Collapse a coherent one-bad input on every complete raw syndrome record that is accepted.
The ratio to the phased honest syndrome branch is independent of the syndrome and data pad
keys and of the fine-grained raw report. All dependence on the fixed twirled measurement
Pauli is carried by the common phase factors and the reconstructed data Pauli. -/
theorem acceptedSyndromeReports_coherent {Ref A : Type*} [Fintype A] (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (terms : A → CoordinateFrame v) (c : A → ℂ) (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (out : CoordinateTriple v) (r : Ref) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let s := ∑ j, if compatibleSyndromes i (terms j) Q then c j * reconstructionPhase (terms j) R else 0
    (∑ j, c j * extractedSyndromeAmplitude v π i (terms j) k q raw *
      coordinatePauli (terms j) (encodeTrapCoordinate v ψ) out r) =
      s * (referenceSyndromeAmplitude v π k q raw *
        coordinatePauli R (encodeTrapCoordinate v ψ) out r) := by
  dsimp only
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [extractedSyndromeAmplitude_accepted _ _ _ _ _ _ _ h]
  by_cases hj : compatibleSyndromes i (terms j) (unpermuteSyndromeFlips π q)
  · simp only [if_pos hj, survivingCoordinateTriple _ _ _ _ hj]
    ring
  · simp [hj]

end QSampVerif.TriorthogonalCCZ
