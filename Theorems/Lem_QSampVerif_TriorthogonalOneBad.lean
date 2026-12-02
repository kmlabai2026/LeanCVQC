import Theorems.Lem_QSampVerif_TriorthogonalSyndrome
import Theorems.Lem_QSampVerif_EncryptedBellMeasurement

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode GardenHose
open scoped Matrix Classical

/-- Visible Z-basis support of the honest encoded zero ancilla. These translations
also stabilize every encoded input on the data block. -/
def trapXSupport (v : ℕ) : AddSubgroup (Report v) where
  carrier := {x | dataPart x ∈ Steane.checks v ∧ zeroPart x = 0}
  zero_mem' := ⟨(Steane.checks v).zero_mem, rfl⟩
  add_mem' := fun ha hb => by
    exact ⟨(Steane.checks v).add_mem ha.1 hb.1,
      show zeroPart _ + zeroPart _ = 0 by rw [ha.2, hb.2, add_zero]⟩
  neg_mem' := fun ha => by
    exact ⟨(Steane.checks v).neg_mem ha.1, show -zeroPart _ = 0 by rw [ha.2, neg_zero]⟩

/-- Visible X-basis support of the honest encoded plus ancilla, and the word labels
of the universal Z stabilizers of one trap-encoded block. -/
def trapZSupport (v : ℕ) : AddSubgroup (Report v) where
  carrier := {x | dataPart x ∈ Steane.checks v ∧ plusPart x = 0}
  zero_mem' := ⟨(Steane.checks v).zero_mem, rfl⟩
  add_mem' := fun ha hb => by
    exact ⟨(Steane.checks v).add_mem ha.1 hb.1,
      show plusPart _ + plusPart _ = 0 by rw [ha.2, hb.2, add_zero]⟩
  neg_mem' := fun ha => by
    exact ⟨(Steane.checks v).neg_mem ha.1, show -plusPart _ = 0 by rw [ha.2, neg_zero]⟩

private theorem strictDec_zero (v : ℕ) (x : BinaryWord (Fin (7 ^ v))) :
    strictDecZ (Steane.checks v) x = some false ↔ x ∈ Steane.checks v := by
  have hCheck : (∀ w ∈ Steane.checks v, w ⬝ᵥ x = 0) ↔ x ∈ binDual (Steane.checks v) := Iff.rfl
  have hDot : ((fun _ => (1 : ZMod 2)) ⬝ᵥ x) = ∑ j, x j := by simp [dotProduct]
  have hBit (a : ZMod 2) : decide (a = 1) = false ↔ a = 0 := by decide +revert
  rw [strictDecZ, Steane.mem_checks_iff]
  by_cases h : x ∈ binDual (Steane.checks v)
  · simp only [if_pos (hCheck.mpr h), Option.some.injEq, hDot, h, true_and]
    exact hBit _
  · have hn := hCheck.not.mpr h
    simp [hn, h]

/-- The actual strict Z decoder accepts syndrome zero exactly on the X-support subgroup
after unpadding and undoing the block permutation. -/
theorem decodeRawZ_zero_iff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw : Report v) :
    decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some false ↔
      rawZIndex π p raw ∈ trapXSupport v := by
  unfold decodeRawZ
  let a := rawZIndex π p raw
  change (if zeroTraps a then strictDecZ (Steane.checks v) (dataPart a) else none) = some false ↔
    dataPart a ∈ Steane.checks v ∧ zeroPart a = 0
  by_cases h : zeroTraps a <;> simp [h, strictDec_zero, ← zeroTraps_iff]

/-- The actual strict X decoder accepts syndrome plus exactly on the Z-support subgroup. -/
theorem decodeRawX_zero_iff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw : Report v) :
    decodeRawX (strictDecX (Steane.checks v)) π p raw = some false ↔
      rawXIndex π p raw ∈ trapZSupport v := by
  unfold decodeRawX
  dsimp only
  have hs : strictDecX (Steane.checks v) (dataPart (rawXIndex π p raw)) =
      strictDecZ (Steane.checks v) (dataPart (rawXIndex π p raw)) := by
    unfold strictDecX strictDecZ
    rfl
  by_cases h : plusPart (rawXIndex π p raw) = 0
  · rw [if_pos h, hs, strictDec_zero]
    change _ ↔ _ ∧ plusPart (rawXIndex π p raw) = 0
    simp [h]
  · rw [if_neg h]
    change _ ↔ _ ∧ plusPart (rawXIndex π p raw) = 0
    simp [h]

private theorem encodeWithTraps_by_coset {Ref : Type*} (v : ℕ)
    (ψ : Bool → Ref → ℂ) (a : Report v) (r : Ref) :
    encodeWithTraps v ψ a r =
      if zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v) then
        plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          ψ (CSS.logicalParity (dataPart a)) r else 0 := by
  unfold encodeWithTraps
  rw [zeroTraps_iff]
  by_cases ht : zeroPart a = 0
  · by_cases hc : dataPart a ∈ binDual (Steane.checks v)
    · simp only [ht, hc, true_and, if_true, CSS.logicalState_amplitude, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, mul_assoc]
    · simp [ht, hc, CSS.logicalState_amplitude]
  · simp [ht]

private theorem trap_phase_zero (v : ℕ) (z a : Report v)
    (hz : z ∈ trapZSupport v)
    (ha : zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v)) :
    z ⬝ᵥ a = 0 := by
  have h : z ⬝ᵥ a =
      dataPart z ⬝ᵥ dataPart a + zeroPart z ⬝ᵥ zeroPart a + plusPart z ⬝ᵥ plusPart a := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, dataPart, zeroPart, plusPart]
  have hd := ha.2 (dataPart z) hz.1
  rw [h, ha.1, hz.2, hd, dotProduct_zero, zero_dotProduct, add_zero, add_zero]

/-- The two visible support groups act trivially on an arbitrary trapped logical state,
including entanglement with a reference system. -/
theorem trapSupports_stabilize {Ref : Type*} (v : ℕ) (x z : Report v)
    (hx : x ∈ trapXSupport v) (hz : z ∈ trapZSupport v) (ψ : Bool → Ref → ℂ) :
    frame (z, x) (encodeWithTraps v ψ) = encodeWithTraps v ψ := by
  funext a r
  unfold frame
  dsimp only
  have ht : zeroPart (a + x) = zeroPart a := by
    change zeroPart a + zeroPart x = zeroPart a
    rw [hx.2, add_zero]
  have hd : dataPart (a + x) = dataPart a + dataPart x := rfl
  have hCode : dataPart (a + x) ∈ binDual (Steane.checks v) ↔
      dataPart a ∈ binDual (Steane.checks v) := by
    rw [hd]
    exact (binDual (Steane.checks v)).add_mem_iff_left (Steane.checks_le_binDual v hx.1)
  have hv := (Steane.mem_checks_iff v (dataPart x)).mp hx.1
  have hp : CSS.logicalParity (dataPart (a + x)) = CSS.logicalParity (dataPart a) := by
    rw [hd]
    change decide ((∑ i, (dataPart a + dataPart x) i) = 1) = decide ((∑ i, dataPart a i) = 1)
    simp [Pi.add_apply, Finset.sum_add_distrib, hv.2]
  rw [encodeWithTraps_by_coset, encodeWithTraps_by_coset, ht, hCode, hp]
  by_cases h : zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v)
  · have hShift : zeroPart (a + x) = 0 ∧ dataPart (a + x) ∈ binDual (Steane.checks v) :=
      ⟨ht.trans h.1, hCode.mpr h.2⟩
    rw [if_pos h, trap_phase_zero v z (a + x) hz hShift, PauliBinary.sign_zero, one_mul]
  · simp [h]

/-- For each checked one-coordinate Pauli, the complete data amplitude equals the
paper's reconstructed coordinate Pauli, with its exact commutation phase. -/
theorem oneCoordinate_surviving_frame {Ref : Type*} (v : ℕ) (i : Fin 14)
    (a b : Report v) (u : Fin 9 → Report v) (q : Fin 3 → Report v)
    (hz : ∀ c, zCheckFlip i a c + u c ∈ trapXSupport v)
    (hx : ∀ c, xCheckFlip i b c + q c ∈ trapZSupport v)
    (ψ : Bool → Ref → ℂ) (out : Report v) (r : Ref) :
    let m := reconstructedMask i u q
    frame (b, a) (encodeWithTraps v ψ) out r =
      sign (m.2 ⬝ᵥ (a + m.1)) * frame (m.2, m.1) (encodeWithTraps v ψ) out r := by
  dsimp only
  let m := reconstructedMask i u q
  have hg := oneCoordinate_accepted_masks (trapXSupport v) (trapZSupport v) i a b u q hz hx
  have hS := trapSupports_stabilize v (a + m.1) (b + m.2) hg.1 hg.2 ψ
  have hM := frame_merge (m.2, m.1) (b + m.2, a + m.1) (encodeWithTraps v ψ) out r
  have hb (x y : ZMod 2) : x + (y + x) = y := by decide +revert
  have hX : m.1 + (a + m.1) = a := funext fun j => hb (m.1 j) (a j)
  have hZ : m.2 + (b + m.2) = b := funext fun j => hb (m.2 j) (b j)
  simp only [hS, hX, hZ] at hM
  change frame (b, a) (encodeWithTraps v ψ) out r =
    sign (m.2 ⬝ᵥ (a + m.1)) * frame (m.2, m.1) (encodeWithTraps v ψ) out r
  rw [hM, ← mul_assoc, ← sign_add]
  have hz' (x : ZMod 2) : x + x = 0 := by decide +revert
  rw [hz', PauliBinary.sign_zero, one_mul]


abbrev CoordinateTriple (v : ℕ) := Fin 3 → Report v
abbrev CoordinateFrame (v : ℕ) := CoordinateTriple v × CoordinateTriple v

private noncomputable def trapBasis (v : ℕ) (b : Bool) (a : Report v) : ℂ :=
  encodeWithTraps v (fun t (_ : Unit) => if t = b then 1 else 0) a ()

/-- Encode the accused physical coordinate on each of the three blocks, with an arbitrary
joint input and an arbitrary reference for the remaining physical coordinates. -/
noncomputable def encodeTrapCoordinate {Ref : Type*} (v : ℕ) (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (out : CoordinateTriple v) (r : Ref) : ℂ :=
  ∑ b : Fin 3 → Bool, (∏ j, trapBasis v (b j) (out j)) * ψ b r

/-- A triple of coordinate Paulis, in bit-flip then phase-flip order. -/
noncomputable def coordinatePauli {Ref : Type*} {v : ℕ} (p : CoordinateFrame v)
    (ψ : CoordinateTriple v → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) : ℂ :=
  (∏ j, sign (p.2 j ⬝ᵥ (out j + p.1 j))) * ψ (out + p.1) r

/-- Outcome-flipping components of all syndrome-register Pauli factors. -/
abbrev SyndromeFlips (v : ℕ) := (Fin 3 → Fin 9 → Report v) × (Fin 3 → Fin 3 → Report v)

/-- Phase labels and bit-flip labels of the source's reconstructed Pauli. -/
def reconstructedTriple {v : ℕ} (i : Fin 14) (Q : SyndromeFlips v) : CoordinateFrame v :=
  (fun j => (reconstructedMask i (Q.1 j) (Q.2 j)).1,
   fun j => (reconstructedMask i (Q.1 j) (Q.2 j)).2)

/-- Every accepted check shift belongs to the respective visible support subgroup. -/
def compatibleSyndromes {v : ℕ} (i : Fin 14) (p : CoordinateFrame v)
    (Q : SyndromeFlips v) : Prop :=
  (∀ j c, zCheckFlip i (p.1 j) c + Q.1 j c ∈ trapXSupport v) ∧
  (∀ j c, xCheckFlip i (p.2 j) c + Q.2 j c ∈ trapZSupport v)

/-- The Pauli commutation phase from the supported difference on the three coordinates. -/
noncomputable def reconstructionPhase {v : ℕ} (p R : CoordinateFrame v) : ℂ :=
  ∏ j, sign (R.2 j ⬝ᵥ (p.1 j + R.1 j))

/-- Coherent data across all three blocks is preserved with one fixed reconstructed Pauli
on every allowed refined syndrome branch. -/
theorem survivingCoordinateTriple {Ref : Type*} (v : ℕ) (i : Fin 14)
    (p : CoordinateFrame v) (Q : SyndromeFlips v) (h : compatibleSyndromes i p Q)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) :
    coordinatePauli p (encodeTrapCoordinate v ψ) out r =
      reconstructionPhase p (reconstructedTriple i Q) *
        coordinatePauli (reconstructedTriple i Q) (encodeTrapCoordinate v ψ) out r := by
  let R := reconstructedTriple i Q
  have hLocal (j : Fin 3) (b : Bool) :
      sign (p.2 j ⬝ᵥ (out j + p.1 j)) * trapBasis v b (out j + p.1 j) =
        sign (R.2 j ⬝ᵥ (p.1 j + R.1 j)) *
          (sign (R.2 j ⬝ᵥ (out j + R.1 j)) * trapBasis v b (out j + R.1 j)) := by
    exact oneCoordinate_surviving_frame v i (p.1 j) (p.2 j) (Q.1 j) (Q.2 j)
      (h.1 j) (h.2 j) (fun z (_ : Unit) => if z = b then 1 else 0) (out j) ()
  have hProduct (b : Fin 3 → Bool) :
      (∏ j, sign (p.2 j ⬝ᵥ (out j + p.1 j))) * (∏ j, trapBasis v (b j) (out j + p.1 j)) =
        (∏ j, sign (R.2 j ⬝ᵥ (p.1 j + R.1 j))) *
          ((∏ j, sign (R.2 j ⬝ᵥ (out j + R.1 j))) *
            (∏ j, trapBasis v (b j) (out j + R.1 j))) := by
    simp only [← Finset.prod_mul_distrib, hLocal]
  simp only [coordinatePauli, encodeTrapCoordinate, Pi.add_apply, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc (reconstructionPhase p (reconstructedTriple i Q)), reconstructionPhase]
  rw [hProduct b]

/-- Finite linearity carries the individual surviving Pauli identity through an arbitrary
coherent expansion. The measured residual can depend on the refined raw record and retains
all interference terms. The common data Pauli is independent of the expansion coefficients. -/
theorem coherentSyndromeSurvivor {Ref Measured A : Type*} [Fintype A] (v : ℕ) (i : Fin 14)
    (Q : SyndromeFlips v) (terms : A → CoordinateFrame v)
    (amplitude : A → Measured → ℂ) (ψ : (Fin 3 → Bool) → Ref → ℂ) :
    ∃ residue : Measured → ℂ, ∀ w out r,
      (∑ j, if compatibleSyndromes i (terms j) Q then
        amplitude j w * coordinatePauli (terms j) (encodeTrapCoordinate v ψ) out r else 0) =
      residue w * coordinatePauli (reconstructedTriple i Q) (encodeTrapCoordinate v ψ) out r := by
  refine ⟨fun w => ∑ j, if compatibleSyndromes i (terms j) Q then
    amplitude j w * reconstructionPhase (terms j) (reconstructedTriple i Q) else 0, ?_⟩
  intro w out r
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : compatibleSyndromes i (terms j) Q
  · simp only [if_pos h, survivingCoordinateTriple _ _ _ _ h, mul_assoc]
  · simp [h]

/-- Only reports decoding to the zero syndrome can have nonzero amplitude on the
honest encoded computational zero check ancilla. -/
theorem zeroAncillaReport (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw : Report v)
    (h : encrypt π p (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) raw () ≠ 0) :
    decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some false := by
  rw [decodeRawZ_branch] at h
  cases he : decodeRawZ (strictDecZ (Steane.checks v)) π p raw with
  | none => simp [he] at h
  | some b =>
    cases b
    · rfl
    · simp [he] at h

/-- The honest encoded Hadamard-plus check ancilla is supported only on zero-syndrome X reports. -/
theorem plusAncillaReport (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw : Report v)
    (h : fourier (encrypt π p (encodeWithTraps v (fun b (_ : Unit) => hadamard b false))) raw () ≠ 0) :
    decodeRawX (strictDecX (Steane.checks v)) π p raw = some false := by
  rw [decodeRawX_branch] at h
  have h0 : (∑ d, hadamard true d * hadamard d false) = 0 := by
    change (hadamard * hadamard) true false = 0
    simp [hadamard_mul_self]
  cases he : decodeRawX (strictDecX (Steane.checks v)) π p raw with
  | none => simp [he] at h
  | some b =>
    cases b
    · rfl
    · simp only [he] at h
      rw [h0, mul_zero] at h
      exact (h rfl).elim

private theorem zIndex_shift (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw flip : Report v) :
    rawZIndex π p (raw + flip) = rawZIndex π p raw + flip ∘ π := by
  funext j
  change raw (π j) + flip (π j) + p.x (π j) = raw (π j) + p.x (π j) + flip (π j)
  rw [add_right_comm]

private theorem xIndex_shift (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw flip : Report v) :
    rawXIndex π p (raw + flip) = rawXIndex π p raw + flip ∘ π := by
  funext j
  change raw (π j) + flip (π j) + p.z (π j) = raw (π j) + p.z (π j) + flip (π j)
  rw [add_right_comm]

/-- Physical Z report acceptance of a nonzero shifted honest branch forces the exact
visible X support condition used in outer syndrome reconstruction. -/
theorem acceptedZReport_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw flip : Report v)
    (h : decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some false)
    (hLive : encrypt π p (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1))
      (raw + flip) () ≠ 0) :
    flip ∘ π ∈ trapXSupport v := by
  have ha := (decodeRawZ_zero_iff v π p raw).mp h
  have hb := (decodeRawZ_zero_iff v π p (raw + flip)).mp (zeroAncillaReport v π p _ hLive)
  rw [zIndex_shift] at hb
  exact supportShift_of_two_reports _ _ _ ha hb

/-- Physical X report acceptance of a nonzero shifted honest branch forces the exact
visible Z support condition used in outer syndrome reconstruction. -/
theorem acceptedXReport_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw flip : Report v)
    (h : decodeRawX (strictDecX (Steane.checks v)) π p raw = some false)
    (hLive : fourier (encrypt π p (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)))
      (raw + flip) () ≠ 0) :
    flip ∘ π ∈ trapZSupport v := by
  have ha := (decodeRawX_zero_iff v π p raw).mp h
  have hb := (decodeRawX_zero_iff v π p (raw + flip)).mp (plusAncillaReport v π p _ hLive)
  rw [xIndex_shift] at hb
  exact supportShift_of_two_reports _ _ _ ha hb

end QSampVerif.TriorthogonalCCZ
