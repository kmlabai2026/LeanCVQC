import Theorems.Lem_QSampVerif_CCZDecoderPads
import Theorems.Lem_QSampVerif_TrapCodeLowWeightParallelBell
import Theorems.Lem_QSampVerif_TriorthogonalOneBadBudget
import Theorems.Lem_QSampVerif_DistillationOuterResidual

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The reconstructed Pauli in the actual ciphertext coordinates of the outer blocks.
Its definition does not use the common trap permutation or any pad key. -/
def reconstructedDecoderInput {ι : Type*} (i : Fin 14)
    (q : SyndromeRegisters (Pad ι)) : Fin 3 → Fin 14 → Pad ι :=
  fun r j => if j = i then ⟨(q.1 r (selectedZ i)).x, (q.2 r (selectedX i)).z⟩ else ⟨0,0⟩

/-- The incoming reconstructed ciphertext Pauli agrees with the canonical syndrome
reconstruction after reordering the physical wires. -/
theorem reconstructedDecoderInput_at {v : ℕ} (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) (r : Fin 3) :
    (reconstructedDecoderInput i q r i).x =
      (reconstructedTriple i (unpermuteSyndromeFlips π q)).1 r ∘ π.symm ∧
    (reconstructedDecoderInput i q r i).z =
      (reconstructedTriple i (unpermuteSyndromeFlips π q)).2 r ∘ π.symm := by
  have h := reconstructedPhysicalKeys i π q r
  simpa only [reconstructedDecoderInput, if_pos rfl] using ⟨h.1.symm, h.2.symm⟩

/-- Incoming packet fault on the data control of the j-th decoder Hadamard Bell pair. -/
def decoderBellDataFault {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) (j : Fin 11) : Pad ι :=
  let w := decoderHadamardWire j
  decodePacketPads (p w.1) w.2

/-- The effective fixed Pauli history at both measured endpoints of the literal decoder.
The propagated contribution on the Z target is the data-control packet's X mask. -/
def decoderEffectiveFaults {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι)
    (history : Fin 11 → Pad ι × Pad ι) : Fin 11 → Pad ι × Pad ι :=
  fun j => let R := decoderBellDataFault p j
    (addPhysicalPads (history j).1 R, addPhysicalPads (history j).2 ⟨R.x, 0⟩)

/-- The 22 effective low-weight tests for a native decoder following the one-bad branch. -/
def effectiveDecoderLowWeight (v : ℕ) (i : Fin 14) (q : SyndromeRegisters (Pad (Positions v)))
    (history : Fin 11 → Pad (Positions v) × Pad (Positions v)) : Prop :=
  ∀ j, let e := decoderEffectiveFaults (reconstructedDecoderInput i q) history j
    (MeasurementBasis.x.flipSupport e.1).card < 3 ^ v ∧
      (MeasurementBasis.z.flipSupport e.2).card < 3 ^ v

private abbrev DecoderPadCoordinates (v : ℕ) := (Report v × Report v) × (Report v × Report v)

private def decoderBellPads (v : ℕ) (C : Fin 11 → DecoderPadCoordinates v) :
    Fin 11 → Pad (Positions v) × Pad (Positions v) :=
  fun j => (padComponents _ (C j).1, padComponents _ (C j).2)

/-- Subnormalized accepted output density of the decoder's Bell layer at a complete raw
record. All eleven fresh output endpoints and every unmeasured register can be carried in
the arbitrary reference. The Pauli history is exactly the effective Section 10 history. -/
theorem decoderEffectiveBell_normalForm {Ref : Type*} (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (q : SyndromeRegisters (Pad (Positions v)))
    (history : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (raw : Fin 11 → BellRecord v)
    (b : Fin 11 → BellLabel) (r s : Ref) (hLow : effectiveDecoderLowWeight v i q history) :
    let E j := (decoderEffectiveFaults (reconstructedDecoderInput i q) history j).1
    let F j := (decoderEffectiveFaults (reconstructedDecoderInput i q) history j).2
    (∑ C : Fin 11 → DecoderPadCoordinates v,
      let p j := (decoderBellPads v C j).1
      let q j := (decoderBellPads v C j).2
      let A := attackedBellPairs v 11 π p q E F ψ raw
      if decodeBellPairs v 11 π p q raw = some b then A r * star (A s) else 0) =
    if bellPairHistoryPasses v 11 π E F then
      ∑ C : Fin 11 → DecoderPadCoordinates v,
        let p j := (decoderBellPads v C j).1
        let q j := (decoderBellPads v C j).2
        let H := measureRawPairs v 11 (encodeBellPairs v 11 π p q ψ) raw
        if decodeBellPairs v 11 π p q raw = some b then H r * star (H s) else 0
    else 0 :=
  sumAttackedBellPairs_rawDensity v 11 π _ _ ψ raw b r s
    (fun j => (hLow j).1) (fun j => (hLow j).2)

/-- One-bad syndrome equality composed with any subsequent linear decoder suffix.
The suffix may retain the complete transcript, erase unused keys, and include terminal
conjugation by the ciphertext-level operator. The scalar is still exactly the native
one-bad coefficient, so it introduces no dependence on the subsequent keys or records. -/
theorem acceptedSyndrome_thenDecoder {Ref Out : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (decoder : Matrix (CoordinateTriple v × Ref) (CoordinateTriple v × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let A (u : CoordinateTriple v × Ref) :=
      ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
        extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
        coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) u.1 u.2
    let H (u : CoordinateTriple v × Ref) :=
      referenceSyndromeAmplitude v π k q raw * coordinatePauli R (encodeTrapCoordinate v ψ) u.1 u.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i K Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  rw [← map_smul]
  apply congrArg decoder
  ext ⟨a,r⟩ ⟨b,s⟩
  exact acceptedSyndromeDensity_ratio v π i k q raw h K ψ a b r s


/-- All unmeasured physical ciphertext locations can use the same terminal register
index; fresh decoder outputs occupy the positions of the Hadamard inputs. -/
abbrev DecoderPositions (ι : Type*) := (Fin 3 × Fin 14) × ι

/-- The fixed Pauli carried to the end of the decoder from the reconstructed syndrome.
The input dependence is exactly the public bad coordinate and fixed syndrome Pauli. -/
def decoderTerminalPad {ι : Type*} (i : Fin 14) (q : SyndromeRegisters (Pad ι)) :
    Pad (DecoderPositions ι) :=
  let R := propagatedDecoderOutputs (reconstructedDecoderInput i q)
  ⟨fun w => (R w.1.1 w.1.2).x w.2, fun w => (R w.1.1 w.1.2).z w.2⟩

/-- Matrix of the decoder's terminal physical Pauli, with the fresh endpoints unchanged. -/
noncomputable def decoderTerminalPauli {ι : Type*} [Fintype ι] (i : Fin 14) (q : SyndromeRegisters (Pad ι)) :
    Matrix (BinaryWord (DecoderPositions ι)) (BinaryWord (DecoderPositions ι)) ℂ :=
  let R := decoderTerminalPad i q
  Matrix.of fun a b => if b = a + R.x then sign (R.z ⬝ᵥ b) else 0

/-- The terminal residual from the reconstructed Pauli is unitary. -/
theorem decoderTerminalPauli_mul_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : Fin 14) (q : SyndromeRegisters (Pad ι)) :
    decoderTerminalPauli i q * (decoderTerminalPauli i q)ᴴ = 1 := by
  let R := decoderTerminalPad i q
  have hS (w : BinaryWord (DecoderPositions ι)) : sign (R.z ⬝ᵥ w) * star (sign (R.z ⬝ᵥ w)) = 1 := by
    by_cases h : R.z ⬝ᵥ w = 0 <;> simp [sign, h]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, decoderTerminalPauli, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_zero]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    calc
      _ = ∑ w : BinaryWord (DecoderPositions ι), if w = a + (decoderTerminalPad i q).x then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w = a + (decoderTerminalPad i q).x
        · simp only [if_pos hw]
          exact hS w
        · simp only [if_neg hw, zero_mul]
      _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases ha : w = a + (decoderTerminalPad i q).x
    · have hb : w ≠ b + (decoderTerminalPad i q).x := fun h' => h (add_right_cancel (ha.symm.trans h'))
      simp only [if_pos ha, if_neg hb, mul_zero]
    · simp only [if_neg ha, zero_mul]

open scoped Kronecker in
/-- Folding the fixed terminal Pauli into the ciphertext-level residual map preserves
its mass on the maximally mixed live ciphertext register and arbitrary auxiliary reference. -/
theorem terminalDecoderResidual_referenceMass {ι S B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype B] (i : Fin 14) (q : SyndromeRegisters (Pad ι))
    (G : Matrix B (BinaryWord (DecoderPositions ι) × S) ℂ) (Ω : Matrix S S ℂ) (c : ℂ) :
    let P := decoderTerminalPauli i q
    let ρ := c • (((1 : Matrix (BinaryWord (DecoderPositions ι)) (BinaryWord (DecoderPositions ι)) ℂ)) ⊗ₖ Ω)
    refMass ρ (G * (P ⊗ₖ (1 : Matrix S S ℂ))) = refMass ρ G := by
  dsimp only
  let P := decoderTerminalPauli i q
  let E : Matrix S S ℂ := 1
  let ρ := c • (((1 : Matrix (BinaryWord (DecoderPositions ι)) (BinaryWord (DecoderPositions ι)) ℂ)) ⊗ₖ Ω)
  have hP : (P ⊗ₖ E) * ρ * (P ⊗ₖ E)ᴴ = ρ := by
    dsimp only [ρ]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, P, E, decoderTerminalPauli_mul_adjoint]
  change refMass ρ (G * (P ⊗ₖ E)) = refMass ρ G
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have he : (G * (P ⊗ₖ E)) * ρ * ((P ⊗ₖ E)ᴴ * Gᴴ) = G * ρ * Gᴴ := by
    calc
      _ = G * ((P ⊗ₖ E) * ρ * (P ⊗ₖ E)ᴴ) * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP]
  rw [he]


abbrev DecoderDataKeys (ι : Type*) := (Fin 3 × Fin 14) → Pad (Fin 3 × ι)
abbrev DecoderEndpointKeys (ι : Type*) := Fin 11 → Pad (Fin 3 × ι)

/-- All pad variables used by the CNOT decoder and the eleven fresh Hadamard states. -/
abbrev DecoderKeys (ι : Type*) :=
  (DecoderDataKeys ι × DecoderEndpointKeys ι) × DecoderEndpointKeys ι

/-- Split the actual input key table into the complete final live table and
the two consumed pads for each prescribed Bell measurement. -/
noncomputable def splitDecoderKeys {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → BellLabel) :
    DecoderKeys ι ≃ DecoderDataKeys ι × (Fin 11 → Pad (Fin 3 × ι) × Pad (Fin 3 × ι)) :=
  ((decoderKeyTableEquiv π t).prodCongr (Equiv.refl (DecoderEndpointKeys ι))).trans
    ((Equiv.prodAssoc (DecoderDataKeys ι) (DecoderEndpointKeys ι) (DecoderEndpointKeys ι)).trans
      ((Equiv.refl (DecoderDataKeys ι)).prodCongr
        (Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Pad (Fin 3 × ι)) (fun _ => Pad (Fin 3 × ι))).symm))

/-- The complete decoder rekeying, translated back into the original key table.
It acts only on consumed pads and retains the original public raw transcript. -/
noncomputable def decoderHistoryRekey {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → BellLabel) (e f : Fin 11 → Pad (Fin 3 × ι)) : Equiv.Perm (DecoderKeys ι) :=
  (splitDecoderKeys π t).trans (((Equiv.refl (DecoderDataKeys ι)).prodCongr (rekeyBellPairTable e f)).trans
    (splitDecoderKeys π t).symm)

/-- Fixed effective history rekeying keeps every final live pad, including all fresh
output endpoints. The measured two-pad table is permuted independently of it. -/
theorem decoderHistoryRekey_preservesLive {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → BellLabel) (e f : Fin 11 → Pad (Fin 3 × ι)) (K : DecoderKeys ι) :
    splitDecoderKeys π t (decoderHistoryRekey π t e f K) =
      ((splitDecoderKeys π t K).1, rekeyBellPairTable e f (splitDecoderKeys π t K).2) := by
  unfold decoderHistoryRekey
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  rfl

end QSampVerif.TriorthogonalCCZ
