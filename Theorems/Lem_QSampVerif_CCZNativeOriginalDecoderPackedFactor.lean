import Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedRows

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalDecoderPackedInput originalDecoderPadMatrix

/-- In the original decoder chart, an arbitrary coherent factored data
input and the eleven original H pairs carry the physical data fault
as its separate measured and unmeasured clear components. -/
theorem originalDecoderPackedPhysicalFault_ofRows {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v)
    (D : RegisterBasis v 42 → R → ℂ) (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (hΦ : let H (b : Fin 11 → BellRecord v) := ∏ j,
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
      originalDecoderPackedInput (fun a b r => D a r * H b) =
        fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) :
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2
    let p j := unpermutePhysicalPad π.symm (q j)
    let s := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let C := originalDecoderRetainedPauli (Ref := R) (fun j => p j.val)
    let faultRows (w : Fin 11 → BellRecord v) := C *ᵥ bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => faultRows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) := by
  intro actual p s used o T C faultRows
  let H (b : Fin 11 → BellRecord v) := ∏ j,
    encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
  let plain (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
    applyRegisterPads (Equiv.refl _) p D a r * H b
  let A := originalDecoderPadMatrix π used T 0
  have hActual : originalDecoderPackedInput actual = s • (A *ᵥ originalDecoderPackedInput plain) :=
    originalDecoderPackedPhysicalFault π k q keys D
  have hPlain : originalDecoderPackedInput plain = fun x => faultRows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 :=
    originalDecoderPackedProduct_dataFault p D H φ hΦ
  exact hActual.trans (congrArg (fun f => s • (A *ᵥ f)) hPlain)

private abbrev SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private theorem decoderPackedCipher_alreadyPadded {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v)
    (ψ : Qubits 42 → R → ℂ) :
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    let H (w : Fin 11 → BellRecord v) := ∏ j,
      encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) q (encodeRegister v 42 π k ψ) a r * H w) =
      originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r * H w) := by
  intro D H
  have hD : encodeRegister v 42 π k ψ = applyRegisterPads π k D :=
    funext fun a => funext fun r => (applyRegisterPads_encodeRegister π k ψ a r).symm
  exact congrArg (fun f => originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) q f a r * H w)) hD

private theorem decoderPackedEncoder_clearChart {v : ℕ} {R : Type*} (ψ : Qubits 42 → R → ℂ) :
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    let H (b : Fin 11 → BellRecord v) := ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) ψ)
    originalDecoderPackedInput (fun a b r => D a r * H b) = fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 :=
  originalDecoderPackedInput_encoded ψ

/-- A coherent encoded logical vector in the exact original packed
decoder chart admits the measured-control and retained-data fault form. -/
theorem originalDecoderPackedPhysicalFault_encoded {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v) (ψ : Qubits 42 → R → ℂ) :
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    let actual (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    let p j := unpermutePhysicalPad π.symm (q j)
    let s := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let C := originalDecoderRetainedPauli (Ref := R) (fun j => p j.val)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) ψ)
    let faultRows (w : Fin 11 → BellRecord v) := C *ᵥ bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => faultRows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) :=
  originalDecoderPackedPhysicalFault_ofRows π k q keys
    (encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ)
    (encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (originalDecoderEncodedLogicalInput ψ))
    (decoderPackedEncoder_clearChart ψ)

/-- The original inverse-decoder output has the reconstructed clear
Bell rows after removal of the original key and a single scalar phase. -/
theorem originalDecoderPackedReconstructed_amplitude {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : SynKeys v)
    (k : RegisterKeys v 42) (keys : DecoderPairKeys v) (η : R → ℂ) :
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
    let actual (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k (decodedPhaseInput η)) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    let s := ∏ j, PauliBinary.sign ((Q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (Q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let rows := originalDecoderReconstructedRows π bad syn η
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) := by
  intro Q actual s used o T rows
  let z : Pad (Positions v) := ⟨0,0⟩
  let input := decodedPhaseInput η
  let D := encodeRegister v 42 (Equiv.refl _) (fun _ => z) input
  let actual' (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
    applyRegisterPads (Equiv.refl _) Q (applyRegisterPads π k D) a r *
      ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
  let A := originalDecoderPadMatrix π used T 0
  let lift (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hActual : originalDecoderPackedInput actual = originalDecoderPackedInput actual' :=
    decoderPackedCipher_alreadyPadded π k Q keys input
  have hRows : originalDecoderPackedInput actual' = s • (A *ᵥ lift) :=
    originalDecoderPackedPhysicalFault_encoded π k Q keys input
  exact hActual.trans hRows

/-- The structural enumeration of the packed decoder chart. Fixing it
before specialization keeps it independent of any transported chart
enumeration on the particular ambient reference. -/
noncomputable def decoderDefaultFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := inferInstance

/-- The reconstructed physical input identity also holds when the
original retained chart supplies its finite enumeration by transport. -/
theorem originalDecoderPackedReconstructed_ofBasis {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (I : Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0))
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : SynKeys v)
    (k : RegisterKeys v 42) (keys : DecoderPairKeys v) (η : R → ℂ) :
    letI := I
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
    let actual (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k (decodedPhaseInput η)) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    let s := ∏ j, PauliBinary.sign ((Q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (Q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let rows := originalDecoderReconstructedRows π bad syn η
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) := by
  intro Q actual s used o T rows
  let A := originalDecoderPadMatrix π used T 0
  let lift (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  let mul (J : Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0)) :=
    letI := J
    A *ᵥ lift
  have h : originalDecoderPackedInput actual = s • mul decoderDefaultFintype :=
    originalDecoderPackedReconstructed_amplitude π bad syn k keys η
  have hEnum : decoderDefaultFintype = I := Subsingleton.elim _ _
  exact h.trans (congrArg (fun J => s • mul J) hEnum)

end QSampVerif.TriorthogonalCCZ
