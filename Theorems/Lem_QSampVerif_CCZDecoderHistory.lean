import Theorems.Lem_QSampVerif_TriorthogonalDecoder
import Theorems.Lem_QSampVerif_EncryptedHadamard
import Theorems.Lem_QSampVerif_TrapMeasurementTail

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix

/-- The physical data packets of one outer-code block. -/
abbrev Packets (ι : Type*) := Fin 14 → BinaryWord ι

/-- The bit in each of the outer wires at one inner physical position. -/
def packetColumn {ι : Type*} (a : Packets ι) (k : ι) : Physical :=
  fun j => a j k

/-- A single decoder CNOT acts transversally over the entire packets. -/
def packetCNOT {ι : Type*} (g : Fin 14 × Fin 14) (a : Packets ι) : Packets ι :=
  Function.update a g.2 (a g.2 + a g.1)

/-- The physical CNOT word acts independently on each inner position of
the packet bank, in the same chronological order as the public word. -/
theorem packetCNOT_fold_column {ι : Type*} (gates : List (Fin 14 × Fin 14))
    (a : Packets ι) (k : ι) :
    packetColumn (gates.foldl (fun a g => packetCNOT g a) a) k =
      gates.foldl (fun x g => cnotRow g x) (packetColumn a k) := by
  induction gates generalizing a with
  | nil => rfl
  | cons g gs ih =>
    have h : packetColumn (packetCNOT g a) k = cnotRow g (packetColumn a k) := by
      funext j
      by_cases hj : j = g.2
      · subst j
        simp [packetColumn, packetCNOT, cnotRow]
      · simp [packetColumn, packetCNOT, cnotRow, Function.update_of_ne hj]
    simp only [List.foldl_cons, ih, h]

/-- The literal 59 CNOTs realize the inverse encoder on each physical position. -/
theorem decodePacketColumn {ι : Type*} (a : Packets ι) (k : ι) :
    packetColumn (decoderCnots.foldl (fun a g => packetCNOT g a) a) k =
      packetColumn a k ᵥ* decoderMatrix := by
  rw [packetCNOT_fold_column, decoderCnots_action]

/-- Actual row and column Pauli labels leaving the CNOT-synthesis part of the decoder. -/
def decodePacketPads {ι : Type*} (p : Fin 14 → Pad ι) : Fin 14 → Pad ι :=
  fun j => ⟨fun k => (packetColumn (fun i => (p i).x) k ᵥ* decoderMatrix) j,
    fun k => (encoderMatrix *ᵥ packetColumn (fun i => (p i).z) k) j⟩

/-- Computational-basis pullback of the full transversal decoder CNOT word. -/
def decodePackets {ι Ref : Type*} (φ : Packets ι → Ref → ℂ) (y : Packets ι) (r : Ref) : ℂ :=
  φ (fun j k => (packetColumn y k ᵥ* encoderMatrix) j) r

/-- Pauli action on all packets, in the physical ciphertext coordinate system. -/
noncomputable def packetPauli {ι Ref : Type*} [Fintype ι] (p : Fin 14 → Pad ι)
    (φ : Packets ι → Ref → ℂ) (y : Packets ι) (r : Ref) : ℂ :=
  sign (∑ k : ι, packetColumn (fun j => (p j).z) k ⬝ᵥ
    (packetColumn y k + packetColumn (fun j => (p j).x) k)) *
      φ (fun j => y j + (p j).x) r

/-- The complete physical packet Pauli propagates through the decoder CNOT network
exactly, retaining arbitrary entanglement with the untouched reference. -/
theorem decodePackets_pauli {ι Ref : Type*} [Fintype ι] (p : Fin 14 → Pad ι)
    (φ : Packets ι → Ref → ℂ) (y : Packets ι) (r : Ref) :
    decodePackets (packetPauli p φ) y r = packetPauli (decodePacketPads p) (decodePackets φ) y r := by
  let X := packetColumn (fun j => (p j).x)
  let Z := packetColumn (fun j => (p j).z)
  let Y := packetColumn y
  have hr (k : ι) : (Y k + X k ᵥ* decoderMatrix) ᵥ* encoderMatrix = Y k ᵥ* encoderMatrix + X k := by
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one]
  have hp (k : ι) : Z k ⬝ᵥ (Y k ᵥ* encoderMatrix + X k) =
      (encoderMatrix *ᵥ Z k) ⬝ᵥ (Y k + X k ᵥ* decoderMatrix) := by
    rw [← hr, dotProduct_comm (Z k), ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have he : (fun j => (fun k => (Y k ᵥ* encoderMatrix) j) + (p j).x) =
      fun j k => ((Y k + X k ᵥ* decoderMatrix) ᵥ* encoderMatrix) j := by
    funext j k
    exact (congrFun (hr k) j).symm
  unfold decodePackets packetPauli
  change sign (∑ k : ι, Z k ⬝ᵥ (Y k ᵥ* encoderMatrix + X k)) *
      φ (fun j => (fun k => (Y k ᵥ* encoderMatrix) j) + (p j).x) r =
    sign (∑ k : ι, (encoderMatrix *ᵥ Z k) ⬝ᵥ (Y k + X k ᵥ* decoderMatrix)) *
      φ (fun j k => ((Y k + X k ᵥ* decoderMatrix) ᵥ* encoderMatrix) j) r
  simp only [hp, he]

/-- The source's absolute ordering of the eleven Hadamard consumptions. The first nine
are on the three ancilla wires of each block, then both logical wires of the third block. -/
def decoderHadamards : List (Fin 3 × Fin 14) :=
  [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (2, 0), (2, 1)]

theorem decoderHadamards_nodup : decoderHadamards.Nodup := by decide

/-- A fault entering a plain Hadamard Bell gadget moves to the two measured packets.
The fresh output endpoint belongs to the reference and gets no Pauli. -/
theorem bellInputPauli {ι Ref : Type*} [Fintype ι] (p : Pad ι)
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) :
    cnot (fun x y t => encrypt (Equiv.refl ι) p (fun x (s : Ref) => ψ x y s) x t) a b r =
      encryptPair (Equiv.refl ι) p ⟨p.x, 0⟩ (cnot ψ) a b r := by
  have he : (fun x y t => encrypt (Equiv.refl ι) p (fun x (s : Ref) => ψ x y s) x t) =
      encryptPair (Equiv.refl ι) p ⟨0, 0⟩ ψ := by
    funext x y t
    simp [encrypt, encryptPair, rawZIndex]
  rw [he, cnot_encryptPair]
  simp [cnotPadUpdate]

/-- Pauli history entries from an incoming fault of the CNOT decoder, in the two actual
measurement bases of each consumed Hadamard. -/
def propagatedDecoderMeasurements {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) :
    List (MeasurementBasis × Pad ι) :=
  decoderHadamards.flatMap fun (r,j) =>
    let q := decodePacketPads (p r) j
    [(MeasurementBasis.x, q), (MeasurementBasis.z, ⟨q.x, 0⟩)]

theorem propagatedDecoderMeasurements_length {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) :
    (propagatedDecoderMeasurements p).length = 22 := by rfl

/-- Terminal residual on the unmeasured packets. Hadamard output endpoints are fresh
and distinct from their consumed inputs. -/
def propagatedDecoderOutputs {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) :
    Fin 3 → Fin 14 → Pad ι :=
  fun r j => if (r,j) ∈ decoderHadamards then ⟨0, 0⟩ else decodePacketPads (p r) j

/-- Addition of physical Pauli labels describes their composition up to a global phase. -/
def addPhysicalPads {ι : Type*} (p q : Pad ι) : Pad ι :=
  ⟨p.x + q.x, p.z + q.z⟩

/-- Exact product underlying the effective measured Pauli history. -/
theorem composedPhysicalPaulis {ι Ref : Type*} [Fintype ι] (p q : Pad ι)
    (ψ : BinaryWord ι → Ref → ℂ) (a : BinaryWord ι) (r : Ref) :
    encrypt (Equiv.refl ι) p (encrypt (Equiv.refl ι) q ψ) a r =
      sign (p.z ⬝ᵥ q.x) * encrypt (Equiv.refl ι) (addPhysicalPads p q) ψ a r := by
  have he := GardenHose.frame_merge (p.z, p.x) (q.z, q.x) ψ a r
  exact he

end QSampVerif.TriorthogonalCCZ
