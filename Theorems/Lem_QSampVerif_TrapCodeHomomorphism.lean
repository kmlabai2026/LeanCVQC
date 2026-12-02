import Definitions.QSampVerif_CSSCodespace

set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

abbrev BinaryWord (ι : Type*) := ι → ZMod 2

/-- The two binary masks of the pad `X^x Z^z` on a ciphertext register. -/
structure Pad (ι : Type*) where
  x : BinaryWord ι
  z : BinaryWord ι

private theorem word_add_self {ι : Type*} (x : BinaryWord ι) : x + x = 0 := by
  have h : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun i => h (x i)

/-- Decode the computational-basis label by removing its X mask and undoing the wire permutation. -/
def rawZIndex {ι : Type*} (π : Equiv.Perm ι) (p : Pad ι) (a : BinaryWord ι) : BinaryWord ι :=
  (a + p.x) ∘ π

/-- Apply the permuted Pauli encryption to an amplitude vector with a reference register. -/
noncomputable def encrypt {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p : Pad ι)
    (ψ : BinaryWord ι → Ref → ℂ) (a : BinaryWord ι) (r : Ref) : ℂ :=
  sign (p.z ⬝ᵥ (a + p.x)) * ψ (rawZIndex π p a) r

/-- Independently pad two jointly distributed quantum registers, using the same permutation. -/
noncomputable def encryptPair {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p q : Pad ι)
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) : ℂ :=
  sign (p.z ⬝ᵥ (a + p.x) + q.z ⬝ᵥ (b + q.x)) * ψ (rawZIndex π p a) (rawZIndex π q b) r

/-- Coordinatewise CNOT, viewed as an operation on joint amplitudes. -/
def cnot {ι Ref : Type*} (φ : BinaryWord ι → BinaryWord ι → Ref → ℂ)
    (a b : BinaryWord ι) (r : Ref) : ℂ :=
  φ a (b + a) r

/-- The key update `(x₁,x₂+x₁,z₁+z₂,z₂)` from Section 9. -/
def cnotPadUpdate {ι : Type*} (p q : Pad ι) : Pad ι × Pad ι :=
  (⟨p.x, p.z + q.z⟩, ⟨q.x + p.x, q.z⟩)

/-- The homomorphic CNOT key update is exact on arbitrary entangled two-block amplitudes. -/
theorem cnot_encryptPair {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm ι) (p q : Pad ι)
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : BinaryWord ι) (r : Ref) :
    cnot (encryptPair π p q ψ) a b r =
      encryptPair π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (cnot ψ) a b r := by
  have hWord : (b + (q.x + p.x)) + (a + p.x) = (b + a) + q.x := by
    calc
      _ = ((b + a) + q.x) + (p.x + p.x) := by abel
      _ = _ := by rw [word_add_self, add_zero]
  have hMask : (p.z + q.z) ⬝ᵥ (a + p.x) + q.z ⬝ᵥ (b + (q.x + p.x)) =
      p.z ⬝ᵥ (a + p.x) + q.z ⬝ᵥ ((b + a) + q.x) := by
    rw [← hWord, add_dotProduct, dotProduct_add q.z (b + (q.x + p.x)) (a + p.x)]
    abel
  simp only [cnot, encryptPair, cnotPadUpdate, rawZIndex, hMask]
  suffices hIndex : ((b + (q.x + p.x)) ∘ π) + ((a + p.x) ∘ π) =
      (((b + a) + q.x) ∘ π) by rw [hIndex]
  change ((b + (q.x + p.x)) + (a + p.x)) ∘ π = _
  rw [hWord]

/-- One trap-code block has a data part, a zero-trap part, and a plus-trap part. -/
abbrev Block (ι : Type*) := BinaryWord (Fin 3 × ι)

def dataPart {ι : Type*} (a : Block ι) : BinaryWord ι := fun i => a (0, i)

def zeroTraps {ι : Type*} (a : Block ι) : Prop := ∀ i, a (1, i) = 0

/-- The computational-basis amplitude of the independent plus-trap part. -/
noncomputable def plusTrapScale (ι : Type*) [Fintype ι] : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card ι

/-- Append the two ideal trap registers on each of two entangled encoded data blocks. -/
noncomputable def attachTrapsPair {ι Ref : Type*} [Fintype ι]
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : Block ι) (r : Ref) : ℂ :=
  open Classical in if zeroTraps a ∧ zeroTraps b
    then plusTrapScale ι ^ 2 * ψ (dataPart a) (dataPart b) r else 0

theorem cnot_attachTrapsPair {ι Ref : Type*} [Fintype ι]
    (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ) (a b : Block ι) (r : Ref) :
    cnot (attachTrapsPair ψ) a b r = attachTrapsPair (cnot ψ) a b r := by
  classical
  unfold cnot attachTrapsPair
  by_cases ha : zeroTraps a
  · have hZero : zeroTraps (b + a) ↔ zeroTraps b := by
      have hAt (i : ι) : a (1, i) = 0 := ha i
      simp only [zeroTraps, Pi.add_apply, hAt, add_zero]
    rw [hZero]
    rfl
  · simp [ha]

/-- A transversal CNOT preserves the ideal trap registers and updates the two keys. -/
theorem homomorphicCNOT_traps {ι Ref : Type*} [Fintype ι] (π : Equiv.Perm (Fin 3 × ι))
    (p q : Pad (Fin 3 × ι)) (ψ : BinaryWord ι → BinaryWord ι → Ref → ℂ)
    (a b : Block ι) (r : Ref) :
    cnot (encryptPair π p q (attachTrapsPair ψ)) a b r =
      encryptPair π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2 (attachTrapsPair (cnot ψ)) a b r := by
  have hFun : cnot (attachTrapsPair ψ) = attachTrapsPair (cnot ψ) := by
    funext a b r
    exact cnot_attachTrapsPair ψ a b r
  rw [cnot_encryptPair, hFun]

/-- Unpad a raw computational-basis report, check the zero traps, then strictly decode. -/
noncomputable def decodeRawZ {ι : Type*} (decode : BinaryWord ι → Option Bool)
    (π : Equiv.Perm (Fin 3 × ι)) (p : Pad (Fin 3 × ι)) (raw : Block ι) : Option Bool :=
  open Classical in
  let a := rawZIndex π p raw
  if zeroTraps a then decode (dataPart a) else none

/-- The encoded one-qubit state with ideal traps, in computational-basis amplitudes. -/
noncomputable def encodeWithTraps {Ref : Type*} (v : ℕ) (ψ : Bool → Ref → ℂ)
    (a : Block (Fin (7 ^ v))) (r : Ref) : ℂ :=
  open Classical in if zeroTraps a then plusTrapScale (Fin (7 ^ v)) *
    ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod (dataPart a)) * ψ b r else 0

/-- For a raw Z-basis outcome, an honest encrypted block has zero amplitude on rejection.
On acceptance its reference amplitude is the ideal decoded branch times a raw-report scalar. -/
theorem decodeRawZ_branch {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v)))
    (p : Pad (Fin 3 × Fin (7 ^ v))) (ψ : Bool → Ref → ℂ)
    (raw : Block (Fin (7 ^ v))) (r : Ref) :
    encrypt π p (encodeWithTraps v ψ) raw r =
      match decodeRawZ (strictDecZ (Steane.checks v)) π p raw with
      | none => 0
      | some b => sign (p.z ⬝ᵥ (raw + p.x)) * plusTrapScale (Fin (7 ^ v)) *
          CSS.logicalNormalization v * ψ b r := by
  classical
  let a := rawZIndex π p raw
  let c := dataPart a
  have hCheck : c ∈ binDual (Steane.checks v) ↔ ∀ w ∈ Steane.checks v, w ⬝ᵥ c = 0 := Iff.rfl
  have hParity : decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) = CSS.logicalParity c := by
    change decide ((fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ c = 1) =
      decide ((∑ i, c i) = 1)
    simp [dotProduct]
  unfold encrypt encodeWithTraps decodeRawZ
  dsimp only
  change sign (p.z ⬝ᵥ (raw + p.x)) *
      (if zeroTraps a then plusTrapScale (Fin (7 ^ v)) *
        ∑ b : Bool, (CSS.logicalState v b).ofLp (bitsOfZMod c) * ψ b r else 0) =
    match (if zeroTraps a then strictDecZ (Steane.checks v) c else none) with
    | none => 0
    | some b => sign (p.z ⬝ᵥ (raw + p.x)) * plusTrapScale (Fin (7 ^ v)) *
        CSS.logicalNormalization v * ψ b r
  by_cases ht : zeroTraps a
  · rw [if_pos ht, if_pos ht]
    by_cases hCode : c ∈ binDual (Steane.checks v)
    · rw [strictDecZ, if_pos (hCheck.mp hCode), hParity]
      simp only [CSS.logicalState_amplitude, hCode, true_and, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
    · rw [strictDecZ, if_neg (hCheck.not.mp hCode)]
      simp only [CSS.logicalState_amplitude, hCode, false_and, if_false, zero_mul,
        Finset.sum_const_zero, mul_zero]
  · rw [if_neg ht, if_neg ht, mul_zero]


private theorem bitsOfZMod_add {n : ℕ} (u v : BinaryWord (Fin n)) :
    bitsOfZMod (u + v) = fun i => xor (bitsOfZMod u i) (bitsOfZMod v i) := by
  have h : ∀ a b : ZMod 2, decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
    decide
  exact funext fun i => h (u i) (v i)

private theorem act_transversalCNOT_binary {n : ℕ}
    (φ : EuclideanSpace ℂ (Qubits n × Qubits n)) (a b : BinaryWord (Fin n)) :
    (act (transversalCNOT n) φ).ofLp (bitsOfZMod a, bitsOfZMod b) =
      φ.ofLp (bitsOfZMod a, bitsOfZMod (b + a)) := by
  change (∑ p, transversalCNOT n (bitsOfZMod a, bitsOfZMod b) p * φ.ofLp p) = _
  have hEntry (p : Qubits n × Qubits n) :
      transversalCNOT n (bitsOfZMod a, bitsOfZMod b) p =
        if p = (bitsOfZMod a, bitsOfZMod (b + a)) then 1 else 0 := by
    obtain ⟨p, q⟩ := p
    obtain ⟨u, rfl⟩ := (bitsEquiv n).surjective p
    obtain ⟨v, rfl⟩ := (bitsEquiv n).surjective q
    simp only [bitsEquiv_apply, transversalCNOT, Matrix.of_apply, ← bitsOfZMod_add]
    apply if_congr _ rfl rfl
    simp only [← bitsEquiv_apply, Prod.mk.injEq, Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      rw [h, add_assoc, word_add_self, add_zero]
    · rintro ⟨rfl, rfl⟩
      simp only [true_and, add_assoc, word_add_self, add_zero]
  simp only [hEntry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Encode an arbitrary two-qubit vector in the two independently encoded Steane blocks. -/
noncomputable def encodeSteanePair (v : ℕ) (ψ : Bool × Bool → ℂ) :
    EuclideanSpace ℂ (Qubits (7 ^ v) × Qubits (7 ^ v)) :=
  ∑ p : Bool × Bool, ψ p • tensorVec (CSS.logicalState v p.1) (CSS.logicalState v p.2)

private def logicalCnot : Bool × Bool ≃ Bool × Bool where
  toFun p := (p.1, xor p.1 p.2)
  invFun p := (p.1, xor p.1 p.2)
  left_inv p := by rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv p := by rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

/-- The verified Steane basis identity for CNOT extends to general two-qubit vectors. -/
theorem transversalCNOT_encodeSteanePair (v : ℕ) (ψ : Bool × Bool → ℂ) :
    act (transversalCNOT (7 ^ v)) (encodeSteanePair v ψ) =
      encodeSteanePair v (fun p => ψ (p.1, xor p.1 p.2)) := by
  let T := Matrix.toEuclideanCLM (n := Qubits (7 ^ v) × Qubits (7 ^ v)) (𝕜 := ℂ) (transversalCNOT (7 ^ v))
  change T (∑ p : Bool × Bool, ψ p • tensorVec (CSS.logicalState v p.1) (CSS.logicalState v p.2)) = _
  rw [map_sum]
  simp only [map_smul]
  have hLocal (p : Bool × Bool) : T (tensorVec (CSS.logicalState v p.1) (CSS.logicalState v p.2)) =
      tensorVec (CSS.logicalState v p.1) (CSS.logicalState v (xor p.1 p.2)) :=
    CSS.logicalState_CNOT v p.1 p.2
  simp only [hLocal, encodeSteanePair]
  refine Fintype.sum_equiv logicalCnot _ _ ?_
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- The joint encoded data amplitudes, leaving an arbitrary reference register alone. -/
noncomputable def steanePairAmplitude {Ref : Type*} (v : ℕ) (ψ : Bool × Bool → Ref → ℂ)
    (a b : BinaryWord (Fin (7 ^ v))) (r : Ref) : ℂ :=
  (encodeSteanePair v (fun p => ψ p r)).ofLp (bitsOfZMod a, bitsOfZMod b)

theorem cnot_steanePairAmplitude {Ref : Type*} (v : ℕ) (ψ : Bool × Bool → Ref → ℂ) :
    cnot (steanePairAmplitude v ψ) =
      steanePairAmplitude v (fun p r => ψ (p.1, xor p.1 p.2) r) := by
  funext a b r
  have h := congrArg (fun s : EuclideanSpace ℂ (Qubits (7 ^ v) × Qubits (7 ^ v)) =>
    s.ofLp (bitsOfZMod a, bitsOfZMod b)) (transversalCNOT_encodeSteanePair v (fun p => ψ p r))
  simpa only [act_transversalCNOT_binary, steanePairAmplitude, cnot] using h

/-- Section 9's CNOT implements the ideal logical gate under the two updated trap-code keys,
including when the logical inputs are entangled with a reference. -/
theorem homomorphicCNOT_encoded {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p q : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool × Bool → Ref → ℂ) (a b : Block (Fin (7 ^ v))) (r : Ref) :
    cnot (encryptPair π p q (attachTrapsPair (steanePairAmplitude v ψ))) a b r =
      encryptPair π (cnotPadUpdate p q).1 (cnotPadUpdate p q).2
        (attachTrapsPair (steanePairAmplitude v (fun s t => ψ (s.1, xor s.1 s.2) t))) a b r := by
  rw [homomorphicCNOT_traps, cnot_steanePairAmplitude]

end QSampVerif.TrapCode
