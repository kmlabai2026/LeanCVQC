import Theorems.Lem_QSampVerif_TriorthogonalSyndromeWord
import Theorems.Lem_QSampVerif_TriorthogonalHonestTransversal
import Theorems.Lem_QSampVerif_TriorthogonalHonestSyndrome
import Theorems.Lem_QSampVerif_HonestAuthenticatedRegister

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary
open scoped Matrix Classical

/-- Keep the original 42 live data wires and put the syndrome ancillas in their two
actual measurement families. This equivalence is used for both bits and reports. -/
def syndromeRegisterBasis (A : Type*) :
    (Fin 78 → A) ≃ (Fin 42 → A) × ((Fin 3 → Fin 3 → A) × (Fin 3 → Fin 9 → A)) :=
  ((Equiv.arrowCongr syndromeSites.symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ A)).trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl A)).prodCongr
        ((Equiv.sumArrowEquivProdArrow _ _ A).trans ((Equiv.curry _ _ A).prodCongr (Equiv.curry _ _ A))))

private theorem chart_data {A : Type*} (a : Fin 78 → A) (r : Fin 3) (i : Fin 14) :
    (syndromeRegisterBasis A a).1 (transversalAddress i r) = a (syndromeDataSite r i) := by
  change a (syndromeSites (.inl (finProdFinEquiv.symm (transversalAddress i r)))) = _
  simp [transversalAddress,syndromeDataSite]

private theorem chart_x {A : Type*} (a : Fin 78 → A) (r c : Fin 3) :
    (syndromeRegisterBasis A a).2.1 r c = a (syndromeXSite r c) := rfl

private theorem chart_z {A : Type*} (a : Fin 78 → A) (r : Fin 3) (c : Fin 9) :
    (syndromeRegisterBasis A a).2.2 r c = a (syndromeZSite r c) := rfl

/-- The exact data key table after reordering to the original 42-wire register. -/
def syndromeDataKeys {v : ℕ} (k : RegisterKeys v 78) : RegisterKeys v 42 :=
  (syndromeRegisterBasis (Pad (Positions v)) k).1

/-- The original measured-pad tables, in Z-then-X report order. -/
def syndromeReportKeys {v : ℕ} (k : RegisterKeys v 78) : SyndromeRegisters (Pad (Positions v)) :=
  ((syndromeRegisterBasis (Pad (Positions v)) k).2.2, (syndromeRegisterBasis (Pad (Positions v)) k).2.1)

private noncomputable def plusKet (b : Bool) (_ : Unit) : ℂ := hadamard b false
private def zeroKet (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1

/-- Prepared syndrome product with arbitrary coherent live data amplitudes. -/
noncomputable def initializedSyndromeState {Ref : Type*} (φ : Qubits 42 → Ref → ℂ) (a : Qubits 78) (r : Ref) : ℂ :=
  let q := syndromeRegisterBasis Bool a
  φ q.1 r * (∏ j : Fin 3, ∏ c : Fin 3, plusKet (q.2.1 j c) ()) *
    (∏ j : Fin 3, ∏ c : Fin 9, zeroKet (q.2.2 j c) ())

private theorem syndromeKernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (a : RegisterBasis v 78) (b : Qubits 78) :
    let A := syndromeRegisterBasis (Report v) a
    let B := syndromeRegisterBasis Bool b
    let K := syndromeRegisterBasis (Pad (Positions v)) k
    (∏ j, cipherBasis v π (k j) (b j) (a j)) =
      (∏ j : Fin 42, cipherBasis v π (K.1 j) (B.1 j) (A.1 j)) *
      (∏ j : Fin 3, ∏ c : Fin 3, cipherBasis v π (K.2.1 j c) (B.2.1 j c) (A.2.1 j c)) *
      (∏ j : Fin 3, ∏ c : Fin 9, cipherBasis v π (K.2.2 j c) (B.2.2 j c) (A.2.2 j c)) := by
  dsimp only
  let f (j : Fin 78) := cipherBasis v π (k j) (b j) (a j)
  let A := syndromeRegisterBasis (Report v) a
  let B := syndromeRegisterBasis Bool b
  let K := syndromeRegisterBasis (Pad (Positions v)) k
  let D (j : Fin 42) := cipherBasis v π (K.1 j) (B.1 j) (A.1 j)
  let X (j : Fin 3) (c : Fin 3) := cipherBasis v π (K.2.1 j c) (B.2.1 j c) (A.2.1 j c)
  let Z (j : Fin 3) (c : Fin 9) := cipherBasis v π (K.2.2 j c) (B.2.2 j c) (A.2.2 j c)
  have hSite : (∏ j, f j) =
      (∏ s : Fin 3 × Fin 14, f (syndromeSites (.inl s))) *
        ((∏ s : Fin 3 × Fin 3, f (syndromeSites (.inr (.inl s)))) *
          ∏ s : Fin 3 × Fin 9, f (syndromeSites (.inr (.inr s)))) := by
    rw [← Equiv.prod_comp syndromeSites f, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hD : (∏ s : Fin 3 × Fin 14, f (syndromeSites (.inl s))) = ∏ j, D j := by
    refine (Finset.prod_congr rfl (fun s _ => ?_)).trans
      (Equiv.prod_comp (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42) D)
    rcases s with ⟨j,c⟩
    change f (syndromeDataSite j c) =
      cipherBasis v π (K.1 (transversalAddress c j)) (B.1 (transversalAddress c j)) (A.1 (transversalAddress c j))
    simp only [K, B, A, chart_data, f]
  have hX : (∏ s : Fin 3 × Fin 3, f (syndromeSites (.inr (.inl s)))) = ∏ j, ∏ c, X j c := by
    rw [Fintype.prod_prod_type]
    rfl
  have hZ : (∏ s : Fin 3 × Fin 9, f (syndromeSites (.inr (.inr s)))) = ∏ j, ∏ c, Z j c := by
    rw [Fintype.prod_prod_type]
    rfl
  change (∏ j, f j) = (∏ j, D j) * (∏ j, ∏ c, X j c) * ∏ j, ∏ c, Z j c
  rw [hSite,hD,hX,hZ,mul_assoc]

private theorem sumThreeFactors {T A B C : Type*} [Fintype T] [Fintype A] [Fintype B] [Fintype C]
    (e : T ≃ A × B × C) (D : A → ℂ) (X : B → ℂ) (Z : C → ℂ) :
    (∑ b, D (e b).1 * X (e b).2.1 * Z (e b).2.2) =
      (∑ d, D d) * (∑ x, X x) * (∑ z, Z z) := by
  exact (Equiv.sum_comp e (fun b => D b.1 * X b.2.1 * Z b.2.2)).trans (by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul])

/-- Separate the physical encoding of each independently initialized syndrome
ancilla from the live ciphertext, in the actual 78-wire register. -/
theorem initializedSyndrome_cipher_product {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (φ : Qubits 42 → Ref → ℂ) (a : RegisterBasis v 42)
    (x : Fin 3 → Fin 3 → Report v) (z : Fin 3 → Fin 9 → Report v) (r : Ref) :
    encodeRegister v 78 π k (initializedSyndromeState φ)
      ((syndromeRegisterBasis (Report v)).symm (a,x,z)) r =
      encodeRegister v 42 π (syndromeDataKeys k) φ a r *
        (∏ j : Fin 3, ∏ c : Fin 3, encrypt π ((syndromeReportKeys k).2 j c)
          (encodeWithTraps v plusKet) (x j c) ()) *
        (∏ j : Fin 3, ∏ c : Fin 9, encrypt π ((syndromeReportKeys k).1 j c)
          (encodeWithTraps v zeroKet) (z j c) ()) := by
  classical
  let S := syndromeRegisterBasis Bool
  let key := syndromeRegisterBasis (Pad (Positions v)) k
  let physical := (syndromeRegisterBasis (Report v)).symm (a,x,z)
  have hCipher (b : Qubits 78) : (∏ j, cipherBasis v π (k j) (b j) (physical j)) =
      (∏ j : Fin 42, cipherBasis v π (key.1 j) ((S b).1 j) (a j)) *
      (∏ j : Fin 3, ∏ c : Fin 3, cipherBasis v π (key.2.1 j c) ((S b).2.1 j c) (x j c)) *
      (∏ j : Fin 3, ∏ c : Fin 9, cipherBasis v π (key.2.2 j c) ((S b).2.2 j c) (z j c)) := by
    simpa only [physical, Equiv.apply_symm_apply] using syndromeKernel v π k physical b
  let X (b : Fin 3 → Fin 3 → Bool) := ∏ j : Fin 3, ∏ c : Fin 3,
    cipherBasis v π (key.2.1 j c) (b j c) (x j c) * plusKet (b j c) ()
  let Z (b : Fin 3 → Fin 9 → Bool) := ∏ j : Fin 3, ∏ c : Fin 9,
    cipherBasis v π (key.2.2 j c) (b j c) (z j c) * zeroKet (b j c) ()
  have hx : (∑ b, X b) = ∏ j : Fin 3, ∏ c : Fin 3,
      encrypt π ((syndromeReportKeys k).2 j c) (encodeWithTraps v plusKet) (x j c) () := by
    unfold X
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 3 → Bool) =>
      ∏ c : Fin 3, cipherBasis v π (key.2.1 j c) (w c) (x j c) * plusKet (w c) ())]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Fintype.prod_sum (fun (c : Fin 3) (b : Bool) =>
      cipherBasis v π (key.2.1 j c) b (x j c) * plusKet b ())]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact cipherBasis_sum v π (key.2.1 j c) (x j c) (fun b => plusKet b ())
  have hz : (∑ b, Z b) = ∏ j : Fin 3, ∏ c : Fin 9,
      encrypt π ((syndromeReportKeys k).1 j c) (encodeWithTraps v zeroKet) (z j c) () := by
    unfold Z
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 9 → Bool) =>
      ∏ c : Fin 9, cipherBasis v π (key.2.2 j c) (w c) (z j c) * zeroKet (w c) ())]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Fintype.prod_sum (fun (c : Fin 9) (b : Bool) =>
      cipherBasis v π (key.2.2 j c) b (z j c) * zeroKet b ())]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact cipherBasis_sum v π (key.2.2 j c) (z j c) (fun b => zeroKet b ())
  let D (b : Qubits 42) := (∏ j, cipherBasis v π (key.1 j) (b j) (a j)) * φ b r
  have hK (b : Qubits 78) :
      (∏ j, cipherBasis v π (k j) (b j) (physical j)) * initializedSyndromeState φ b r =
        D (S b).1 * X (S b).2.1 * Z (S b).2.2 := by
    rw [hCipher]
    unfold initializedSyndromeState X Z D
    simp only [Finset.prod_mul_distrib]
    ring
  unfold encodeRegister
  refine (Finset.sum_congr rfl (fun b _ => hK b)).trans ?_
  rw [sumThreeFactors S D X Z, hx, hz]
  rfl

/-- The full simultaneous physical syndrome read: all nine X rows are
Fourier-transformed independently, and the 27 Z rows are read literally. -/
noncomputable def physicalSyndromeRead {Ref : Type*} {v : ℕ}
    (ψ : RegisterBasis v 78 → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (a : RegisterBasis v 42) (r : Ref) : ℂ :=
  ∑ x : Fin 3 → Fin 3 → Report v,
    (∏ j : Fin 3, ∏ c : Fin 3, plusTrapScale (Positions v) * sign (raw.2 j c ⬝ᵥ x j c)) *
      ψ ((syndromeRegisterBasis (Report v)).symm (a,x,raw.1)) r

/-- On independently prepared honest syndrome ancillas the complete physical
read factors exactly from the live data and preserves all reference amplitudes. -/
theorem physicalSyndromeRead_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (φ : Qubits 42 → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (a : RegisterBasis v 42) (r : Ref) :
    physicalSyndromeRead (encodeRegister v 78 π k (initializedSyndromeState φ)) raw a r =
      referenceSyndromeAmplitude v π (syndromeReportKeys k) (zeroSyndromePads v) raw *
        encodeRegister v 42 π (syndromeDataKeys k) φ a r := by
  let kp := syndromeReportKeys k
  let X (j c : Fin 3) (b : Report v) :=
    plusTrapScale (Positions v) * sign (raw.2 j c ⬝ᵥ b) *
      encrypt π (kp.2 j c) (encodeWithTraps v plusKet) b ()
  let Z := ∏ j : Fin 3, ∏ c : Fin 9, encrypt π (kp.1 j c)
    (encodeWithTraps v zeroKet) (raw.1 j c) ()
  let data := encodeRegister v 42 π (syndromeDataKeys k) φ a r
  have hx (j c : Fin 3) : (∑ b, X j c b) =
      TrapCode.fourier (encrypt π (kp.2 j c) (encodeWithTraps v plusKet)) (raw.2 j c) () := by
    unfold X TrapCode.fourier
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hX : (∑ b : Fin 3 → Fin 3 → Report v, ∏ j : Fin 3, ∏ c : Fin 3, X j c (b j c)) =
      ∏ j : Fin 3, ∏ c : Fin 3,
        TrapCode.fourier (encrypt π (kp.2 j c) (encodeWithTraps v plusKet)) (raw.2 j c) () := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 3 → Report v) => ∏ c : Fin 3, X j c (w c))]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Fintype.prod_sum (X j)]
    exact Finset.prod_congr rfl (fun c _ => hx j c)
  unfold physicalSyndromeRead
  simp only [initializedSyndrome_cipher_product]
  calc
    _ = (∑ b : Fin 3 → Fin 3 → Report v, ∏ j : Fin 3, ∏ c : Fin 3, X j c (b j c)) * (Z * data) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [X, Finset.prod_mul_distrib]
      unfold Z data
      ring
    _ = _ := by
      rw [hX]
      unfold referenceSyndromeAmplitude zeroSyndromePads
      simp only [add_zero, zero_dotProduct, dotProduct_zero, PauliBinary.sign, if_true, one_mul]
      let F := ∏ j : Fin 3, ∏ c : Fin 3,
        TrapCode.fourier (encrypt π (kp.2 j c) (encodeWithTraps v plusKet)) (raw.2 j c) ()
      change F * (Z * data) = (Z * F) * data
      ring

private theorem bit_symm_zero_iff (b : Bool) : (if b then (1 : ZMod 2) else 0) = 0 ↔ b = false := by decide +revert

private theorem initializedSyndrome_honest_state {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ) :
    initializedSyndromeState (fun a r => encodeThree ψ (transversalBasis a) r) =
      syndromeRegisterState (fun p _ z r =>
        if z = 0 then ((hadamard false false) ^ 9) * nativeOuterEncoding ψ p r else 0) := by
  classical
  funext a r
  let q := syndromeRegisterBasis Bool a
  let w := (bitsEquiv 78).symm a
  let p := fun j i => w (syndromeDataSite j i)
  let z := fun j i => w (syndromeZSite j i)
  have hd : transversalBasis q.1 = (p 0,p 1,p 2) := by
    have h (j : Fin 3) : (fun i => (bitsEquiv 42).symm q.1 (transversalAddress i j)) = p j := by
      funext i
      change (if q.1 (transversalAddress i j) then 1 else 0) =
        (if a (syndromeDataSite j i) then 1 else 0)
      rw [chart_data]
    exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
  have hz (j : Fin 3) (c : Fin 9) : z j c = 0 ↔ q.2.2 j c = false := by
    change (if a (syndromeZSite j c) then (1 : ZMod 2) else 0) = 0 ↔
      (syndromeRegisterBasis Bool a).2.2 j c = false
    rw [chart_z]
    exact bit_symm_zero_iff _
  have hx (j c : Fin 3) : plusKet (q.2.1 j c) () = hadamard false false := by
    unfold plusKet hadamard
    simp only [Matrix.of_apply, Bool.and_false]
  unfold initializedSyndromeState syndromeRegisterState
  change encodeThree ψ (transversalBasis q.1) r *
      (∏ j : Fin 3, ∏ c : Fin 3, plusKet (q.2.1 j c) ()) *
      (∏ j : Fin 3, ∏ c : Fin 9, zeroKet (q.2.2 j c) ()) =
    if z = 0 then (hadamard false false)^9 * nativeOuterEncoding ψ p r else 0
  have hP : (∏ j : Fin 3, ∏ c : Fin 3, plusKet (q.2.1 j c) ()) = (hadamard false false)^9 := by
    simp only [hx, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hP,hd]
  by_cases h : z = 0
  · rw [if_pos h]
    have hq (j : Fin 3) (c : Fin 9) : q.2.2 j c = false := (hz j c).mp (congrFun (congrFun h j) c)
    simp only [hq, zeroKet, Bool.false_eq_true, if_false, Finset.prod_const_one, mul_one]
    exact mul_comm _ _
  · rw [if_neg h]
    have he : ∃ j c, z j c ≠ 0 := by
      by_contra! hh
      exact h (funext fun j => funext (hh j))
    obtain ⟨j,c,hc⟩ := he
    have hq : q.2.2 j c = true := by
      cases he : q.2.2 j c
      · exact (hc ((hz j c).mpr he)).elim
      · rfl
    have hcZ : zeroKet (q.2.2 j c) () = 0 := by simp [zeroKet,hq]
    have hr : (∏ c : Fin 9, zeroKet (q.2.2 j c) ()) = 0 := Finset.prod_eq_zero (Finset.mem_univ c) hcZ
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hr, mul_zero]

/-- The source's ideal three-block data and independently prepared
ancillas are fixed by the literal clear syndrome CNOT network. -/
theorem runSyndromeCipher_clearHonest {Ref : Type*} (v : ℕ) (ψ : Blocks Logical → Ref → ℂ) :
    let φ := fun b r => encodeThree ψ (transversalBasis b) r
    let D := encodeRegister v 78 (Equiv.refl _) (fun _ => ⟨0,0⟩) (initializedSyndromeState φ)
    runSyndromeCipher D = D := by
  dsimp only
  rw [initializedSyndrome_honest_state,runSyndromeCipher_honest,runSyndromeKeys_zero]

/-- Literal physical extraction followed by all strict ancilla reads gives
the exact scalar-weighted authenticated post-injection data state. -/
theorem runHonestSyndromeRead_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 78) (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v))
    (a : RegisterBasis v 42) (r : Ref) :
    let φ := fun b r => encodeThree ψ (transversalBasis b) r
    let newKeys := runSyndromeKeys k
    physicalSyndromeRead (runSyndromeCipher (encodeRegister v 78 π k (initializedSyndromeState φ))) raw a r =
      referenceSyndromeAmplitude v π (syndromeReportKeys newKeys) (zeroSyndromePads v) raw *
        encodeRegister v 42 π (syndromeDataKeys newKeys) φ a r := by
  dsimp only
  rw [initializedSyndrome_honest_state, runSyndromeCipher_honest, ← initializedSyndrome_honest_state]
  exact physicalSyndromeRead_factor π _ _ raw a r


/-- Combine the current data keys and independent ancillary preparation keys
in the original physical register layout. -/
def interleaveSyndromeKeys {v : ℕ} (k : RegisterKeys v 42)
    (aux : SyndromeRegisters (Pad (Positions v))) : RegisterKeys v 78 :=
  (syndromeRegisterBasis (Pad (Positions v))).symm (k,aux.2,aux.1)

private theorem interleaveSyndromeDataKeys {v : ℕ} (k : RegisterKeys v 42)
    (aux : SyndromeRegisters (Pad (Positions v))) : syndromeDataKeys (interleaveSyndromeKeys k aux) = k := by
  unfold syndromeDataKeys interleaveSyndromeKeys
  rw [Equiv.apply_symm_apply]

/-- The actual tensor initializer applied to arbitrary live physical
ciphertext and the independently prepared ancilla ciphertexts. -/
noncomputable def appendSyndromeCipher {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (aux : SyndromeRegisters (Pad (Positions v))) (f : RegisterBasis v 42 → Ref → ℂ)
    (a : RegisterBasis v 78) (r : Ref) : ℂ :=
  let b := syndromeRegisterBasis (Report v) a
  f b.1 r *
    (∏ j : Fin 3, ∏ c : Fin 3, encrypt π (aux.2 j c) (encodeWithTraps v plusKet) (b.2.1 j c) ()) *
    (∏ j : Fin 3, ∏ c : Fin 9, encrypt π (aux.1 j c) (encodeWithTraps v zeroKet) (b.2.2 j c) ())

private theorem appendSyndromeCipher_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (aux : SyndromeRegisters (Pad (Positions v))) (φ : Qubits 42 → Ref → ℂ) :
    appendSyndromeCipher π aux (encodeRegister v 42 π k φ) =
      encodeRegister v 78 π (interleaveSyndromeKeys k aux) (initializedSyndromeState φ) := by
  funext a r
  obtain ⟨⟨b,x,z⟩,rfl⟩ := (syndromeRegisterBasis (Report v)).symm.surjective a
  rw [initializedSyndrome_cipher_product, interleaveSyndromeDataKeys]
  unfold appendSyndromeCipher syndromeReportKeys interleaveSyndromeKeys
  simp only [Equiv.apply_symm_apply]

/-- Keep the exact 42 data keys after physical extraction and strict ancilla
checks, with the original raw syndrome reports unaltered. -/
noncomputable def honestSyndromeStep {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (aux : SyndromeRegisters (Pad (Positions v))) (key : RegisterKeys v 42)
    (f : RegisterBasis v 42 → Ref → ℂ) (raw : SyndromeRegisters (Report v)) :
    Option (RegisterKeys v 42 × (RegisterBasis v 42 → Ref → ℂ)) :=
  let next := runSyndromeKeys (interleaveSyndromeKeys key aux)
  if zeroSyndromeAccepted v π (syndromeReportKeys next) raw then
    some (syndromeDataKeys next, physicalSyndromeRead (runSyndromeCipher (appendSyndromeCipher π aux f)) raw)
  else none

/-- The honest measured stage returns the scalar-weighted authenticated
post-injection state with its exact surviving keys. -/
theorem honestSyndromeStep_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (aux : SyndromeRegisters (Pad (Positions v))) (key : RegisterKeys v 42)
    (ψ : Blocks Logical → Ref → ℂ) (raw : SyndromeRegisters (Report v)) :
    let φ := fun b r => encodeThree ψ (transversalBasis b) r
    let next := runSyndromeKeys (interleaveSyndromeKeys key aux)
    let readKeys := syndromeReportKeys next
    let coeff := referenceSyndromeAmplitude v π readKeys (zeroSyndromePads v) raw
    honestSyndromeStep π aux key (encodeRegister v 42 π key φ) raw =
      if zeroSyndromeAccepted v π readKeys raw then
        some (syndromeDataKeys next, coeff • encodeRegister v 42 π (syndromeDataKeys next) φ)
      else none := by
  classical
  dsimp only
  unfold honestSyndromeStep
  dsimp only
  rw [appendSyndromeCipher_factor]
  have h := funext (fun a : RegisterBasis v 42 => funext (fun r : Ref =>
    runHonestSyndromeRead_factor π (interleaveSyndromeKeys key aux) ψ raw a r))
  rw [h]
  rfl

/-- The measured syndrome stage accepts with total coefficient weight one,
including every valid original report and with no conditional resampling. -/
theorem honestSyndromeStep_totalWeight {v : ℕ} (π : Equiv.Perm (Positions v))
    (aux : SyndromeRegisters (Pad (Positions v))) (key : RegisterKeys v 42) :
    let next := runSyndromeKeys (interleaveSyndromeKeys key aux)
    let readKeys := syndromeReportKeys next
    (∑ raw, if zeroSyndromeAccepted v π readKeys raw then
      ‖referenceSyndromeAmplitude v π readKeys (zeroSyndromePads v) raw‖ ^ 2 else 0) = 1 := by
  classical
  dsimp only
  let k' := syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys key aux))
  refine (Finset.sum_congr rfl (fun raw _ => ?_)).trans (honestSyndrome_weight v π k')
  split
  · rfl
  · rw [honestSyndrome_reject_zero _ _ _ _ (by assumption), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end QSampVerif.TriorthogonalCCZ
