import Mathlib

set_option autoImplicit false

namespace QSampVerif

/-- Local normal-form exponents in the extended Pauli group of Holler–Natarajan. -/
structure ExtendedPauliLetter where
  x : Bool
  g : Bool
  z : Bool
  deriving DecidableEq, Fintype

namespace ExtendedPauliLetter

def identity : ExtendedPauliLetter := ⟨false, false, false⟩

def product (a b : ExtendedPauliLetter) : ExtendedPauliLetter :=
  ⟨xor a.x b.x, xor a.g b.g, xor (xor a.z b.z) (a.g && b.x)⟩

def inverse (a : ExtendedPauliLetter) : ExtendedPauliLetter :=
  ⟨a.x, a.g, xor a.z (a.g && a.x)⟩

/-- The central phase accumulated when commuting the right-hand letters into
the order X, G, Z. The generator ω has order four. -/
def phaseTwist (a b : ExtendedPauliLetter) : ZMod 4 :=
  (2 * (a.z && b.x).toNat + 2 * (a.z && b.g).toNat +
    3 * (a.g && b.x).toNat + 2 * (a.g && b.x && b.g).toNat : ℕ)

theorem product_assoc (a b c : ExtendedPauliLetter) :
    product (product a b) c = product a (product b c) := by decide +revert

theorem product_identity (a : ExtendedPauliLetter) : product a identity = a := by decide +revert

theorem identity_product (a : ExtendedPauliLetter) : product identity a = a := by decide +revert

theorem inverse_product (a : ExtendedPauliLetter) : product a.inverse a = identity := by decide +revert

theorem phaseTwist_assoc (a b c : ExtendedPauliLetter) :
    phaseTwist a b + phaseTwist (product a b) c =
      phaseTwist b c + phaseTwist a (product b c) := by decide +revert

theorem phaseTwist_identity (a : ExtendedPauliLetter) : phaseTwist a identity = 0 := by decide +revert

theorem identity_phaseTwist (a : ExtendedPauliLetter) : phaseTwist identity a = 0 := by decide +revert

end ExtendedPauliLetter

/-- The extended Pauli group, in the canonical word `ω^p X(a) G(b) Z(c)`. -/
@[ext] structure ExtendedPauli (n : ℕ) where
  phase : ZMod 4
  word : Fin n → ExtendedPauliLetter
  deriving DecidableEq, Fintype

namespace ExtendedPauli

open ExtendedPauliLetter

instance {n : ℕ} : One (ExtendedPauli n) := ⟨⟨0, fun _ => identity⟩⟩

instance {n : ℕ} : Mul (ExtendedPauli n) where
  mul a b := ⟨a.phase + b.phase + ∑ i, phaseTwist (a.word i) (b.word i),
    fun i => product (a.word i) (b.word i)⟩

instance {n : ℕ} : Inv (ExtendedPauli n) where
  inv a := ⟨-(a.phase + ∑ i, phaseTwist ((a.word i).inverse) (a.word i)),
    fun i => (a.word i).inverse⟩

theorem card (n : ℕ) : Fintype.card (ExtendedPauli n) = 4 * 8 ^ n := by
  let e : ExtendedPauli n ≃ ZMod 4 × (Fin n → ExtendedPauliLetter) :=
    { toFun := fun a => (a.phase, a.word), invFun := fun p => ⟨p.1, p.2⟩,
      left_inv := fun a => by cases a; rfl, right_inv := fun p => by cases p; rfl }
  have hLetter : Fintype.card ExtendedPauliLetter = 8 := by decide
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, hLetter]

instance {n : ℕ} : Group (ExtendedPauli n) where
  mul_assoc a b c := by
    apply ExtendedPauli.ext
    · have hTwist :
          (∑ i, phaseTwist (a.word i) (b.word i)) +
            (∑ i, phaseTwist (product (a.word i) (b.word i)) (c.word i)) =
          (∑ i, phaseTwist (b.word i) (c.word i)) +
            (∑ i, phaseTwist (a.word i) (product (b.word i) (c.word i))) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => phaseTwist_assoc _ _ _
      change (a.phase + b.phase + ∑ i, phaseTwist (a.word i) (b.word i)) + c.phase +
          (∑ i, phaseTwist (product (a.word i) (b.word i)) (c.word i)) =
        a.phase + (b.phase + c.phase + ∑ i, phaseTwist (b.word i) (c.word i)) +
          (∑ i, phaseTwist (a.word i) (product (b.word i) (c.word i)))
      calc
        _ = a.phase + b.phase + c.phase +
            ((∑ i, phaseTwist (a.word i) (b.word i)) +
              ∑ i, phaseTwist (product (a.word i) (b.word i)) (c.word i)) := by abel
        _ = _ := by rw [hTwist]; abel
    · funext i
      exact product_assoc _ _ _
  one_mul a := by
    apply ExtendedPauli.ext
    · change 0 + a.phase + ∑ i, phaseTwist identity (a.word i) = a.phase
      simp only [identity_phaseTwist, Finset.sum_const_zero, zero_add, add_zero]
    · funext i
      exact identity_product _
  mul_one a := by
    apply ExtendedPauli.ext
    · change a.phase + 0 + ∑ i, phaseTwist (a.word i) identity = a.phase
      simp only [phaseTwist_identity, Finset.sum_const_zero, add_zero]
    · funext i
      exact product_identity _
  inv_mul_cancel a := by
    apply ExtendedPauli.ext
    · change -(a.phase + ∑ i, phaseTwist ((a.word i).inverse) (a.word i)) +
        a.phase + (∑ i, phaseTwist ((a.word i).inverse) (a.word i)) = 0
      abel
    · funext i
      exact inverse_product _

/-- A central phase, one of the four possible powers of the distinguished generator. -/
def central (n : ℕ) (p : ZMod 4) : ExtendedPauli n := ⟨p, fun _ => identity⟩

def xWord {n : ℕ} (a : Fin n → Bool) : ExtendedPauli n := ⟨0, fun i => ⟨a i, false, false⟩⟩
def gWord {n : ℕ} (a : Fin n → Bool) : ExtendedPauli n := ⟨0, fun i => ⟨false, a i, false⟩⟩
def zWord {n : ℕ} (a : Fin n → Bool) : ExtendedPauli n := ⟨0, fun i => ⟨false, false, a i⟩⟩

@[simp] theorem mul_phase {n : ℕ} (A B : ExtendedPauli n) :
    (A * B).phase = A.phase + B.phase + ∑ i, phaseTwist (A.word i) (B.word i) := rfl

@[simp] theorem mul_word {n : ℕ} (A B : ExtendedPauli n) (i : Fin n) :
    (A * B).word i = product (A.word i) (B.word i) := rfl

theorem central_commutes {n : ℕ} (p : ZMod 4) (A : ExtendedPauli n) :
    central n p * A = A * central n p := by
  apply ExtendedPauli.ext
  · change p + A.phase + (∑ i, phaseTwist identity (A.word i)) =
      A.phase + p + (∑ i, phaseTwist (A.word i) identity)
    simp only [identity_phaseTwist, phaseTwist_identity, Finset.sum_const_zero, add_zero, add_comm]
  · funext i
    exact (identity_product _).trans (product_identity _).symm

theorem central_mul {n : ℕ} (p q : ZMod 4) : central n p * central n q = central n (p + q) := by
  apply ExtendedPauli.ext
  · change p + q + (∑ _i : Fin n, phaseTwist identity identity) = p + q
    simp only [identity_phaseTwist, Finset.sum_const_zero, add_zero]
  · funext i
    rfl

theorem xWord_mul {n : ℕ} (a b : Fin n → Bool) :
    xWord a * xWord b = xWord (fun i => xor (a i) (b i)) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, xWord, phaseTwist]
  · funext i
    simp [mul_word, xWord, product]

theorem gWord_mul {n : ℕ} (a b : Fin n → Bool) :
    gWord a * gWord b = gWord (fun i => xor (a i) (b i)) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, gWord, phaseTwist]
  · funext i
    simp [mul_word, gWord, product]

theorem zWord_mul {n : ℕ} (a b : Fin n → Bool) :
    zWord a * zWord b = zWord (fun i => xor (a i) (b i)) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, zWord, phaseTwist]
  · funext i
    simp [mul_word, zWord, product]

theorem zWord_mul_xWord {n : ℕ} (a b : Fin n → Bool) :
    zWord a * xWord b = central n (∑ i, (2 * (a i && b i).toNat : ℕ)) * (xWord b * zWord a) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, mul_word, zWord, xWord, central, identity, phaseTwist]
  · funext i
    simp [mul_word, zWord, xWord, central, identity, product]

theorem zWord_mul_gWord {n : ℕ} (a b : Fin n → Bool) :
    zWord a * gWord b = central n (∑ i, (2 * (a i && b i).toNat : ℕ)) * (gWord b * zWord a) := by
  apply ExtendedPauli.ext
  · simp [mul_phase, mul_word, zWord, gWord, central, identity, phaseTwist]
  · funext i
    simp [mul_word, zWord, gWord, central, identity, product]

/-- The conjugation identity distinguishing the extended Pauli group from the
ordinary one, with the phase equal to the overlap size modulo four. -/
theorem gWord_conjugates_xWord {n : ℕ} (a b : Fin n → Bool) :
    gWord a * xWord b * gWord a =
      central n (∑ i, ((a i && b i).toNat : ZMod 4)) *
        (xWord b * zWord fun i => a i && b i) := by
  have hPhase (x y : Bool) :
      phaseTwist ⟨false, x, false⟩ ⟨y, false, false⟩ +
        phaseTwist (product ⟨false, x, false⟩ ⟨y, false, false⟩) ⟨false, x, false⟩ =
          ((x && y).toNat : ZMod 4) := by decide +revert
  have hWord (x y : Bool) :
      product (product ⟨false, x, false⟩ ⟨y, false, false⟩) ⟨false, x, false⟩ =
        product ⟨y, false, false⟩ ⟨false, false, x && y⟩ := by decide +revert
  apply ExtendedPauli.ext
  · simp only [mul_phase, mul_word, gWord, xWord, zWord, central, zero_add, add_zero, identity_phaseTwist,
      Finset.sum_const_zero, ← Finset.sum_add_distrib, hPhase]
    simp [phaseTwist]
  · funext i
    simp only [mul_word, central, gWord, xWord, zWord, identity_product]
    exact hWord _ _

/-- Every encoded element is represented by exactly its three unphased words and
its one central phase. The data representation gives uniqueness directly. -/
theorem normalForm {n : ℕ} (A : ExtendedPauli n) :
    central n A.phase * xWord (fun i => (A.word i).x) *
      gWord (fun i => (A.word i).g) * zWord (fun i => (A.word i).z) = A := by
  apply ExtendedPauli.ext
  · change A.phase + 0 + (∑ i, phaseTwist identity ⟨(A.word i).x, false, false⟩) + 0 +
      (∑ i, phaseTwist (product identity ⟨(A.word i).x, false, false⟩) ⟨false, (A.word i).g, false⟩) +
      0 + (∑ i, phaseTwist (product (product identity ⟨(A.word i).x, false, false⟩)
        ⟨false, (A.word i).g, false⟩) ⟨false, false, (A.word i).z⟩) = A.phase
    simp [identity, phaseTwist, product]
  · funext i
    change product (product (product identity ⟨(A.word i).x, false, false⟩) ⟨false, (A.word i).g, false⟩)
      ⟨false, false, (A.word i).z⟩ = A.word i
    rcases A.word i with ⟨x, g, z⟩
    simp [identity, product]

end ExtendedPauli

end QSampVerif
