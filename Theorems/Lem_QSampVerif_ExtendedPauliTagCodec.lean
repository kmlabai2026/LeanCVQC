import Theorems.Lem_QSampVerif_ExtendedPauliDilation
import Definitions.Def_QAlgorithms_Defs_Measurement

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms

/-- A central exponent is encoded low bit first. -/
def phaseTag : Qubits 2 ≃ ZMod 4 where
  toFun b := ((b 0).toNat + 2 * (b 1).toNat : ℕ)
  invFun p := ![p.val.testBit 0, p.val.testBit 1]
  left_inv := by decide
  right_inv := by decide

private def letterTracks (n : ℕ) :
    Qubits n × (Qubits n × Qubits n) ≃ (Fin n → ExtendedPauliLetter) where
  toFun x i := ⟨x.1 i, x.2.1 i, x.2.2 i⟩
  invFun w := (fun i => (w i).x, fun i => (w i).g, fun i => (w i).z)
  left_inv x := by rcases x with ⟨x, g, z⟩; rfl
  right_inv w := by
    funext i
    change (⟨(w i).x, (w i).g, (w i).z⟩ : ExtendedPauliLetter) = w i
    cases w i
    rfl

/-- The wire tracks list X, G and Z exponents in native index order. -/
def wordTag (n : ℕ) : Qubits (3 * n) ≃ (Fin n → ExtendedPauliLetter) :=
  (Equiv.cast (congrArg Qubits (by omega : 3 * n = n + (n + n)))).trans
    ((qubitsAppendEquiv n (n + n)).trans
      ((Equiv.prodCongr (Equiv.refl (Qubits n)) (qubitsAppendEquiv n n)).trans (letterTracks n)))

/-- The reversible normal-form chart of one extended-Pauli tag. -/
def normalTag (n : ℕ) : Qubits (2 + 3 * n) ≃ ExtendedPauli n :=
  (qubitsAppendEquiv 2 (3 * n)).trans
    ((Equiv.prodCongr phaseTag (wordTag n)).trans
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun g => (g.phase, g.word)
        left_inv := fun p => by cases p; rfl
        right_inv := fun g => by cases g; rfl })

/-- The order of the two group tags agrees with the regular isometry. -/
def normalTagPair (n : ℕ) : Qubits (2 * (2 + 3 * n)) ≃ ExtendedPauli n × ExtendedPauli n :=
  (Equiv.cast (congrArg Qubits (by omega : 2 * (2 + 3 * n) = (2 + 3 * n) + (2 + 3 * n)))).trans
    ((qubitsAppendEquiv (2 + 3 * n) (2 + 3 * n)).trans (Equiv.prodCongr (normalTag n) (normalTag n)))

theorem normalTag_phase {n : ℕ} (b : Qubits (2 + 3 * n)) :
    (normalTag n b).phase = phaseTag ((qubitsAppendEquiv 2 (3 * n) b).1) := rfl

theorem normalTag_word {n : ℕ} (b : Qubits (2 + 3 * n)) :
    (normalTag n b).word = wordTag n ((qubitsAppendEquiv 2 (3 * n) b).2) := rfl

theorem central_left_coords {n : ℕ} (p : ZMod 4) (g : ExtendedPauli n) :
    central n p * g = ⟨p + g.phase, g.word⟩ := by
  rw [central_commutes, central_mul_coords, add_comm]

theorem phaseTag_flip_high (b : Qubits 2) :
    phaseTag ![b 0, !(b 1)] = phaseTag b + 2 := by
  have h (x y : Bool) : phaseTag ![x, !y] = phaseTag ![x, y] + 2 := by decide +revert
  have hb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
  rw [← hb]
  exact h (b 0) (b 1)

theorem phaseTag_increment (b : Qubits 2) :
    phaseTag ![!(b 0), xor (b 1) (b 0)] = phaseTag b + 1 := by
  have h (x y : Bool) : phaseTag ![!x, xor y x] = phaseTag ![x, y] + 1 := by decide +revert
  have hb : ![b 0, b 1] = b := by funext i; fin_cases i <;> rfl
  rw [← hb]
  exact h (b 0) (b 1)

end QSampVerif.ExtendedPauli
