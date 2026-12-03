import Theorems.Lem_QSampVerif_TrapCodeLowWeightBell
import Theorems.Lem_QSampVerif_ParallelEncryptedBell

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open PauliBinary
open scoped Matrix Classical

private noncomputable def basisLabel (k l : BellLabel) (_ : Unit) : ℂ :=
  if l = k then 1 else 0

private def physicalPairBeforeCnot {v : ℕ} (e f : Pad (Positions v)) (x z : Report v) : BellRecord v :=
  (x + e.x, (z + f.x) + (x + e.x))

private noncomputable def bellFaultCoefficient {v : ℕ} (e f : Pad (Positions v))
    (raw : BellRecord v) (a : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign (raw.1 ⬝ᵥ a) *
    sign ((e.z ⬝ᵥ (a + e.x)) + (f.z ⬝ᵥ (raw.2 + f.x)))

/-- Literal product of the decoder's disjoint physical Bell circuits, with the fixed
Pauli history immediately before the prescribed X and Z measurements. -/
noncomputable def attackedBellPairs {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) : ℂ :=
  ∑ a : Fin n → Report v, (∏ i, bellFaultCoefficient (e i) (f i) (raw i) (a i)) *
    encodeBellPairs v n π p q ψ (fun i => physicalPairBeforeCnot (e i) (f i) (a i) (raw i).2) r

private theorem attackedEncryptedBell_kernel (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Pad (Positions v)) (raw : BellRecord v) (l : BellLabel) :
    attackedEncryptedBell v π p q e f (basisLabel l) raw () =
      ∑ a : Report v, let ab := physicalPairBeforeCnot e f a raw.2
        bellFaultCoefficient e f raw a * encodedPairKernel v π p q ab.1 ab.2 l := by
  have h (a b : Report v) :
      encodedPair v π p q (basisLabel l) a b () = encodedPairKernel v π p q a b l := by
    rw [encodedPair_as_kernel]
    simp only [basisLabel, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [attackedEncryptedBell, measureXZ, fourier, encryptPair, rawZIndex, Equiv.coe_refl,
    Function.comp_id, cnot, h, bellFaultCoefficient, physicalPairBeforeCnot, Finset.mul_sum, mul_assoc]

private theorem attackedBellPairs_factor {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    attackedBellPairs v n π p q e f ψ raw r =
      ∑ l : Fin n → BellLabel,
        (∏ i, attackedEncryptedBell v π (p i) (q i) (e i) (f i) (basisLabel (l i)) (raw i) ()) * ψ l r := by
  simp only [attackedBellPairs, encodeBellPairs, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [attackedEncryptedBell_kernel]
  rw [Fintype.prod_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib, mul_assoc]

private def zeroPad {ι : Type*} : Pad ι := ⟨0, 0⟩

private theorem bell_zero (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (raw : BellRecord v) (l : BellLabel) :
    attackedEncryptedBell v π p q zeroPad zeroPad (basisLabel l) raw () =
      encryptedBell v π p q (basisLabel l) raw () := by
  simp only [attackedEncryptedBell, encryptedBell, measureXZ, fourier, encryptPair,
    rawZIndex, zeroPad, Equiv.coe_refl, Function.comp_id, add_zero,
    zero_dotProduct, PauliBinary.sign_zero, one_mul]
  rfl

private theorem attackedBellPairs_zero {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (r : Ref) :
    attackedBellPairs v n π p q (fun _ => zeroPad) (fun _ => zeroPad) ψ raw r =
      measureRawPairs v n (encodeBellPairs v n π p q ψ) raw r := by
  simp only [attackedBellPairs, measureRawPairs, bellFaultCoefficient, physicalPairBeforeCnot,
    zeroPad, zero_dotProduct, add_zero, PauliBinary.sign_zero, mul_one]
  rfl

/-- The affine rekeying of the measured data/first-endpoint pad table in each Bell circuit. -/
def rekeyBellPairTable {ι : Type*} {n : ℕ} (e f : Fin n → Pad ι) :
    Equiv.Perm (Fin n → Pad ι × Pad ι) :=
  Equiv.piCongrRight (fun i => bellRekeyEquiv (e i) (f i))

/-- All local low-weight checks are determined by the fixed Pauli history and permutation. -/
def bellPairHistoryPasses (v n : ℕ) (π : Equiv.Perm (Positions v)) (e f : Fin n → Pad (Positions v)) : Prop :=
  ∀ i : Fin n, MeasurementBasis.x.undetectedFlip v π (e i) ∧ MeasurementBasis.z.undetectedFlip v π (f i)

/-- The actual accepted simultaneous Bell row is zero at an arbitrary
weight whenever one of its translated physical flips hits a checked trap. -/
theorem attackedBellPairs_accepted_trap_zero {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel)
    (h : decodeBellPairs v n π p q raw = some b) (i : Fin n)
    (hTrap : ¬ (MeasurementBasis.x.flipSupport (e i)).map π.symm.toEmbedding ⊆ MeasurementBasis.x.unchecked ∨
      ¬ (MeasurementBasis.z.flipSupport (f i)).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    attackedBellPairs v n π p q e f ψ raw = 0 := by
  have hPair := (decodeBellPairs_eq_some v n π p q raw b).1 h i
  have hZero := decodeBell_translate_trap_zero v π (p i) (q i) (e i) (f i) (raw i) (b i) hPair hTrap
  dsimp only at hZero
  funext r
  rw [attackedBellPairs_factor]
  apply Finset.sum_eq_zero
  intro a _
  have hFactor : attackedEncryptedBell v π (p i) (q i) (e i) (f i) (basisLabel (a i)) (raw i) () = 0 := by
    rw [attackedEncryptedBell_translateKeys,encryptedBell_branch,hZero]
    simp
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hFactor,zero_mul]

/-- Multi-Bell normal form with all original raw records retained. A tableau of local
key translations is enough for the entire nonadaptive decoder Bell layer. -/
theorem attackedBellPairs_rawDensity {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    let K := rekeyBellPairTable e f (fun j => (p j,q j))
    let A := attackedBellPairs v n π p q e f ψ raw
    let H := measureRawPairs v n (encodeBellPairs v n π (fun j => (K j).1) (fun j => (K j).2) ψ) raw
    (if decodeBellPairs v n π p q raw = some b then A r * star (A s) else 0) =
      if bellPairHistoryPasses v n π e f ∧
        decodeBellPairs v n π (fun j => (K j).1) (fun j => (K j).2) raw = some b then H r * star (H s) else 0 := by
  dsimp only
  let K := rekeyBellPairTable e f (fun j => (p j,q j))
  let P : Fin n → Pad (Positions v) := fun j => (K j).1
  let Q : Fin n → Pad (Positions v) := fun j => (K j).2
  let H := measureRawPairs v n (encodeBellPairs v n π P Q ψ) raw
  let B (i : Fin n) :=
    MeasurementBasis.x.reportPhase (e i) (cnotPadUpdate (p i) (q i)).1 (raw i).1 *
    MeasurementBasis.z.reportPhase (f i) (cnotPadUpdate (p i) (q i)).2 (raw i).2
  let z := ∏ i, B i
  have hz : z * star z = 1 := by
    have hu (i : Fin n) : B i * star (B i) = 1 := by
      dsimp only [B]
      rw [star_mul]
      rw [show ∀ (a b : ℂ), a * b * (star b * star a) = (a * star a) * (b * star b) by intro a b; ring,
        MeasurementBasis.reportPhase_unit, MeasurementBasis.reportPhase_unit, one_mul]
    simp only [z, star_prod, ← Finset.prod_mul_distrib, hu, Finset.prod_const_one]
  have hA (t : Ref) : attackedBellPairs v n π p q e f ψ raw t = z * H t := by
    have hh (i : Fin n) (l : BellLabel) :
        attackedEncryptedBell v π (p i) (q i) (e i) (f i) (basisLabel l) (raw i) () =
        B i * encryptedBell v π (P i) (Q i) (basisLabel l) (raw i) () :=
      attackedEncryptedBell_translateKeys v π (p i) (q i) (e i) (f i) (basisLabel l) (raw i) ()
    simp only [attackedBellPairs_factor, hh, H, ← attackedBellPairs_zero v n π P Q ψ raw t,
      bell_zero, z, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  have hR : (z * H r) * star (z * H s) = H r * star (H s) := by
    rw [star_mul]
    calc
      _ = (z * star z) * (H r * star (H s)) := by ring
      _ = _ := by rw [hz, one_mul]
  rw [hA r, hA s, hR]
  cases hd : decodeBellPairs v n π P Q raw with
  | none =>
    have hr : H r = 0 := measureRawPairs_reject_zero v n π P Q ψ raw r hd
    simp [hr, P, Q] at *
  | some c =>
    have hc := (decodeBellPairs_eq_some v n π P Q raw c).1 hd
    have hnorm (i : Fin n) : decodeBell v π (p i) (q i) (raw i) =
        if MeasurementBasis.x.undetectedFlip v π (e i) ∧
          MeasurementBasis.z.undetectedFlip v π (f i) then some (c i) else none :=
      decodeBell_lowWeight_rekey v π (p i) (q i) (e i) (f i) (raw i) (c i) (he i) (hf i) (hc i)
    have hd' : decodeBellPairs v n π p q raw = some b ↔ bellPairHistoryPasses v n π e f ∧ c = b := by
      rw [decodeBellPairs_eq_some]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro i
          have hi := h i
          rw [hnorm] at hi
          split at hi
          · assumption
          · cases hi
        · funext i
          have hi := h i
          rw [hnorm] at hi
          split at hi
          · exact Option.some.inj hi
          · cases hi
      · rintro ⟨h, rfl⟩ i
        rw [hnorm, if_pos (h i)]
    have hh : (if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0) =
        if bellPairHistoryPasses v n π e f ∧ c = b then H r * star (H s) else 0 :=
      if_congr hd' rfl rfl
    rw [hh]
    by_cases ht : bellPairHistoryPasses v n π e f ∧ c = b <;>
      simp [ht, P, Q, H, K]


private abbrev PairPadCoordinates (v : ℕ) := (Report v × Report v) × (Report v × Report v)

private def tablePads (v n : ℕ) :
    (Fin n → PairPadCoordinates v) ≃ (Fin n → Pad (Positions v) × Pad (Positions v)) :=
  Equiv.piCongrRight fun _ => (padComponents (Positions v)).prodCongr (padComponents (Positions v))

/-- The native many-Bell measurement layer can average all consumed pads while retaining
every raw record, each accepted logical label and the arbitrary reference density. -/
theorem sumAttackedBellPairs_rawDensity {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (e f : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ)
    (raw : Fin n → BellRecord v) (b : Fin n → BellLabel) (r s : Ref)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    (∑ C : Fin n → PairPadCoordinates v,
      let K := tablePads v n C
      let p i := (K i).1
      let q i := (K i).2
      let A := attackedBellPairs v n π p q e f ψ raw
      if decodeBellPairs v n π p q raw = some b then A r * star (A s) else 0) =
    if bellPairHistoryPasses v n π e f then
      ∑ C : Fin n → PairPadCoordinates v,
        let K := tablePads v n C
        let p i := (K i).1
        let q i := (K i).2
        let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
        if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0
    else 0 := by
  let E := tablePads v n
  let K := rekeyBellPairTable e f
  let e' := E.trans (K.trans E.symm)
  let F (C : Fin n → PairPadCoordinates v) :=
    let p i := (E C i).1
    let q i := (E C i).2
    let H := measureRawPairs v n (encodeBellPairs v n π p q ψ) raw
    if decodeBellPairs v n π p q raw = some b then H r * star (H s) else 0
  have hE (C : Fin n → PairPadCoordinates v) : E (e' C) = K (E C) := by
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply]
  have h (C : Fin n → PairPadCoordinates v) :
      (let p i := (E C i).1
       let q i := (E C i).2
       let A := attackedBellPairs v n π p q e f ψ raw
       if decodeBellPairs v n π p q raw = some b then A r * star (A s) else 0) =
      if bellPairHistoryPasses v n π e f then F (e' C) else 0 := by
    have hr := attackedBellPairs_rawDensity v n π (fun i => (E C i).1) (fun i => (E C i).2)
      e f ψ raw b r s he hf
    by_cases hp : bellPairHistoryPasses v n π e f
    · simpa only [F, hE, K, hp, true_and, if_true, Prod.eta] using hr
    · simpa only [hp, false_and, if_false] using hr
  dsimp only
  by_cases hp : bellPairHistoryPasses v n π e f
  · rw [if_pos hp]
    calc
      _ = ∑ C, F (e' C) := Finset.sum_congr rfl (fun C _ => (h C).trans (if_pos hp))
      _ = _ := Equiv.sum_comp e' F
  · rw [if_neg hp]
    exact Finset.sum_eq_zero (fun C _ => (h C).trans (if_neg hp))

end QSampVerif.TrapCode
