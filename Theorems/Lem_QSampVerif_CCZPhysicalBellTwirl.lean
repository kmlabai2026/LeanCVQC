import Theorems.Lem_QSampVerif_CCZPhysicalBellPauliHistory
import Theorems.Lem_QSampVerif_CCZPhysicalReadAggregation

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private abbrev BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2
private abbrev BellPadTable (v n : ℕ) := (Fin n → Pad (Positions v)) × (Fin n → Pad (Positions v))

/-- The old independent input packet pads give exactly the independent
computational Pauli coordinates after the transversal CNOT and basis changes. -/
def physicalBellPadEquiv (v n : ℕ) : BellPadTable v n ≃ BellWord v n × BellWord v n :=
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Pad (Positions v)) (fun _ => Pad (Positions v))
  E.symm.trans ((Equiv.piCongrRight (fun _ => cnotPadEquiv (Positions v))).trans
    (E.trans (bellFaultWordEquiv v n)))

private noncomputable instance (v n : ℕ) : Fintype (BellPadTable v n) :=
  Fintype.ofEquiv _ (physicalBellPadEquiv v n).symm

theorem physicalBellPadEquiv_apply (v n : ℕ) (p q : Fin n → Pad (Positions v)) :
    physicalBellPadEquiv v n (p,q) = physicalBellWordPad v n p q := by
  unfold physicalBellPadEquiv physicalBellWordPad bellFaultWordEquiv bellFaultWord
  simp only [Equiv.trans_apply, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk,
    Equiv.piCongrRight_apply, Pi.map_apply]
  rfl

/-- Exact expansion of a physically compiled Bell round on arbitrary incoming
packets at the original raw
report. All post-CNOT Pauli histories are included, and the ciphertext residual
is the actual measured Fourier coefficient selected by that same raw report.
Summing the redundant phase coordinate of the original input pad contributes
one computational-word cardinality. -/
theorem physicalBellUseRound_twirl_attackedPackets {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (M : Matrix (BellWord v n × B) (BellWord v n × A) ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (ψ χ : C → ℂ) :
    let a := physicalBellUseRound v n π P M raw decoded
    (∑ pads : BellPadTable v n,
      if decodeBellPairs v n π pads.1 pads.2 raw = some decoded then
        ∑ faults : BellPadTable v n,
          let q := bellFaultWord v n faults.1 faults.2
          let R := retainedPauliResidual a.attack q a.raw
          let F (u : C → ℂ) := R *ᵥ attackedPhysicalBellPackets v n faults.1 faults.2
            (encryptBellPackets v n π pads.1 pads.2 (fun x a => (P *ᵥ u) (x,a))) raw
          Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (BellWord v n) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw (Matrix.vecMulVec ψ (star χ)) := by
  dsimp only
  let a := physicalBellUseRound v n π P M raw decoded
  let S := a.accept a.raw
  let ρ := Matrix.vecMulVec ψ (star χ)
  let E := physicalBellPadEquiv v n
  let Q := bellFaultWordEquiv v n
  let R (q : BellWord v n × BellWord v n) := retainedPauliResidual a.attack q a.raw
  let F (q : BellWord v n × BellWord v n) (y : BellWord v n) :=
    let K := retainedDecodedPauliBranch (fun _ => R q) y q * a.prepare
    K * ρ * Kᴴ
  let G (p f : BellPadTable v n) : Matrix B B ℂ :=
    let H (u : C → ℂ) := R (Q f) *ᵥ attackedPhysicalBellPackets v n f.1 f.2
      (encryptBellPackets v n π p.1 p.2 (fun x a => (P *ᵥ u) (x,a))) raw
    Matrix.vecMulVec (H ψ) (star (H χ))
  have hG (p f : BellPadTable v n) : G p f = F (Q f) (a.raw + (E p).1) := by
    rcases p with ⟨p,q⟩
    rcases f with ⟨e,f⟩
    have h := (physicalBellRead_decodedPauli_packets v n π P p q e f raw
      (R (Q (e,f))) ψ χ).symm
    dsimp only at h
    have hE := physicalBellPadEquiv_apply v n p q
    change G (p,q) (e,f) = F (Q (e,f)) (a.raw + (physicalBellPadEquiv v n (p,q)).1)
    rw [hE]
    exact h
  have hGuard (p : BellPadTable v n) : decodeBellPairs v n π p.1 p.2 raw = some decoded ↔
      a.raw + (E p).1 ∈ S := by
    rcases p with ⟨p,q⟩
    change decodeBellPairs v n π p q raw = some decoded ↔
      a.raw + (physicalBellPadEquiv v n (p,q)).1 ∈ S
    rw [physicalBellPadEquiv_apply]
    exact (physicalBellWordPad_accept v n π p q raw decoded).symm
  exact acceptingTwirlRound_replayOriginalFaults E Q a a.raw
    (fun p => decodeBellPairs v n π p.1 p.2 raw = some decoded) ρ G hGuard hG

/-- The Bell-cut Fourier sum on the native Steane-encoded inputs, in the
original physical history notation used by the low-weight estimates. -/
theorem physicalBellUseRound_twirl_attackedDyads {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (M : Matrix (BellWord v n × B) (BellWord v n × A) ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (ψ χ : C → ℂ) (η ξ : (Fin n → BellLabel) → A → ℂ)
    (hψ : ∀ x a, (P *ᵥ ψ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η x a)
    (hχ : ∀ x a, (P *ᵥ χ) (x,a) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ x a) :
    let a := physicalBellUseRound v n π P M raw decoded
    (∑ pads : BellPadTable v n,
      if decodeBellPairs v n π pads.1 pads.2 raw = some decoded then
        ∑ faults : BellPadTable v n,
          let q := bellFaultWord v n faults.1 faults.2
          let R := retainedPauliResidual a.attack q a.raw
          let F (u : (Fin n → BellLabel) → A → ℂ) :=
            R *ᵥ (attackedBellPairs v n π pads.1 pads.2 faults.1 faults.2 u raw)
          Matrix.vecMulVec (F η) (star (F ξ))
      else 0) = (Fintype.card (BellWord v n) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw (Matrix.vecMulVec ψ (star χ)) := by
  have hψ' : (fun x a => (P *ᵥ ψ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) η :=
    funext fun x => funext (hψ x)
  have hχ' : (fun x a => (P *ᵥ χ) (x,a)) =
      encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ξ :=
    funext fun x => funext (hχ x)
  have h := physicalBellUseRound_twirl_attackedPackets v n π P M raw decoded ψ χ
  dsimp only at h ⊢
  have hRead (p q e f : Fin n → Pad (Positions v)) (u : (Fin n → BellLabel) → A → ℂ) :
      attackedPhysicalBellPackets v n e f (encodeBellPairs v n π p q u) raw =
        attackedBellPairs v n π p q e f u raw :=
    funext fun a => attackedPhysicalBellPackets_encoded v n π p q e f u raw a
  simpa only [hψ', hχ', encryptBellPackets_encode, hRead] using h

/-- For a fixed low-weight physical Bell history, averaging the original keys
leaves either the exact decoded logical branch or zero. The outside residual
is the same map for both branches and all fresh keys. -/
theorem physicalBellHistory_lowWeight_sum {A B : Type*} [Fintype A]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (e f : Fin n → Pad (Positions v))
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (R : Matrix B A ℂ) (η ξ : (Fin n → BellLabel) → A → ℂ)
    (he : ∀ i, (MeasurementBasis.x.flipSupport (e i)).card < 3 ^ v)
    (hf : ∀ i, (MeasurementBasis.z.flipSupport (f i)).card < 3 ^ v) :
    (∑ pads : BellPadTable v n,
      if decodeBellPairs v n π pads.1 pads.2 raw = some decoded then
        let F (u : (Fin n → BellLabel) → A → ℂ) :=
          R *ᵥ (attackedBellPairs v n π pads.1 pads.2 e f u raw)
        Matrix.vecMulVec (F η) (star (F ξ))
      else 0) =
      if bellPairHistoryPasses v n π e f then
        (Fintype.card (BellWord v n) : ℂ) •
          Matrix.vecMulVec (R *ᵥ logicalBellPairs n η decoded) (star (R *ᵥ logicalBellPairs n ξ decoded))
      else 0 := by
  let E := (bellPads v n).trans (Equiv.arrowProdEquivProdArrow (Fin n)
    (fun _ => Pad (Positions v)) (fun _ => Pad (Positions v)))
  let d : ℂ := Fintype.card (BellWord v n)
  have hPad : (Fintype.card (BellPads v n) : ℂ) = d * d := by
    rw [Fintype.card_congr (E.trans (physicalBellPadEquiv v n)), Fintype.card_prod, Nat.cast_mul]
  have hReport : (Fintype.card (Fin n → BellRecord v) : ℂ) = d := by
    rw [Fintype.card_congr (packBellWords v n)]
  have hd : d ≠ 0 := by
    change (Fintype.card (BellWord v n) : ℂ) ≠ 0
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let F (u : (Fin n → BellLabel) → A → ℂ) (p : BellPadTable v n) :=
    attackedBellPairs v n π p.1 p.2 e f u raw
  let G (p : BellPadTable v n) : Matrix A A ℂ :=
    if decodeBellPairs v n π p.1 p.2 raw = some decoded then Matrix.vecMulVec (F η p) (star (F ξ p))
    else 0
  have hG : (∑ p, G p) =
      if bellPairHistoryPasses v n π e f then
        d • Matrix.vecMulVec (logicalBellPairs n η decoded) (star (logicalBellPairs n ξ decoded))
      else 0 := by
    rw [← Equiv.sum_comp E G]
    let J (u : Fin n → BellLabel) (r : A × Bool) := if r.2 then ξ u r.1 else η u r.1
    ext x y
    rw [Matrix.sum_apply]
    have hLow := sumAttackedBellPairs_rawDensity v n π e f J raw decoded (x,false) (y,true) he hf
    let Q : ℂ := ∑ k : BellPads v n,
      if decodeBellPairs v n π (E k).1 (E k).2 raw = some decoded then
        let H := measureRawPairs v n (encodeBellPairs v n π (E k).1 (E k).2 J) raw
        H (x,false) * star (H (y,true))
      else 0
    have hTerm (p : BellPadTable v n) : G p x y =
        if decodeBellPairs v n π p.1 p.2 raw = some decoded then
          attackedBellPairs v n π p.1 p.2 e f J raw (x,false) *
            star (attackedBellPairs v n π p.1 p.2 e f J raw (y,true)) else 0 := by
      unfold G
      split
      · simp only [Matrix.vecMulVec_apply, Pi.star_apply, F, attackedBellPairs, encodeBellPairs,
          J, Bool.false_eq_true, if_false, if_true]
      · rfl
    simp only [hTerm]
    have hSum : (∑ k : BellPads v n, if decodeBellPairs v n π (E k).1 (E k).2 raw = some decoded then
          attackedBellPairs v n π (E k).1 (E k).2 e f J raw (x,false) *
            star (attackedBellPairs v n π (E k).1 (E k).2 e f J raw (y,true)) else 0) =
        if bellPairHistoryPasses v n π e f then Q else 0 := hLow
    rw [hSum]
    by_cases hp : bellPairHistoryPasses v n π e f
    · rw [if_pos hp, if_pos hp]
      have hUniform := honestRawBellDensity_uniform v n π J raw decoded (x,false) (y,true)
      change (Fintype.card (BellPads v n) : ℂ)⁻¹ * Q = _ at hUniform
      rw [hPad, hReport] at hUniform
      have hWeight := congrArg ((d*d) * ·) hUniform
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hd hd), one_mul,
        show d * d * (d⁻¹ * (logicalBellPairs n J decoded (x,false) *
          star (logicalBellPairs n J decoded (y,true)))) =
            d * (logicalBellPairs n J decoded (x,false) * star (logicalBellPairs n J decoded (y,true))) by
          rw [mul_assoc d d, ← mul_assoc d d⁻¹, mul_inv_cancel₀ hd, one_mul]] at hWeight
      simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, logicalBellPairs,
        J, Bool.false_eq_true, if_false, if_true] using hWeight
    · rw [if_neg hp, if_neg hp, Matrix.zero_apply]
  change (∑ p : BellPadTable v n, if decodeBellPairs v n π p.1 p.2 raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = _
  have hPull : (∑ p : BellPadTable v n, if decodeBellPairs v n π p.1 p.2 raw = some decoded then
      Matrix.vecMulVec (R *ᵥ F η p) (star (R *ᵥ F ξ p)) else 0) = R * (∑ p, G p) * Rᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold G
    split
    · rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    · simp only [Matrix.mul_zero, Matrix.zero_mul]
  rw [hPull, hG]
  split
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  · simp only [Matrix.mul_zero, Matrix.zero_mul]

end QSampVerif.CCZInjection
