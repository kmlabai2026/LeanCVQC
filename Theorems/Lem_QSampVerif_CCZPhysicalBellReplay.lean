import Theorems.Lem_QSampVerif_CCZPhysicalBellRound

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private theorem bellWord_add_self {v : ℕ} (x : Report v) : x + x = 0 :=
  funext fun i => (by decide : ∀ a : ZMod 2, a + a = 0) (x i)

/-- Apply the original independent physical pads and common secret permutation
on a collection of Bell inputs, retaining all input coherences. -/
noncomputable def encryptBellPackets {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (a : Fin n → BellRecord v) (r : Ref) : ℂ :=
  (∏ i, PauliBinary.sign ((p i).z ⬝ᵥ ((a i).1 + (p i).x) + (q i).z ⬝ᵥ ((a i).2 + (q i).x))) *
    ψ (fun i => (rawZIndex π (p i) (a i).1, rawZIndex π (q i) (a i).2)) r

/-- The physical pad action agrees with the encoder on its native Steane
and trap packets, including entangled logical inputs and output endpoints. -/
theorem encryptBellPackets_encode {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (ψ : (Fin n → BellLabel) → Ref → ℂ) :
    encryptBellPackets v n π p q
      (encodeBellPairs v n (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ) =
      encodeBellPairs v n π p q ψ := by
  funext a r
  unfold encryptBellPackets encodeBellPairs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro labels _
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (· * ψ labels r)
  apply Finset.prod_congr rfl
  intro i _
  simp only [encodedPairKernel, zero_dotProduct, add_zero, sign_zero, one_mul]
  have h (a : Report v) : rawZIndex (Equiv.refl _) ⟨0,0⟩ a = a := by
    simp [rawZIndex]
  simp only [h]

/-- Original raw Bell reports oriented by the post-CNOT pads and trap permutation. -/
def orientBellReports {v n : ℕ} (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) : Fin n → BellRecord v :=
  fun i => let k := cnotPadUpdate (p i) (q i)
    (rawXIndex π k.1 (raw i).1, rawZIndex π k.2 (raw i).2)

/-- The X-read phase from reindexing the translated computational word.
The extra independent Z-read phase appears unchanged on both sides. -/
theorem bellFourierPhase_move (D : ℂ) (a x z c : ZMod 2) :
    (D * PauliBinary.sign a) * PauliBinary.sign (z + c) =
      (PauliBinary.sign x * PauliBinary.sign c) * (D * PauliBinary.sign (a + x + z)) := by
  have hzero : x + x = 0 := (by decide : ∀ a : ZMod 2, a + a = 0) x
  have he : a + (z + c) = x + (c + (a + x + z)) := by
    calc
      _ = a + (z + c) + (x + x) := by rw [hzero, add_zero]
      _ = _ := by abel
  calc
    _ = D * PauliBinary.sign (a + (z + c)) := by simp only [PauliBinary.sign_add, mul_assoc]
    _ = D * PauliBinary.sign (x + (c + (a + x + z))) := by rw [he]
    _ = _ := by simp only [PauliBinary.sign_add]; ring

/-- Moving all the original pads to the physical Bell read cut changes the
retained amplitude by one input-independent sign, even for entangled input. -/
theorem measureRawPairs_orientedPads {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n (encryptBellPackets v n π p q ψ) raw r =
      (∏ i, let k := cnotPadUpdate (p i) (q i)
        PauliBinary.sign ((raw i).1 ⬝ᵥ k.1.x) * PauliBinary.sign (k.2.z ⬝ᵥ ((raw i).2 + k.2.x))) *
      measureRawPairs v n ψ (orientBellReports π p q raw) r := by
  let P i := (cnotPadUpdate (p i) (q i)).1
  let Q i := (cnotPadUpdate (p i) (q i)).2
  let E : (Fin n → Report v) ≃ (Fin n → Report v) :=
    Equiv.piCongrRight (fun i => unpadEquiv π (P i).x)
  let s i := PauliBinary.sign ((raw i).1 ⬝ᵥ (P i).x) * PauliBinary.sign ((Q i).z ⬝ᵥ ((raw i).2 + (Q i).x))
  let w := orientBellReports π p q raw
  let D : ℂ := plusTrapScale (Positions v)
  change (∑ a : Fin n → Report v,
    (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)) *
      encryptBellPackets v n π p q ψ (fun i => (a i, (raw i).2 + a i)) r) =
      (∏ i, s i) * (∑ a : Fin n → Report v,
        (∏ i, D * PauliBinary.sign ((w i).1 ⬝ᵥ a i)) * ψ (fun i => (a i, (w i).2 + a i)) r)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv E _ _ fun a => ?_
  change (∏ i, D * PauliBinary.sign ((raw i).1 ⬝ᵥ a i)) *
      ((∏ i, PauliBinary.sign ((p i).z ⬝ᵥ (a i + (p i).x) + (q i).z ⬝ᵥ (((raw i).2 + a i) + (q i).x))) *
        ψ (fun i => (rawZIndex π (p i) (a i), rawZIndex π (q i) ((raw i).2 + a i))) r) =
    (∏ i, s i) * ((∏ i, D * PauliBinary.sign ((w i).1 ⬝ᵥ E a i)) *
      ψ (fun i => (E a i, (w i).2 + E a i)) r)
  rw [← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have second (i : Fin n) : ((raw i).2 + (Q i).x) + (a i + (P i).x) =
      ((raw i).2 + a i) + (q i).x := by
    change ((raw i).2 + ((q i).x + (p i).x)) + (a i + (p i).x) = _
    calc
      _ = (((raw i).2 + a i) + (q i).x) + ((p i).x + (p i).x) := by abel
      _ = _ := by rw [bellWord_add_self, add_zero]
  have hword : (fun i => (rawZIndex π (p i) (a i), rawZIndex π (q i) ((raw i).2 + a i))) =
      (fun i => (E a i, (w i).2 + E a i)) := by
    funext i
    apply Prod.ext
    · rfl
    · change (((raw i).2 + a i) + (q i).x) ∘ π =
        (((raw i).2 + (Q i).x) + (a i + (P i).x)) ∘ π
      rw [second]
  rw [hword]
  apply congrArg (· * ψ (fun i => (E a i, (w i).2 + E a i)) r)
  apply Finset.prod_congr rfl
  intro i _
  have hdot : (w i).1 ⬝ᵥ E a i = ((raw i).1 + (P i).z) ⬝ᵥ (a i + (P i).x) := by
    exact Equiv.sum_comp π (fun j => ((raw i).1 + (P i).z) j * (a i + (P i).x) j)
  have update : (p i).z ⬝ᵥ (a i + (p i).x) + (q i).z ⬝ᵥ (((raw i).2 + a i) + (q i).x) =
      (P i).z ⬝ᵥ (a i + (P i).x) + (Q i).z ⬝ᵥ ((raw i).2 + (Q i).x) := by
    rw [← second i]
    change (p i).z ⬝ᵥ (a i + (p i).x) +
        (q i).z ⬝ᵥ (((raw i).2 + (Q i).x) + (a i + (p i).x)) =
      ((p i).z + (q i).z) ⬝ᵥ (a i + (p i).x) + (q i).z ⬝ᵥ ((raw i).2 + (Q i).x)
    simp only [dotProduct_add, add_dotProduct]
    abel
  rw [update, hdot]
  let a₀ := (raw i).1 ⬝ᵥ a i
  let x := (raw i).1 ⬝ᵥ (P i).x
  let z := (P i).z ⬝ᵥ (a i + (P i).x)
  let c := (Q i).z ⬝ᵥ ((raw i).2 + (Q i).x)
  let native := ((raw i).1 + (P i).z) ⬝ᵥ (a i + (P i).x)
  have hnative : native = a₀ + x + z := by
    dsimp only [native, a₀, x, z]
    rw [add_dotProduct, dotProduct_add (raw i).1]
  change (D * PauliBinary.sign a₀) * PauliBinary.sign (z + c) =
    (PauliBinary.sign x * PauliBinary.sign c) * (D * PauliBinary.sign native)
  rw [hnative]
  exact bellFourierPhase_move D a₀ x z c

private abbrev BellReadWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

/-- The compiler decodes the same unpadded report at every Bell endpoint. -/
theorem physicalBellWordPad_orient (v n : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Fin n → Pad (Positions v)) (raw : Fin n → BellRecord v) :
    (fun i : Fin n =>
      let r := (packBellWords v n).symm (packBellWords v n raw + (physicalBellWordPad v n p q).1) i
      (r.1 ∘ π, r.2 ∘ π)) = orientBellReports π p q raw := by
  let k i := useBellMeasuredPad v
    ((padComponents (Positions v)).symm (p i), (padComponents (Positions v)).symm (q i))
  change (fun i : Fin n =>
    let r := (packBellWords v n).symm
      (packBellWords v n raw + packBellWords v n (fun i => ((k i).1.1, (k i).2.1))) i
    (r.1 ∘ π, r.2 ∘ π)) = _
  rw [← packBellWords_add, Equiv.symm_apply_apply]
  funext i
  have h := useBellMeasuredPad_flips v ((padComponents (Positions v)).symm (p i))
    ((padComponents (Positions v)).symm (q i))
  simp only [Equiv.apply_symm_apply] at h
  exact Prod.ext (congrArg (fun x : Report v => ((raw i).1 + x) ∘ π) h.1)
    (congrArg (fun x : Report v => ((raw i).2 + x) ∘ π) h.2)

/-- The identity Bell cut reads the same rows as the physical CNOT followed
by the separate X/Z rotations, in their oriented report coordinates. -/
theorem physicalBellUseRound_identity_amplitude {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (p q : Fin n → Pad (Positions v)) (ψ : C → ℂ) (b : A) :
    let M : Matrix (BellReadWord v n × A) (BellReadWord v n × A) ℂ := 1
    let a := physicalBellUseRound v n π P M raw decoded
    let k := physicalBellWordPad v n p q
    let y := a.raw + k.1
    ((retainedPaddedBranch M y k * a.prepare) *ᵥ ψ) b =
      PauliBinary.sign (k.2 ⬝ᵥ y) *
        measureRawPairs v n (fun x s => (P *ᵥ ψ) (x,s)) (orientBellReports π p q raw) b := by
  dsimp only
  let k := physicalBellWordPad v n p q
  let y := packBellWords v n raw + k.1
  let Q := preparePhysicalBellRead v n π P
  change ((retainedPaddedBranch (1 : Matrix (BellReadWord v n × A) (BellReadWord v n × A) ℂ)
    y k * Q) *ᵥ ψ) b = PauliBinary.sign (k.2 ⬝ᵥ y) * _
  rw [← Matrix.mulVec_mulVec]
  have h (x : BellReadWord v n × A) : (y + k.1,b) = (x.1 + k.1,x.2) ↔ (y,b) = x := by
    simp only [Prod.ext_iff, add_right_cancel_iff]
  simp only [Matrix.mulVec, dotProduct, retainedPaddedBranch, Matrix.of_apply, Matrix.one_apply, h,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  have he := preparePhysicalBellRead_apply v n π P ψ
    (packBellWords v n raw + (physicalBellWordPad v n p q).1) b
  rw [physicalBellWordPad_orient v n π p q raw] at he
  exact he

/-- Binary Pauli signs have unit squared magnitude. -/
theorem bellPhase_unit (x : ZMod 2) :
    PauliBinary.sign x * star (PauliBinary.sign x) = 1 := by
  have h : x = 0 ∨ x = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) x
  rcases h with rfl | rfl <;> simp

/-- The computational-coordinate Bell cut retains precisely the fixed original
raw quantum instrument, including acceptance and all surviving cross terms. -/
theorem physicalBellUseRound_identity_dyad {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (raw : Fin n → BellRecord v) (decoded : Fin n → BellLabel)
    (p q : Fin n → Pad (Positions v)) (ψ χ : C → ℂ) :
    let M : Matrix (BellReadWord v n × A) (BellReadWord v n × A) ℂ := 1
    let a := physicalBellUseRound v n π P M raw decoded
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (physicalBellWordPad v n p q)
      (Matrix.vecMulVec ψ (star χ)) =
      if decodeBellPairs v n π p q raw = some decoded then
        let f (u : C → ℂ) (b : A) := measureRawPairs v n
          (encryptBellPackets v n π p q (fun x s => (P *ᵥ u) (x,s))) raw b
        Matrix.vecMulVec (f ψ) (star (f χ))
      else 0 := by
  dsimp only
  let M : Matrix (BellReadWord v n × A) (BellReadWord v n × A) ℂ := 1
  let a := physicalBellUseRound v n π P M raw decoded
  let k := physicalBellWordPad v n p q
  let y := packBellWords v n raw + k.1
  let F (u : C → ℂ) (b : A) := measureRawPairs v n
    (encryptBellPackets v n π p q (fun x s => (P *ᵥ u) (x,s))) raw b
  have ha : a.raw + k.1 ∈ a.accept a.raw ↔ decodeBellPairs v n π p q raw = some decoded :=
    physicalBellWordPad_accept v n π p q raw decoded
  change acceptingPhysicalRoundAt a.prepare (keepMeasuredWord M) a.accept a.raw k
    (Matrix.vecMulVec ψ (star χ)) =
      if decodeBellPairs v n π p q raw = some decoded then Matrix.vecMulVec (F ψ) (star (F χ)) else 0
  rw [acceptingPhysicalRoundAt_keepMeasuredWord]
  by_cases h : decodeBellPairs v n π p q raw = some decoded
  · rw [if_pos (ha.2 h), if_pos h]
    let K := retainedPaddedBranch M y k * a.prepare
    change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = Matrix.vecMulVec (F ψ) (star (F χ))
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    let G (u : C → ℂ) (b : A) := measureRawPairs v n (fun x s => (P *ᵥ u) (x,s))
      (orientBellReports π p q raw) b
    let s := PauliBinary.sign (k.2 ⬝ᵥ y)
    let t := ∏ i, let k := cnotPadUpdate (p i) (q i)
      PauliBinary.sign ((raw i).1 ⬝ᵥ k.1.x) * PauliBinary.sign (k.2.z ⬝ᵥ ((raw i).2 + k.2.x))
    have hK (u : C → ℂ) (b : A) : (K *ᵥ u) b = s * G u b :=
      physicalBellUseRound_identity_amplitude v n π P raw decoded p q u b
    have hF (u : C → ℂ) (b : A) : F u b = t * G u b :=
      measureRawPairs_orientedPads v n π p q (fun x s => (P *ᵥ u) (x,s)) raw b
    have hs : s * star s = 1 := bellPhase_unit _
    have ht : t * star t = 1 := by
      dsimp only [t]
      rw [star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [star_mul, show ∀ a b : ℂ, a * b * (star b * star a) = (a * star a) * (b * star b) by
        intros; ring, bellPhase_unit, bellPhase_unit, one_mul]
    ext b d
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hK, hF, star_mul]
    simp only [show ∀ a b c : ℂ, a * b * (star c * star a) = (a * star a) * (b * star c) by
      intros; ring, hs, ht, one_mul]
  · rw [if_neg (fun h' => h (ha.1 h')), if_neg h]

end QSampVerif.CCZInjection
