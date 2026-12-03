import Theorems.Lem_QSampVerif_CCZLoadedSurvivorPad
import Theorems.Lem_QSampVerif_CCZDeferredPhysicalPath

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open Distillation TrapCode
open scoped Matrix Kronecker Classical

universe u

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Density (A : Type*) := Matrix A A ℂ

/-- The still unused measured masks, in exact chronological order. -/
def FutureUseMasks (m : ℕ → ℕ) (start : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => Key (m start) × FutureUseMasks m (start+1) h

instance futureUseMasksFintype (m : ℕ → ℕ) (start h : ℕ) : Fintype (FutureUseMasks m start h) := by
  induction h generalizing start with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI : Fintype (FutureUseMasks m (start+1) h) := ih (start+1)
    exact inferInstanceAs (Fintype (Key (m start) × FutureUseMasks m (start+1) h))

/-- A fixed original key table is the same table as the chronological
head-and-tail representation used in the replay induction. -/
def futureUseMasksEquiv (m : ℕ → ℕ) (k : ℕ) :
    (h : ℕ) → (∀ i : Fin h, Key (m (k + i))) ≃ FutureUseMasks m k h
  | 0 => {
      toFun := fun _ => ()
      invFun := fun _ i => i.elim0
      left_inv := fun _ => funext fun i => i.elim0
      right_inv := by intro p; cases p; rfl }
  | h+1 =>
    let split := (Fin.consEquiv (fun i : Fin (h+1) => Key (m (k + i)))).symm
    let align := Equiv.piCongrRight (fun i : Fin h =>
      Equiv.cast (congrArg (fun j => Key (m j))
        (show k + (i.succ : ℕ) = (k+1) + (i : ℕ) by simp only [Fin.val_succ]; omega)))
    split.trans ((Equiv.refl (Key (m k))).prodCongr (align.trans (futureUseMasksEquiv m (k+1) h)))

/-- The paper's 140 original measured groups in the exact tape type of the
suffix induction. Both final live keys and lower discarded keys stay explicit. -/
noncomputable def originalUseSuffixPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
      FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14 * 10) ×
      (Fin 14 → UseDiscardedPads (Report v × Report v)) := by
  let m := nativeUseLayerGroupWidth v
  let aligned := Equiv.piCongrRight (fun i : Fin (14 * 10) =>
    Equiv.cast (congrArg (fun j => Key (m j)) (Nat.zero_add i).symm))
  exact (originalUseGroupedPadEquiv split tr π (fun i => (b i).1)
    (fun i => (b i).2.1) (fun i => (b i).2.2)).trans
    ((Equiv.refl _).prodCongr ((aligned.trans (futureUseMasksEquiv m 0 (14*10))).prodCongr (Equiv.refl _)))

private noncomputable def conjugation {A B : Type*} [Fintype A] (K : Matrix B A ℂ) :
    Density A →ₗ[ℂ] Density B where
  toFun ρ := K * ρ * Kᴴ
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Physical fixed-raw path using all its original measured pads. The
actual basis report determines the physical matrix row, and a strict failed
decoded read removes the entire trajectory. -/
noncomputable def physicalLoadedSuffix (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (m k)) (accept : ∀ k, Word (m k) → Finset (Word (m k))) :
    (k h : ℕ) → FutureUseMasks m k h → Density (V k) →ₗ[ℂ] Density (V (physicalReadPathEnd k h))
  | _, 0, _ => LinearMap.id
  | k, h+1, p =>
    if raw k + p.1.1 ∈ accept k (raw k) then
      (physicalLoadedSuffix m V W M raw accept (k+1) h p.2).comp
        (conjugation ((M k * W k).submatrix (fun b => (raw k,b)) id))
    else 0

/-- Exact successive ciphertext residual and the local unpadded branches
created by each accepted measurement. The final live pad is fixed throughout. -/
noncomputable def twirledLoadedSuffix (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (m k)) (accept : ∀ k, Word (m k) → Finset (Word (m k)))
    (rootPad : ∀ k, Matrix (V k) (V k) ℂ) :
    (k h : ℕ) → Matrix (V k) (V k) ℂ → (V k → ℂ) → Density (V (physicalReadPathEnd k h))
  | k, 0, G, ψ => amplitudeDensity (G *ᵥ (rootPad k *ᵥ ψ))
  | k, h+1, G, ψ =>
    ∑ q : Key (m k), ∑ y ∈ accept k (raw k),
      let J := M k * (W k * G * (W k)ᴴ)
      let R := retainedPauliResidual (keepMeasuredWord J) q (raw k)
      let φ := measuredWordSlice (A := V (k+1)) (y + q.1) *ᵥ (U k *ᵥ ψ)
      twirledLoadedSuffix m V W U M raw accept rootPad (k+1) h R φ

private theorem density_mulVec {A B : Type*} [Fintype A] (P : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (P *ᵥ ψ) = P * amplitudeDensity ψ * Pᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem mulvec_selected {m : ℕ} {A B : Type u} [Fintype A] [Fintype B]
    (W : Matrix (Word m × B) A ℂ) (M : Matrix (Word m × B) (Word m × B) ℂ)
    (raw : Word m) (ψ : A → ℂ) :
    ((M * W).submatrix (fun b => (raw,b)) id *ᵥ ψ) =
      (fun b => (M *ᵥ (W *ᵥ ψ)) (raw,b)) := by
  rw [Matrix.mulVec_mulVec]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exact planned fixed-raw replay under authenticated pad transport at each
cut. The only retained quantum operator outside the pads is the iterated
ciphertext Fourier coefficient. The theorem jointly treats the original
independent measured masks while holding the final live key fixed. -/
theorem physicalLoadedSuffix_eq_twirled {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ) (last : ℕ)
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ) (hW : ∀ k, k < last → (W k)ᴴ * W k = 1)
    (M : ∀ k, Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (m k)) (accept : ∀ k, Word (m k) → Finset (Word (m k)))
    (P : ∀ k h, FutureUseMasks m k h → Matrix (V k) (V k) ℂ)
    (phase : ∀ k h, Key (m k) → FutureUseMasks m (k+1) h → ZMod 2)
    (hPrep : ∀ k h, physicalReadPathEnd k (h+1) = last → ∀ (p : Key (m k)) (tail : FutureUseMasks m (k+1) h) (ψ : V k → ℂ),
      W k *ᵥ (P k (h+1) (p,tail) *ᵥ ψ) = PauliBinary.sign (phase k h p tail) •
        measuredBasisPad p (((1 : Matrix (Word (m k)) (Word (m k)) ℂ) ⊗ₖ P (k+1) h tail) *ᵥ (U k *ᵥ ψ)))
    (k h : ℕ) (hEnd : physicalReadPathEnd k h = last) (G : Matrix (V k) (V k) ℂ) (ψ : V k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, physicalLoadedSuffix m V W M raw accept k h p
        (amplitudeDensity (G *ᵥ (P k h p *ᵥ ψ)))) =
      twirledLoadedSuffix m V W U M raw accept (fun j => P j 0 ()) k h G ψ := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ •
      (∑ p : Unit, amplitudeDensity (G *ᵥ (P k 0 p *ᵥ ψ))) =
      amplitudeDensity (G *ᵥ (P k 0 () *ᵥ ψ))
    simp
  | succ h ih =>
    have hk : k < last := by
      rw [← hEnd, physicalReadPathEnd_eq_add]
      omega
    let Tail := FutureUseMasks m (k+1) h
    let tailMap (p : Tail) := physicalLoadedSuffix m V W M raw accept (k+1) h p
    let E (q : Key (m k)) (p : Tail) : Density (V (k+1)) :=
      if raw k + q.1 ∈ accept k (raw k) then
        amplitudeDensity (fun b => (M k *ᵥ (W k *ᵥ (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ)))) (raw k,b))
      else 0
    have hStep (q : Key (m k)) (p : Tail) :
        (physicalLoadedSuffix m V W M raw accept k (h+1) (q,p))
          (amplitudeDensity (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ))) = tailMap p (E q p) := by
      let K := (M k * W k).submatrix (fun b => (raw k,b)) id
      by_cases ok : raw k + q.1 ∈ accept k (raw k)
      · have hh : physicalLoadedSuffix m V W M raw accept k (h+1) (q,p) =
            (tailMap p).comp (conjugation K) := by
          rw [physicalLoadedSuffix]
          exact if_pos ok
        rw [hh]
        change tailMap p (K * amplitudeDensity (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ)) * Kᴴ) = tailMap p (E q p)
        have hK := mulvec_selected (W k) (M k) (raw k) (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ))
        rw [← density_mulVec, show K *ᵥ (G *ᵥ (P k (h+1) (q,p) *ᵥ ψ)) = _ from hK]
        simp only [E, if_pos ok]
      · have hh : physicalLoadedSuffix m V W M raw accept k (h+1) (q,p) = 0 := by
          rw [physicalLoadedSuffix]
          exact if_neg ok
        rw [hh]
        simp only [E, if_neg ok, LinearMap.zero_apply, map_zero]
    let Gnext (q : Key (m k)) := retainedPauliResidual
      (keepMeasuredWord (M k * (W k * G * (W k)ᴴ))) q (raw k)
    let nextState (q : Key (m k)) (y : Word (m k)) :=
      measuredWordSlice (A := V (k+1)) (y + q.1) *ᵥ (U k *ᵥ ψ)
    have hCut (p : Tail) :
        (Fintype.card (Key (m k)) : ℂ)⁻¹ • (∑ q : Key (m k), E q p) =
        ∑ q : Key (m k), ∑ y ∈ accept k (raw k),
          amplitudeDensity (Gnext q *ᵥ (P (k+1) h p *ᵥ nextState q y)) := by
      rw [show _ = _ from loadedRawRead_sharedResidual_survivingPad (W k) (hW k hk) G (M k)
        (accept k) (raw k) (fun q => P k (h+1) (q,p) *ᵥ ψ) (U k *ᵥ ψ)
        (P (k+1) h p) (fun q => phase k h q p)
        (fun q => hPrep k h hEnd q p ψ)]
      simp only [Gnext, nextState, density_mulVec, Matrix.mul_sum, Matrix.sum_mul]
    change (Fintype.card (Key (m k) × Tail) : ℂ)⁻¹ •
      (∑ u : Key (m k) × Tail,
        physicalLoadedSuffix m V W M raw accept k (h+1) (u.1,u.2)
          (amplitudeDensity (G *ᵥ (P k (h+1) (u.1,u.2) *ᵥ ψ)))) = _
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type]
    simp only [hStep]
    change ((Fintype.card Tail : ℂ)⁻¹ * (Fintype.card (Key (m k)) : ℂ)⁻¹) •
      (∑ q : Key (m k), ∑ p : Tail, tailMap p (E q p)) =
      (_ : Density (V (physicalReadPathEnd (k+1) h)))
    have swap : (∑ q : Key (m k), ∑ p : Tail, tailMap p (E q p)) =
        ∑ p : Tail, ∑ q : Key (m k), tailMap p (E q p) := Finset.sum_comm
    rw [swap, ← smul_smul]
    have hSum :
        (Fintype.card (Key (m k)) : ℂ)⁻¹ •
            (∑ p : Tail, ∑ q : Key (m k), tailMap p (E q p)) =
          ∑ p : Tail, tailMap p
            ((Fintype.card (Key (m k)) : ℂ)⁻¹ • ∑ q : Key (m k), E q p) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [map_smul, map_sum]
    rw [hSum]
    simp only [hCut, map_sum]
    have hComm :
        (∑ p : Tail, ∑ q : Key (m k), ∑ y ∈ accept k (raw k),
          tailMap p (amplitudeDensity (Gnext q *ᵥ (P (k+1) h p *ᵥ nextState q y)))) =
        ∑ q : Key (m k), ∑ y ∈ accept k (raw k), ∑ p : Tail,
          tailMap p (amplitudeDensity (Gnext q *ᵥ (P (k+1) h p *ᵥ nextState q y))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hComm]
    simp only [twirledLoadedSuffix]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) hEnd (Gnext q) (nextState q y)

/-- The inner accepted labels of one fixed raw view. Keeping the decoded
condition as a finite subtype records zero mass for unavailable branches. -/
def FutureUseOutcomes (m : ℕ → ℕ) (raw : ∀ k, Word (m k))
    (accept : ∀ k, Word (m k) → Finset (Word (m k))) (k : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => ↥(accept k (raw k)) × FutureUseOutcomes m raw accept (k+1) h

noncomputable instance futureUseOutcomesFintype (m : ℕ → ℕ) (raw : ∀ k, Word (m k))
    (accept : ∀ k, Word (m k) → Finset (Word (m k))) (k h : ℕ) :
    Fintype (FutureUseOutcomes m raw accept k h) := by
  induction h generalizing k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI : Fintype (FutureUseOutcomes m raw accept (k+1) h) := ih (k+1)
    exact inferInstanceAs (Fintype (↥(accept k (raw k)) × FutureUseOutcomes m raw accept (k+1) h))

/-- The terminal residual sees only the raw reports and Pauli labels. It has
no argument for the initial plaintext state or any accepted inner label. -/
noncomputable def loadedSuffixOuter (m : ℕ → ℕ) (V : ℕ → Type u) [∀ k, Fintype (V k)]
    (W : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (m k)) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (V k) (V k) ℂ →
      Matrix (V (physicalReadPathEnd k h)) (V (physicalReadPathEnd k h)) ℂ
  | _, 0, _, G => G
  | k, h+1, q, G =>
      let J := M k * (W k * G * (W k)ᴴ)
      let R := retainedPauliResidual (keepMeasuredWord J) q.1 (raw k)
      loadedSuffixOuter m V W M raw (k+1) h q.2 R

/-- The corresponding ideal under-pad state can depend on both kinds of
labels. It has no access to the ciphertext-level adversarial operator. -/
noncomputable def loadedSuffixPlain (m : ℕ → ℕ) (V : ℕ → Type u)
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (raw : ∀ k, Word (m k)) (accept : ∀ k, Word (m k) → Finset (Word (m k))) :
    (k h : ℕ) → FutureUseMasks m k h → FutureUseOutcomes m raw accept k h →
      (V k → ℂ) → (V (physicalReadPathEnd k h) → ℂ)
  | _, 0, _, _, ψ => ψ
  | k, h+1, q, y, ψ =>
      let φ := measuredWordSlice (A := V (k+1)) ((y.1 : Word (m k)) + q.1.1) *ᵥ (U k *ᵥ ψ)
      loadedSuffixPlain m V U raw accept (k+1) h q.2 y.2 φ

set_option backward.isDefEq.respectTransparency false in
/-- Separate complete outer histories from all compatible inner outcomes.
Every inner branch of a fixed complete history has the exact same terminal
ciphertext operator, with the final pad between it and the plaintext. -/
theorem twirledLoadedSuffix_complete_histories {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (m : ℕ → ℕ)
    (W U : ∀ k, Matrix (Word (m k) × V (k+1)) (V k) ℂ)
    (M : ∀ k, Matrix (Word (m k) × V (k+1)) (Word (m k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (m k)) (accept : ∀ k, Word (m k) → Finset (Word (m k)))
    (P : ∀ k, Matrix (V k) (V k) ℂ)
    (k h : ℕ) (G : Matrix (V k) (V k) ℂ) (ψ : V k → ℂ) :
    twirledLoadedSuffix m V W U M raw accept P k h G ψ =
      ∑ q : FutureUseMasks m k h, ∑ y : FutureUseOutcomes m raw accept k h,
        amplitudeDensity (loadedSuffixOuter m V W M raw k h q G *ᵥ
          (P (physicalReadPathEnd k h) *ᵥ loadedSuffixPlain m V U raw accept k h q y ψ)) := by
  induction h generalizing k with
  | zero =>
    change amplitudeDensity (G *ᵥ (P k *ᵥ ψ)) =
      ∑ _ : Unit, ∑ _ : Unit, amplitudeDensity (G *ᵥ (P k *ᵥ ψ))
    simp
  | succ h ih =>
    let Q := FutureUseMasks m (k+1) h
    let Y := FutureUseOutcomes m raw accept (k+1) h
    let D := Density (V (physicalReadPathEnd (k+1) h))
    let F (q : Key (m k)) (y : Word (m k)) (p : Q) (t : Y) : D :=
      let J := M k * (W k * G * (W k)ᴴ)
      let R := retainedPauliResidual (keepMeasuredWord J) q (raw k)
      let φ := measuredWordSlice (A := V (k+1)) (y + q.1) *ᵥ (U k *ᵥ ψ)
      amplitudeDensity (loadedSuffixOuter m V W M raw (k+1) h p R *ᵥ
        (P (physicalReadPathEnd (k+1) h) *ᵥ loadedSuffixPlain m V U raw accept (k+1) h p t φ))
    simp only [twirledLoadedSuffix, ih]
    change (∑ q : Key (m k), ∑ y ∈ accept k (raw k), ∑ p : Q, ∑ t : Y, F q y p t) =
      ∑ p : Key (m k) × Q, ∑ t : ↥(accept k (raw k)) × Y,
        F p.1 t.1 p.2 t.2
    rw [Fintype.sum_prod_type (fun p : Key (m k) × Q => ∑ t : ↥(accept k (raw k)) × Y,
      F p.1 t.1 p.2 t.2)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_coe_sort (accept k (raw k)) (fun y => ∑ p : Q, ∑ t : Y, F q y p t)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Fintype.sum_prod_type (fun t : ↥(accept k (raw k)) × Y => F q t.1 p t.2)).symm

private abbrev LiveUsePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev DiscardUsePads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the full suffix induction directly to the original jointly sampled
pad table of the fourteen injections. The routed preparation hypothesis
uses this table and no independently initialized ciphertext at later cuts. -/
theorem originalUseSuffixPads_eq_twirled {v : ℕ} {V : ℕ → Type u}
    [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (W U : ∀ k, Matrix (Word (nativeUseLayerGroupWidth v k) × V (k+1)) (V k) ℂ)
    (hW : ∀ k, k < 14*10 → (W k)ᴴ * W k = 1)
    (M : ∀ k, Matrix (Word (nativeUseLayerGroupWidth v k) × V (k+1))
      (Word (nativeUseLayerGroupWidth v k) × V (k+1)) ℂ)
    (raw : ∀ k, Word (nativeUseLayerGroupWidth v k))
    (accept : ∀ k, Word (nativeUseLayerGroupWidth v k) → Finset (Word (nativeUseLayerGroupWidth v k)))
    (P : LiveUsePads v → DiscardUsePads v → ∀ k h,
      FutureUseMasks (nativeUseLayerGroupWidth v) k h → Matrix (V k) (V k) ℂ)
    (phase : LiveUsePads v → DiscardUsePads v → ∀ k h,
      Key (nativeUseLayerGroupWidth v k) → FutureUseMasks (nativeUseLayerGroupWidth v) (k+1) h → ZMod 2)
    (hPrep : ∀ l d k h, physicalReadPathEnd k (h+1) = 14*10 → ∀ (p : Key (nativeUseLayerGroupWidth v k))
      (tail : FutureUseMasks (nativeUseLayerGroupWidth v) (k+1) h) (ψ : V k → ℂ),
      W k *ᵥ (P l d k (h+1) (p,tail) *ᵥ ψ) = PauliBinary.sign (phase l d k h p tail) •
        measuredBasisPad p (((1 : Matrix (Word (nativeUseLayerGroupWidth v k))
          (Word (nativeUseLayerGroupWidth v k)) ℂ) ⊗ₖ P l d (k+1) h tail) *ᵥ (U k *ᵥ ψ)))
    (G : Matrix (V 0) (V 0) ℂ) (ψ : V 0 → ℂ) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let p := originalUseSuffixPadEquiv split tr π b o
        physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M raw accept 0 (14*10) p.2.1
          (amplitudeDensity (G *ᵥ (P p.1 p.2.2 0 (14*10) p.2.1 *ᵥ ψ)))) =
    ((Fintype.card (LiveUsePads v) : ℂ)⁻¹ * (Fintype.card (DiscardUsePads v) : ℂ)⁻¹) •
      (∑ l : LiveUsePads v, ∑ d : DiscardUsePads v,
        twirledLoadedSuffix (nativeUseLayerGroupWidth v) V W U M raw accept (fun j => P l d j 0 ())
          0 (14*10) G ψ) := by
  let E := originalUseSuffixPadEquiv split tr π b
  let T := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
  let a := (Fintype.card (LiveUsePads v) : ℂ)⁻¹ * (Fintype.card (DiscardUsePads v) : ℂ)⁻¹
  let z := (Fintype.card T : ℂ)⁻¹
  let F (l : LiveUsePads v) (d : DiscardUsePads v) (p : T) :=
    physicalLoadedSuffix (nativeUseLayerGroupWidth v) V W M raw accept 0 (14*10) p
      (amplitudeDensity (G *ᵥ (P l d 0 (14*10) p *ᵥ ψ)))
  have hCard : (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ = a * z := by
    rw [Fintype.card_congr E]
    simp only [a, z, Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
    ring
  change _ • (∑ o, F (E o).1 (E o).2.2 (E o).2.1) = _
  rw [Equiv.sum_comp E (fun p => F p.1 p.2.2 p.2.1), hCard]
  rw [Fintype.sum_prod_type (fun p : LiveUsePads v × T × DiscardUsePads v => F p.1 p.2.2 p.2.1)]
  have swap (l : LiveUsePads v) : (∑ p : T × DiscardUsePads v, F l p.2 p.1) =
      ∑ d : DiscardUsePads v, ∑ p : T, F l d p := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp only [swap]
  rw [← smul_smul]
  apply congrArg (a • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hEnd : physicalReadPathEnd 0 (14*10) = 14*10 := by
    rw [physicalReadPathEnd_eq_add, Nat.zero_add]
  exact physicalLoadedSuffix_eq_twirled (nativeUseLayerGroupWidth v) (14*10) W U hW M raw accept
    (P l d) (phase l d) (hPrep l d) 0 (14*10) hEnd G ψ

end QSampVerif.CCZInjection
