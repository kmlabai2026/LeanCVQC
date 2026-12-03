import Theorems.Lem_QSampVerif_TrapMeasurementTail
import Theorems.Lem_QSampVerif_TrapCodeReportAggregation

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix Classical

/-- The measured key translation preserves the observed raw report. It changes only the
mask for the measured basis. -/
def MeasurementBasis.translateKey {ι : Type*} (B : MeasurementBasis) (e : Pad ι) (p : Pad ι) : Pad ι :=
  match B with
  | .z => ⟨p.x + e.x, p.z⟩
  | .x => ⟨p.x, p.z + e.z⟩

private theorem add_self_binary (a : ZMod 2) : a + a = 0 := by decide +revert

private theorem word_add_self_low {ι : Type*} (a : BinaryWord ι) : a + a = 0 :=
  funext fun i => add_self_binary (a i)

/-- A bijection on consumed pads, retaining the complete raw report and any spectator key. -/
def MeasurementBasis.translateKeyEquiv {ι : Type*} (B : MeasurementBasis) (e : Pad ι) : Equiv.Perm (Pad ι) :=
  Function.Involutive.toPerm (B.translateKey e) (by
    intro p
    cases p with
    | mk x z =>
      cases B <;> simp [MeasurementBasis.translateKey, add_assoc, word_add_self_low])

/-- The fixed physical error passes every check on valid words exactly when its unpermuted
flip avoids the measured traps and belongs to the inner check space. -/
def MeasurementBasis.undetectedFlip (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e : Pad (Fin 3 × Fin (7 ^ v))) : Prop :=
  let a := B.flipMask e ∘ π
  (∀ i, a (B.trapSlot, i) = 0) ∧ dataPart a ∈ Steane.checks v

private theorem strictDecZ_low_shift (v : ℕ) (y a : BinaryWord (Fin (7 ^ v))) (b : Bool)
    (h : strictDecZ (Steane.checks v) y = some b) (ha : Steane.binaryWeight a < 3 ^ v) :
    strictDecZ (Steane.checks v) (y + a) = if a ∈ Steane.checks v then some b else none := by
  let C := Steane.checks v
  have hPred (w : BinaryWord (Fin (7 ^ v))) :
      (∀ z ∈ C, z ⬝ᵥ w = 0) ↔ w ∈ binDual C := Iff.rfl
  change strictDecZ C y = some b at h
  unfold strictDecZ at h ⊢
  by_cases hy : y ∈ binDual C
  · rw [if_pos ((hPred y).2 hy)] at h
    have hB := Option.some.inj h
    have he : y + a ∈ binDual C ↔ a ∈ binDual C :=
      (binDual C).add_mem_iff_right hy
    by_cases hA : a ∈ binDual C
    · have hC : a ∈ C := by
        by_contra hn
        exact (not_le_of_gt ha) ((Steane.logical_binary_distance v).2 ⟨a, hA, hn, rfl⟩)
      rw [if_pos ((hPred (y + a)).2 (he.2 hA)), if_pos hC]
      have hZero : ((fun _ => (1 : ZMod 2)) ⬝ᵥ a) = 0 := by
        simpa [dotProduct] using ((Steane.mem_checks_iff v a).1 hC).2
      rw [dotProduct_add, hZero, add_zero, hB]
    · have hC : a ∉ C := fun hC => hA (Steane.checks_le_binDual v hC)
      rw [if_neg ((hPred (y + a)).not.mpr (he.not.mpr hA)), if_neg hC]
  · rw [if_neg ((hPred y).not.mpr hy)] at h
    cases h

private theorem strictDecX_eq_Z (v : ℕ) (y : BinaryWord (Fin (7 ^ v))) :
    strictDecX (Steane.checks v) y = strictDecZ (Steane.checks v) y := by
  unfold strictDecX strictDecZ
  rfl

private theorem dataPart_flipWeight_le (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e : Pad (Fin 3 × Fin (7 ^ v))) :
    Steane.binaryWeight (dataPart (B.flipMask e ∘ π)) ≤ (B.flipSupport e).card := by
  let f : Fin (7 ^ v) ↪ Fin 3 × Fin (7 ^ v) :=
    ⟨fun i => π (0, i), fun _ _ h => congrArg Prod.snd (π.injective h)⟩
  rw [Steane.binaryWeight, ← Finset.card_map f]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩

private theorem flip_index (B : MeasurementBasis) (v : ℕ)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) :
    ((raw + B.flipMask p) ∘ π) =
      ((raw + B.flipMask (B.translateKey e p)) ∘ π) + (B.flipMask e ∘ π) := by
  cases B <;> funext i <;>
    simp [MeasurementBasis.flipMask, MeasurementBasis.translateKey, Pi.add_apply,
      add_assoc, add_self_binary]

private theorem decode_some_trap_clear {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) (b : Bool) (h : B.decode v π p raw = some b) :
    ∀ j, ((raw + B.flipMask p) ∘ π) (B.trapSlot,j) = 0 := by
  cases B with
  | z =>
    have h' : (if zeroTraps (rawZIndex π p raw)
        then strictDecZ (Steane.checks v) (dataPart (rawZIndex π p raw)) else none) = some b := h
    by_cases hz : zeroTraps (rawZIndex π p raw)
    · exact hz
    · rw [if_neg hz] at h'
      cases h'
  | x =>
    let _ : Decidable (plusPart (rawXIndex π p raw) = 0) := Classical.propDecidable _
    have h' : (if plusPart (rawXIndex π p raw) = 0
        then strictDecX (Steane.checks v) (dataPart (rawXIndex π p raw)) else none) = some b := h
    by_cases hx : plusPart (rawXIndex π p raw) = 0
    · exact congrFun hx
    · rw [if_neg hx] at h'
      cases h'

/-- Two versions of the same original raw report cannot both satisfy
their physical trap checks when the translated flip hits a checked trap.
This criterion is independent of the total Pauli weight. -/
theorem MeasurementBasis.decode_translate_trap_zero {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) (b : Bool) (h : B.decode v π p raw = some b)
    (hTrap : ¬ (B.flipSupport e).map π.symm.toEmbedding ⊆ B.unchecked) :
    B.decode v π (B.translateKey e p) raw = none := by
  cases he : B.decode v π (B.translateKey e p) raw with
  | none => rfl
  | some c =>
    exfalso
    apply hTrap
    have h0 := decode_some_trap_clear B π p raw b h
    have h1 := decode_some_trap_clear B π (B.translateKey e p) raw c he
    have hx (j : Fin (7 ^ v)) : B.flipMask e (π (B.trapSlot,j)) = 0 := by
      have hz := congrFun (flip_index B v π e p raw) (B.trapSlot,j)
      change ((raw + B.flipMask p) ∘ π) (B.trapSlot,j) =
        ((raw + B.flipMask (B.translateKey e p)) ∘ π) (B.trapSlot,j) + B.flipMask e (π (B.trapSlot,j)) at hz
      rw [h0 j,h1 j,zero_add] at hz
      exact hz.symm
    intro x hx'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx'
    change π.symm j ∈ ((Finset.univ : Finset (Fin 3)).erase B.trapSlot).product Finset.univ
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,Finset.mem_univ _⟩
    intro hslot
    have hj' := (Finset.mem_filter.mp hj).2
    apply hj'
    have ha := hx (π.symm j).2
    have hPair : (B.trapSlot,(π.symm j).2) = π.symm j := Prod.ext hslot.symm rfl
    rw [hPair,Equiv.apply_symm_apply] at ha
    exact ha

/-- At a report valid under the translated consumed key, the original low-weight attack
either preserves the same logical bit or rejects. The choice is independent of the report. -/
theorem MeasurementBasis.decode_lowWeight {v : ℕ} (B : MeasurementBasis)
    (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (raw : Block (Fin (7 ^ v))) (b : Bool) (hLow : (B.flipSupport e).card < 3 ^ v)
    (h : B.decode v π (B.translateKey e p) raw = some b) :
    B.decode v π p raw = if B.undetectedFlip v π e then some b else none := by
  let y := (raw + B.flipMask (B.translateKey e p)) ∘ π
  let a := B.flipMask e ∘ π
  have hRaw : (raw + B.flipMask p) ∘ π = y + a := flip_index B v π e p raw
  have hWeight : Steane.binaryWeight (dataPart a) < 3 ^ v :=
    (dataPart_flipWeight_le B v π e).trans_lt hLow
  let clear (w : Block (Fin (7 ^ v))) := ∀ i, w (B.trapSlot, i) = 0
  have hK (p' : Pad (Fin 3 × Fin (7 ^ v))) :
      B.decode v π p' raw =
        if clear ((raw + B.flipMask p') ∘ π) then
          strictDecZ (Steane.checks v) (dataPart ((raw + B.flipMask p') ∘ π)) else none := by
    cases B with
    | z =>
      unfold MeasurementBasis.decode decodeRawZ
      exact if_congr Iff.rfl rfl rfl
    | x =>
      unfold MeasurementBasis.decode decodeRawX
      letI : Decidable (plusPart (rawXIndex π p' raw) = 0) := Classical.propDecidable _
      exact if_congr funext_iff (strictDecX_eq_Z v _) rfl
  rw [hK] at h
  change (if clear y then strictDecZ (Steane.checks v) (dataPart y) else none) = some b at h
  by_cases ht : clear y
  · rw [if_pos ht] at h
    have hCheck : clear (y + a) ↔ clear a := by
      exact forall_congr' fun j => by
        change y (B.trapSlot, j) + a (B.trapSlot, j) = 0 ↔ _
        rw [ht j, zero_add]
    rw [hK, hRaw]
    have hData : dataPart (y + a) = dataPart y + dataPart a := rfl
    have hUndetect : B.undetectedFlip v π e ↔ clear a ∧ dataPart a ∈ Steane.checks v := Iff.rfl
    by_cases ha : clear a
    · rw [if_pos (hCheck.2 ha), hData, strictDecZ_low_shift v (dataPart y) (dataPart a) b h hWeight]
      simp only [hUndetect, ha, true_and]
    · rw [if_neg (hCheck.not.mpr ha), if_neg (hUndetect.not.mpr (fun h => ha h.1))]
  · rw [if_neg ht] at h
    cases h

/-- The removed Pauli contributes this branch phase. It has no effect on the retained
density, even when the measured block is entangled with a reference. -/
def MeasurementBasis.reportPhase {ι : Type*} [Fintype ι] (B : MeasurementBasis)
    (e p : Pad ι) (raw : BinaryWord ι) : ℂ :=
  match B with
  | .z => sign (e.z ⬝ᵥ (raw + e.x))
  | .x => sign ((raw ⬝ᵥ e.x) + (e.z ⬝ᵥ p.x))

theorem MeasurementBasis.reportPhase_unit {ι : Type*} [Fintype ι] (B : MeasurementBasis)
    (e p : Pad ι) (raw : BinaryWord ι) :
    B.reportPhase e p raw * star (B.reportPhase e p raw) = 1 := by
  have h (a : ZMod 2) : sign a * star (sign a) = 1 := by
    by_cases h : a = 0 <;> simp [sign, h]
  cases B <;> exact h _

/-- Translate the consumed key through the actual Pauli, keeping the same raw report. -/
theorem MeasurementBasis.amplitude_translateKey {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (B : MeasurementBasis) (π : Equiv.Perm ι) (e p : Pad ι)
    (φ : BinaryWord ι → Ref → ℂ) (raw : BinaryWord ι) (r : Ref) :
    B.amplitude (encrypt (Equiv.refl _) e (encrypt π p φ)) raw r =
      B.reportPhase e p raw * B.amplitude (encrypt π (B.translateKey e p) φ) raw r := by
  cases B
  · have h : raw + e.x + p.x = raw + (p.x + e.x) := by abel
    simp only [MeasurementBasis.amplitude, MeasurementBasis.reportPhase, MeasurementBasis.translateKey,
      encrypt, rawZIndex, Function.comp_id, Equiv.coe_refl, h]
  · have h : raw + e.z + p.z = raw + (p.z + e.z) := by abel
    simp only [MeasurementBasis.amplitude, MeasurementBasis.reportPhase,
      MeasurementBasis.translateKey, fourier_encrypt, rawXIndex, Equiv.coe_refl,
      Function.comp_id, h, add_dotProduct, sign_add]
    ring

private theorem MeasurementBasis.amplitude_of_rejected {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (r : Ref)
    (h : B.decode v π p raw = none) :
    B.amplitude (encrypt π p (encodeWithTraps v ψ)) raw r = 0 := by
  cases B
  · change decodeRawZ (strictDecZ (Steane.checks v)) π p raw = none at h
    change encrypt π p (encodeWithTraps v ψ) raw r = 0
    rw [decodeRawZ_branch, h]
  · change decodeRawX (strictDecX (Steane.checks v)) π p raw = none at h
    change fourier (encrypt π p (encodeWithTraps v ψ)) raw r = 0
    rw [decodeRawX_branch, h]

/-- The fine raw record is kept in the attacked and honest executions. For a low-weight
Pauli its decoded branch density is precisely the honest raw-record branch with the
translated consumed key, or zero if the fixed flip fails the checks. -/
theorem MeasurementBasis.rawDensity_lowWeight {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e p : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (b : Bool) (r s : Ref)
    (hLow : (B.flipSupport e).card < 3 ^ v) :
    let attacked := B.amplitude (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) raw
    let p' := B.translateKey e p
    let honest := B.amplitude (encrypt π p' (encodeWithTraps v ψ)) raw
    (if B.decode v π p raw = some b then attacked r * star (attacked s) else 0) =
      if B.undetectedFlip v π e ∧ B.decode v π p' raw = some b then honest r * star (honest s) else 0 := by
  dsimp only
  let p' := B.translateKey e p
  let f := B.amplitude (encrypt π p' (encodeWithTraps v ψ)) raw
  let z := B.reportPhase e p raw
  have hz := B.reportPhase_unit e p raw
  have he : (z * f r) * star (z * f s) = f r * star (f s) := by
    rw [star_mul]
    calc
      _ = (z * star z) * (f r * star (f s)) := by ring
      _ = _ := by rw [hz, one_mul]
  simp only [B.amplitude_translateKey]
  change (if B.decode v π p raw = some b then (z * f r) * star (z * f s) else 0) =
    if B.undetectedFlip v π e ∧ B.decode v π p' raw = some b then f r * star (f s) else 0
  rw [he]
  cases hd : B.decode v π p' raw with
  | none =>
    have hr : f r = 0 := B.amplitude_of_rejected v π p' ψ raw r hd
    simp [hr]
  | some t =>
    have hdec := B.decode_lowWeight π e p raw t hLow hd
    by_cases hOk : B.undetectedFlip v π e <;>
      simp [hdec, hOk]


/-- The two independently uniform binary masks comprise the entire pad register. -/
def padComponents (ι : Type*) : BinaryWord ι × BinaryWord ι ≃ Pad ι where
  toFun x := ⟨x.1, x.2⟩
  invFun p := (p.x, p.z)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Subnormalized retained density for one prescribed raw report and decoded bit. -/
noncomputable def MeasurementBasis.decodedDensity {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (p : Pad (Fin 3 × Fin (7 ^ v)))
    (φ : Block (Fin (7 ^ v)) → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (b : Bool) (r s : Ref) : ℂ :=
  if B.decode v π p raw = some b then B.amplitude φ raw r * star (B.amplitude φ raw s) else 0

/-- Averaging only the consumed pad gives the same complete retained raw-record
instrument as the identity Pauli if the fixed low-weight flip passes. -/
theorem MeasurementBasis.sumDecodedDensity_lowWeight {Ref : Type*} (B : MeasurementBasis)
    (v : ℕ) (π : Equiv.Perm (Fin 3 × Fin (7 ^ v))) (e : Pad (Fin 3 × Fin (7 ^ v)))
    (ψ : Bool → Ref → ℂ) (raw : Block (Fin (7 ^ v))) (b : Bool) (r s : Ref)
    (hLow : (B.flipSupport e).card < 3 ^ v) :
    (∑ xy : Block (Fin (7 ^ v)) × Block (Fin (7 ^ v)),
      let p := padComponents _ xy
      B.decodedDensity v π p (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) raw b r s) =
      if B.undetectedFlip v π e then
        ∑ xy : Block (Fin (7 ^ v)) × Block (Fin (7 ^ v)),
          let p := padComponents _ xy
          B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) raw b r s
      else 0 := by
  let I := Fin 3 × Fin (7 ^ v)
  let z : Pad I → ℂ := fun p => B.decodedDensity v π p (encrypt π p (encodeWithTraps v ψ)) raw b r s
  let t := (padComponents I).trans ((B.translateKeyEquiv e).trans (padComponents I).symm)
  have h (p : Pad I) :
      B.decodedDensity v π p (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v ψ))) raw b r s =
        if B.undetectedFlip v π e then z (B.translateKey e p) else 0 := by
    dsimp only [z, MeasurementBasis.decodedDensity]
    rw [B.rawDensity_lowWeight v π e p ψ raw b r s hLow]
    by_cases h : B.undetectedFlip v π e <;> simp only [h, true_and, false_and, if_true, if_false]
  simp only [h]
  by_cases hdet : B.undetectedFlip v π e
  · simp only [hdet, if_true]
    exact Equiv.sum_comp t (fun xy => z (padComponents I xy))
  · simp [hdet]

end QSampVerif.TrapCode
