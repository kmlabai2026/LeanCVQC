import Definitions.Def_QAlgorithms_Defs_Circuit
import Theorems.Lem_QSampVerif_NativeFirstSuccess

set_option autoImplicit false

namespace QSampVerif.NativeFirstSuccess

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix

/-- An embedded operator sums only over the local payload, holding every
wire outside the embedding fixed. -/
theorem embedOp_mulVec_fiber {n k : ℕ} (e : Fin k ↪ Fin n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState n) (x : Qubits n) :
    (embedOp M e *ᵥ ψ) x = ∑ v : Qubits k, M (x ∘ e) v * ψ (Steane.replaceBits e x v) := by
  classical
  let compatible (y : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range e → x a = y a
  have hIn (v : Qubits k) : Steane.replaceBits e x v ∘ e = v := funext (Steane.replaceBits_inside _ _ _)
  have hCompatible (v : Qubits k) : compatible (Steane.replaceBits e x v) :=
    fun a ha => (Steane.replaceBits_outside e x v a ha).symm
  have hReplace (y : Qubits n) (hy : compatible y) :
      Steane.replaceBits e x (y ∘ e) = y := by
    funext a
    by_cases h : a ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      exact Steane.replaceBits_inside _ _ _ j
    · exact (Steane.replaceBits_outside e x (y ∘ e) a h).trans (hy a h)
  change (∑ y : Qubits n, (if compatible y then M (x ∘ e) (y ∘ e) else 0) * ψ y) = _
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => y ∘ e) (fun v _ => Steane.replaceBits e x v) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_univ (y ∘ e)
  · intro v _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCompatible v⟩
  · intro y hy
    exact hReplace _ (Finset.mem_filter.mp hy).2
  · intro v _
    exact hIn v
  · intro y hy
    rw [hReplace _ (Finset.mem_filter.mp hy).2]

private theorem localOperator_action {n r k : ℕ} (L : Layout n r k) (source : Fin k ↪ Fin n)
    (ψ : QState n) (x : Qubits n) (M : Matrix (Qubits k) (Qubits k) ℂ)
    (hRead : selectBasis L x ∘ outputWire L = x ∘ source)
    (hReplace : ∀ v, selectBasis L (Steane.replaceBits source x v) =
      Steane.replaceBits (outputWire L) (selectBasis L x) v) :
    (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x) =
      (embedOp M source *ᵥ ψ) x := by
  rw [embedOp_mulVec_fiber, embedOp_mulVec_fiber, hRead]
  apply Finset.sum_congr rfl
  intro v _
  rw [← hReplace v, circuit_apply]

theorem localOperator_action_first {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (i : Fin r) (hFirst : firstAt (readAccepted L x) i.val = true) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x) =
      (embedOp M (candidateWire L i) *ᵥ ψ) x :=
  localOperator_action L _ ψ x M (funext (selectBasis_output_first L x hSeen hSelected i hFirst))
    (selectBasis_replace_first L x hSeen hSelected i hFirst)

theorem localOperator_action_fallback {n r k : ℕ} (L : Layout n r k) (ψ : QState n) (x : Qubits n)
    (hSeen : ∀ j, x (L (.seen j)) = false) (hSelected : ∀ j, x (L (.selected j)) = false)
    (hNone : ∀ i : Fin r, x (L (.accept i)) = false) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x) =
      (embedOp M (outputWire L) *ᵥ ψ) x :=
  localOperator_action L _ ψ x M (funext (selectBasis_output_fallback L x hSeen hSelected hNone))
    (selectBasis_replace_fallback L x hSeen hSelected hNone)

private noncomputable def selectEquiv {n r k : ℕ} (L : Layout n r k) : Qubits n ≃ Qubits n :=
  Equiv.ofBijective (selectBasis L) ⟨selectBasis_injective L, Finite.surjective_of_injective (selectBasis_injective L)⟩

/-- The expectation of an arbitrary output effect, with the original first
selected attempt recorded. This also accepts entangled prefix data. -/
theorem circuit_effect_first {n r k : ℕ} (L : Layout n r k) (ψ : QState n)
    (hClean : ∀ x, ψ x ≠ 0 → (∀ j, x (L (.seen j)) = false) ∧ (∀ j, x (L (.selected j)) = false))
    (i : Fin r) (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (circuit L) ψ
    (∑ y : Qubits n, if y (L (.selected i)) then
      star (out y) * (embedOp M (outputWire L) *ᵥ out) y else 0) =
    ∑ x : Qubits n, if firstAt (readAccepted L x) i.val then
      star (ψ x) * (embedOp M (candidateWire L i) *ᵥ ψ) x else 0 := by
  dsimp only
  symm
  refine Fintype.sum_equiv (selectEquiv L) _ _ (fun x => ?_)
  have hApply : selectEquiv L x = selectBasis L x := rfl
  simp only [hApply]
  change (if firstAt (readAccepted L x) i.val then _ else _) =
    (if selectBasis L x (L (.selected i)) then _ else _)
  by_cases h : ψ x = 0
  · simp [circuit_apply, h]
  obtain ⟨hs, ht⟩ := hClean x h
  rw [selectBasis_selected L x hs ht]
  by_cases hFirst : firstAt (readAccepted L x) i.val
  · simp only [hFirst, if_true, circuit_apply, localOperator_action_first L ψ x hs ht i hFirst M]
  · simp [hFirst]

private theorem seenLast_false {n r k : ℕ} (L : Layout n r k) (x : Qubits n) :
    seenBefore (readAccepted L x) r = false ↔ ∀ i : Fin r, x (L (.accept i)) = false := by
  simp only [Bool.eq_false_iff]
  constructor
  · intro hn i h
    apply hn ((seenBefore_eq_true _ _).mpr ⟨i.val, i.isLt, by simpa [readAccepted, i.isLt] using h⟩)
  · intro hn ht
    obtain ⟨i, hi, h⟩ := (seenBefore_eq_true _ _).mp ht
    exact hn ⟨i, hi⟩ (by simpa [readAccepted, hi] using h)

/-- The fallback contribution to a local output effect is exactly the all-rejected
prefix branch, with the original fallback register. -/
theorem circuit_effect_fallback {n r k : ℕ} (L : Layout n r k) (ψ : QState n)
    (hClean : ∀ x, ψ x ≠ 0 → (∀ j, x (L (.seen j)) = false) ∧ (∀ j, x (L (.selected j)) = false))
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (circuit L) ψ
    (∑ y : Qubits n, if !(y (L (.seen (Fin.last r)))) then
      star (out y) * (embedOp M (outputWire L) *ᵥ out) y else 0) =
    ∑ x : Qubits n, if !(seenBefore (readAccepted L x) r) then
      star (ψ x) * (embedOp M (outputWire L) *ᵥ ψ) x else 0 := by
  dsimp only
  symm
  refine Fintype.sum_equiv (selectEquiv L) _ _ (fun x => ?_)
  have hApply : selectEquiv L x = selectBasis L x := rfl
  simp only [hApply]
  change (if !(seenBefore (readAccepted L x) r) then _ else _) =
    (if !(selectBasis L x (L (.seen (Fin.last r)))) then _ else _)
  by_cases h : ψ x = 0
  · simp [circuit_apply, h]
  obtain ⟨hs, ht⟩ := hClean x h
  rw [selectBasis_seen L x hs ht]
  change (if !(seenBefore (readAccepted L x) r) then _ else _) =
    (if !(seenBefore (readAccepted L x) r) then _ else _)
  by_cases hNone : seenBefore (readAccepted L x) r = false
  · have ha := (seenLast_false L x).mp hNone
    simp only [hNone, Bool.not_false, if_true, circuit_apply, localOperator_action_fallback L ψ x hs ht ha M]
  · have ha : seenBefore (readAccepted L x) r = true := Bool.eq_true_of_not_eq_false hNone
    simp [ha]


/-- The full local effect after selection is the sum over first successes
and the all-rejected fallback branch. No commutation or positivity of the
effect is needed for this exact coherent identity. -/
theorem circuit_effect_split {n r k : ℕ} (L : Layout n r k) (ψ : QState n)
    (hClean : ∀ x, ψ x ≠ 0 → (∀ j, x (L (.seen j)) = false) ∧ (∀ j, x (L (.selected j)) = false))
    (M : Matrix (Qubits k) (Qubits k) ℂ) :
    let out := runLayered (circuit L) ψ
    (∑ y : Qubits n, star (out y) * (embedOp M (outputWire L) *ᵥ out) y) =
      (∑ i : Fin r, ∑ x : Qubits n, if firstAt (readAccepted L x) i.val then
        star (ψ x) * (embedOp M (candidateWire L i) *ᵥ ψ) x else 0) +
      ∑ x : Qubits n, if !(seenBefore (readAccepted L x) r) then
        star (ψ x) * (embedOp M (outputWire L) *ᵥ ψ) x else 0 := by
  dsimp only
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  symm
  refine Fintype.sum_equiv (selectEquiv L) _ _ (fun x => ?_)
  change (∑ i : Fin r, if firstAt (readAccepted L x) i.val then
      star (ψ x) * (embedOp M (candidateWire L i) *ᵥ ψ) x else 0) +
    (if !(seenBefore (readAccepted L x) r) then star (ψ x) * (embedOp M (outputWire L) *ᵥ ψ) x else 0) =
    star (runLayered (circuit L) ψ (selectBasis L x)) *
      (embedOp M (outputWire L) *ᵥ runLayered (circuit L) ψ) (selectBasis L x)
  rw [circuit_apply]
  by_cases hψ : ψ x = 0
  · simp [hψ]
  obtain ⟨hs, ht⟩ := hClean x hψ
  by_cases hSeen : seenBefore (readAccepted L x) r
  · obtain ⟨i, hi, hFirst⟩ := (firstAt_exists_lt (readAccepted L x) r).mpr hSeen
    let j : Fin r := ⟨i, hi⟩
    have hj : firstAt (readAccepted L x) j.val = true := hFirst
    rw [localOperator_action_first L ψ x hs ht j hj M]
    simp only [hSeen, Bool.not_true, Bool.false_eq_true, if_false, add_zero]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro a _ ha
      have hFalse : firstAt (readAccepted L x) a.val = false := Bool.eq_false_iff.mpr
        (fun h => ha (Fin.ext (firstAt_unique _ h hj)))
      simp [hFalse]
    · simp
  · have hFalse := Bool.eq_false_iff.mpr hSeen
    have hNone := (seenLast_false L x).mp hFalse
    rw [localOperator_action_fallback L ψ x hs ht hNone M]
    have hFirstFalse (i : Fin r) : firstAt (readAccepted L x) i.val = false := by
      apply Bool.eq_false_iff.mpr
      intro hi
      exact hSeen ((firstAt_exists_lt (readAccepted L x) r).mp ⟨i.val, i.isLt, hi⟩)
    simp [hFalse, hFirstFalse]

end QSampVerif.NativeFirstSuccess
