import Theorems.Lem_QSampVerif_DistillationTrapZero

set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private def parityValue {n : ℕ} (x : Word n) : ZMod 2 := ∑ j, x j

@[simp] private theorem parityValue_add {n : ℕ} (x y : Word n) :
    parityValue (x + y) = parityValue x + parityValue y := by
  simp [parityValue, Finset.sum_add_distrib]

@[simp] private theorem parityValue_neg {n : ℕ} (x : Word n) : parityValue (-x) = -parityValue x := by
  simp [parityValue]

private theorem add_self_bit (b : ZMod 2) : b + b = 0 := (by decide : ∀ c : ZMod 2, c + c = 0) b

/-- Two Steane data blocks have a common decoded Bell label. -/
def eprDataSpace (v : ℕ) : AddSubgroup (Word (7 ^ v) × Word (7 ^ v)) where
  carrier := {x | x.1 ∈ binDual (checks v) ∧ x.2 ∈ binDual (checks v) ∧ parityValue x.1 = parityValue x.2}
  zero_mem' := ⟨(binDual (checks v)).zero_mem, (binDual (checks v)).zero_mem, rfl⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨hx₁, hx₂, hxP⟩ := hx
    obtain ⟨hy₁, hy₂, hyP⟩ := hy
    exact ⟨(binDual (checks v)).add_mem hx₁ hy₁, (binDual (checks v)).add_mem hx₂ hy₂, by
      change parityValue (x.1 + y.1) = parityValue (x.2 + y.2)
      simp [hxP, hyP]⟩
  neg_mem' := by
    intro x hx
    obtain ⟨hx₁, hx₂, hxP⟩ := hx
    exact ⟨(binDual (checks v)).neg_mem hx₁, (binDual (checks v)).neg_mem hx₂, by
      change parityValue (-x.1) = parityValue (-x.2)
      simp [hxP]⟩

@[simp] private theorem zero_pair_mem_eprDataSpace (v : ℕ) :
    ((0, 0) : Word (7 ^ v) × Word (7 ^ v)) ∈ eprDataSpace v :=
  (eprDataSpace v).zero_mem

private theorem eprDataSpace_add_mem_checks (v : ℕ) (x : Word (7 ^ v) × Word (7 ^ v))
    (hx : x ∈ eprDataSpace v) : x.1 + x.2 ∈ checks v := by
  obtain ⟨hx₁, hx₂, hxP⟩ := hx
  apply (mem_checks_iff v _).mpr
  refine ⟨(binDual (checks v)).add_mem hx₁ hx₂, ?_⟩
  change parityValue (x.1 + x.2) = 0
  rw [parityValue_add, hxP, add_self_bit]

/-- The Steane data support of a logical EPR pair is its own binary orthogonal space.
This gives the same decoded parity check in the Z and X bases. -/
theorem eprDataSpace_dual_iff (v : ℕ) (x : Word (7 ^ v) × Word (7 ^ v)) :
    (∀ y ∈ eprDataSpace v, x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2 = 0) ↔ x ∈ eprDataSpace v := by
  constructor
  · intro h
    have h₁ : x.1 ∈ binDual (checks v) := by
      intro u hu
      have hU : (u, 0) ∈ eprDataSpace v := by
        refine ⟨checks_le_binDual v hu, (binDual (checks v)).zero_mem, ?_⟩
        have hParity := ((mem_checks_iff v u).mp hu).2
        simp [parityValue, hParity]
      simpa [dotProduct_comm] using h (u, 0) hU
    have h₂ : x.2 ∈ binDual (checks v) := by
      intro u hu
      have hU : (0, u) ∈ eprDataSpace v := by
        refine ⟨(binDual (checks v)).zero_mem, checks_le_binDual v hu, ?_⟩
        have hParity := ((mem_checks_iff v u).mp hu).2
        simp [parityValue, hParity]
      simpa [dotProduct_comm] using h (0, u) hU
    let oneWord : Word (7 ^ v) := fun _ => 1
    have hOnes : oneWord ∈ binDual (checks v) := (allOnes_is_logical v).1
    have he := h (oneWord, oneWord) ⟨hOnes, hOnes, rfl⟩
    have he' : parityValue x.1 + parityValue x.2 = 0 := by simpa [dotProduct, oneWord, parityValue] using he
    exact ⟨h₁, h₂, (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ he'⟩
  · intro hx y hy
    have hX := eprDataSpace_add_mem_checks v x hx
    have hY := eprDataSpace_add_mem_checks v y hy
    obtain ⟨hx₁, _, _⟩ := hx
    obtain ⟨_, hy₂, _⟩ := hy
    have hFirst : x.1 ⬝ᵥ (y.1 + y.2) = 0 := by rw [dotProduct_comm]; exact hx₁ _ hY
    have hSecond : (x.1 + x.2) ⬝ᵥ y.2 = 0 := hy₂ _ hX
    rw [dotProduct_add] at hFirst
    rw [add_dotProduct] at hSecond
    linear_combination (norm := ring_nf) hFirst + hSecond
    simp [show (2 : ZMod 2) = 0 by decide]

/-- The two logical halves of a magic-state pair. -/
def pairBlock {n : ℕ} (x : Word (2 * n)) (part : Fin 2) : Word n :=
  fun j => x (finProdFinEquiv (part, j))

def pairJoin {n : ℕ} (x : Fin 2 → Word n) : Word (2 * n) :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem pairBlock_pairJoin {n : ℕ} (x : Fin 2 → Word n) (part : Fin 2) :
    pairBlock (pairJoin x) part = x part := by
  funext j
  simp [pairBlock, pairJoin]

theorem pair_dotProduct {n : ℕ} (x y : Word (2 * n)) :
    x ⬝ᵥ y = pairBlock x 0 ⬝ᵥ pairBlock y 0 + pairBlock x 1 ⬝ᵥ pairBlock y 1 := by
  unfold dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 2 × Fin n ≃ _) (fun j => x j * y j),
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private def pairData {n : ℕ} : Word (2 * (3 * n)) →+ Word n × Word n where
  toFun x := (trapBlock (pairBlock x 0) 0, trapBlock (pairBlock x 1) 0)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private theorem pairData_apply {n : ℕ} (x : Word (2 * (3 * n))) :
    pairData x = (trapBlock (pairBlock x 0) 0, trapBlock (pairBlock x 1) 0) := rfl

@[simp] private theorem trapBlock_zero {n : ℕ} (j : Fin 3) : trapBlock (0 : Word (3 * n)) j = 0 := rfl

private def pairTraps {n : ℕ} (first second : Fin 3) : Word (2 * (3 * n)) →+ Word n × Word n where
  toFun x := (trapBlock (pairBlock x 0) first, trapBlock (pairBlock x 1) second)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The framed pair uses the EPR data support and its designated computational zero traps.
Rotating all second-half physical qubits exchanges the two second-half trap slots. -/
def trapPairSpace (v : ℕ) (secondRotated : Bool) : AddSubgroup (Word (2 * (3 * 7 ^ v))) :=
  (eprDataSpace v).comap pairData ⊓ (pairTraps 1 (if secondRotated then 2 else 1)).ker

private theorem mem_trapPairSpace (v : ℕ) (secondRotated : Bool) (x : Word (2 * (3 * 7 ^ v))) :
    x ∈ trapPairSpace v secondRotated ↔
      pairData x ∈ eprDataSpace v ∧ trapBlock (pairBlock x 0) 1 = 0 ∧
        trapBlock (pairBlock x 1) (if secondRotated then 2 else 1) = 0 := by
  change (pairData x ∈ eprDataSpace v ∧ (_, _) = (0, 0)) ↔ _
  simp only [Prod.mk.injEq]

/-- In the complementary frame, the paired EPR data condition is retained and the checked
trap slots are exchanged with the unobserved ones. -/
theorem trapPairPhaseStabilizers_iff (v : ℕ) (secondRotated : Bool) (x : Word (2 * (3 * 7 ^ v))) :
    x ∈ cssPhaseStabilizers (trapPairSpace v secondRotated) ↔
      pairData x ∈ eprDataSpace v ∧ trapBlock (pairBlock x 0) 2 = 0 ∧
        trapBlock (pairBlock x 1) (if secondRotated then 1 else 2) = 0 := by
  change (∀ y ∈ trapPairSpace v secondRotated, x ⬝ᵥ y = 0) ↔ _
  constructor
  · intro h
    constructor
    · apply (eprDataSpace_dual_iff v (pairData x)).mp
      intro y hy
      let p := pairJoin (![trapJoin (![y.1, 0, 0] : Fin 3 → Word (7 ^ v)),
        trapJoin (![y.2, 0, 0] : Fin 3 → Word (7 ^ v))] : Fin 2 → Word (3 * 7 ^ v))
      have hMem : p ∈ trapPairSpace v secondRotated := by
        rw [mem_trapPairSpace]
        cases secondRotated <;> simpa [p] using hy
      have he := h p hMem
      rw [pair_dotProduct, trap_dotProduct (pairBlock x 0), trap_dotProduct (pairBlock x 1)] at he
      simpa [p] using he
    · constructor
      · funext j
        let e : Word (7 ^ v) := Pi.single j 1
        let p := pairJoin (![trapJoin (![0, 0, e] : Fin 3 → Word (7 ^ v)), 0] : Fin 2 → Word (3 * 7 ^ v))
        have hMem : p ∈ trapPairSpace v secondRotated := by
          rw [mem_trapPairSpace]
          simp [p]
        have he := h p hMem
        rw [pair_dotProduct, trap_dotProduct (pairBlock x 0)] at he
        simpa [p, e, dotProduct_single] using he
      · funext j
        let e : Word (7 ^ v) := Pi.single j 1
        let p := pairJoin (![0, trapJoin (Function.update (fun _ : Fin 3 => 0)
          (if secondRotated then 1 else 2) e)] : Fin 2 → Word (3 * 7 ^ v))
        have hMem : p ∈ trapPairSpace v secondRotated := by
          rw [mem_trapPairSpace]
          cases secondRotated <;> simp [p, Function.update, Fin.isValue]
        have he := h p hMem
        rw [pair_dotProduct, trap_dotProduct (pairBlock x 1)] at he
        cases secondRotated <;> simpa [p, e, Function.update, Fin.isValue, dotProduct_single] using he
  · rintro ⟨hxD, hxFirst, hxSecond⟩ y hy
    obtain ⟨hyD, hyFirst, hySecond⟩ := (mem_trapPairSpace v secondRotated y).mp hy
    have hData := (eprDataSpace_dual_iff v (pairData x)).mpr hxD (pairData y) hyD
    rw [pair_dotProduct, trap_dotProduct (pairBlock x 0), trap_dotProduct (pairBlock x 1)]
    cases secondRotated <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hxSecond hySecond <;>
      simpa only [hxFirst, hxSecond, hyFirst, hySecond, zero_dotProduct, dotProduct_zero,
        zero_add, add_zero, pairData_apply] using hData

private theorem logicalParity_match {n : ℕ} (x y : Word n) :
    logicalParity x = logicalParity y ↔ parityValue x = parityValue y := by
  change decide (parityValue x = 1) = decide (parityValue y = 1) ↔ _
  have h : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) ↔ a = b := by decide
  exact h _ _

private theorem strictDecPair_iff (v : ℕ) (d : Word (7 ^ v) × Word (7 ^ v)) :
    (∃ b, strictDecZ (checks v) d.1 = some b ∧ strictDecZ (checks v) d.2 = some b) ↔
      d ∈ eprDataSpace v := by
  classical
  simp only [strictDec_steane]
  change _ ↔ d.1 ∈ binDual (checks v) ∧ d.2 ∈ binDual (checks v) ∧ parityValue d.1 = parityValue d.2
  by_cases h₁ : d.1 ∈ binDual (checks v) <;> by_cases h₂ : d.2 ∈ binDual (checks v) <;>
    simp [h₁, h₂, logicalParity_match, eq_comm]

/-- The joint decoder accepts when both logical outcomes are valid and equal, and each
checked trap slot is all-zero. `inX` selects the complementary basis after the frame rotation. -/
def trapPairAccept (v : ℕ) (secondRotated inX : Bool) (x : Word (2 * (3 * 7 ^ v))) : Prop :=
  let p := if inX then (2 : Fin 3) else 1
  let q := if xor secondRotated inX then (2 : Fin 3) else 1
  let decode := if inX then strictDecX (checks v) else strictDecZ (checks v)
  trapBlock (pairBlock x 0) p = 0 ∧ trapBlock (pairBlock x 1) q = 0 ∧
    ∃ b, decode (pairData x).1 = some b ∧ decode (pairData x).2 = some b

theorem trapPairAcceptZ_iff (v : ℕ) (secondRotated : Bool) (x : Word (2 * (3 * 7 ^ v))) :
    trapPairAccept v secondRotated false x ↔ x ∈ trapPairSpace v secondRotated := by
  rw [mem_trapPairSpace, trapPairAccept]
  simp only [Bool.false_eq_true, Bool.xor_false, if_false, strictDecPair_iff]
  tauto

theorem trapPairAcceptX_iff (v : ℕ) (secondRotated : Bool) (x : Word (2 * (3 * 7 ^ v))) :
    trapPairAccept v secondRotated true x ↔ x ∈ cssPhaseStabilizers (trapPairSpace v secondRotated) := by
  rw [trapPairPhaseStabilizers_iff]
  unfold trapPairAccept
  change (trapBlock (pairBlock x 0) 2 = 0 ∧
    trapBlock (pairBlock x 1) (if xor secondRotated true then 2 else 1) = 0 ∧
      (∃ b, strictDecZ (checks v) (pairData x).1 = some b ∧ strictDecZ (checks v) (pairData x).2 = some b)) ↔ _
  rw [strictDecPair_iff]
  cases secondRotated <;> simp <;> tauto

noncomputable def framedTrapLogical (v : ℕ) (zeroSlot : Fin 3) (b : Bool)
    (x : Word (3 * 7 ^ v)) : ℂ :=
  (logicalState v b).ofLp (bitsOfZMod (trapBlock x 0)) *
    (if trapBlock x zeroSlot = 0 then 1 else 0) * plusTrapAmplitude (7 ^ v)

/-- Trap-encoded EPR amplitudes in the common CSS frame. The rotated second block uses
the exchanged trap slots. -/
noncomputable def trapPairAmplitudes (v : ℕ) (secondRotated : Bool) (x : Word (2 * (3 * 7 ^ v))) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    ∑ b : Bool, framedTrapLogical v 1 b (pairBlock x 0) *
      framedTrapLogical v (if secondRotated then 2 else 1) b (pairBlock x 1)

noncomputable def trapPairScale (v : ℕ) : ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2

theorem trapPairAmplitudes_css (v : ℕ) (secondRotated : Bool) :
    trapPairAmplitudes v secondRotated =
      cssAmplitudes (trapPairSpace v secondRotated) (trapPairScale v) := by
  classical
  funext x
  let l := trapBlock (pairBlock x 0) 0
  let r := trapBlock (pairBlock x 1) 0
  let a := trapBlock (pairBlock x 0) 1
  let b := trapBlock (pairBlock x 1) (if secondRotated then 2 else 1)
  have hMem : x ∈ trapPairSpace v secondRotated ↔
      l ∈ binDual (checks v) ∧ r ∈ binDual (checks v) ∧ logicalParity l = logicalParity r ∧ a = 0 ∧ b = 0 := by
    rw [mem_trapPairSpace]
    change ((l ∈ binDual (checks v) ∧ r ∈ binDual (checks v) ∧ parityValue l = parityValue r) ∧
      a = 0 ∧ b = 0) ↔ _
    rw [← logicalParity_match]
    tauto
  unfold cssAmplitudes
  rw [if_congr hMem rfl rfl]
  unfold trapPairAmplitudes framedTrapLogical
  simp only [logicalState_amplitude, Fintype.sum_bool]
  dsimp only [l, r, a, b]
  by_cases hl : l ∈ binDual (checks v) <;> by_cases hr : r ∈ binDual (checks v) <;>
    by_cases ha : a = 0 <;> by_cases hb : b = 0
  all_goals dsimp only [l, r, a, b] at hl hr ha hb
  all_goals simp [hl, hr, ha, hb]
  cases h₁ : logicalParity (trapBlock (pairBlock x 0) 0) <;>
    cases h₂ : logicalParity (trapBlock (pairBlock x 1) 0) <;> simp_all [trapPairScale] <;> ring

/-- The physical CNOTs preserve the framed trap-encoded EPR tensor. -/
theorem trapPair_ideal_transversal (v : ℕ) (secondRotated : Bool) (x : Fin 4 → Word (2 * (3 * 7 ^ v))) :
    (∏ j : Fin 4, trapPairAmplitudes v secondRotated (transversalBackward x j)) =
      ∏ j : Fin 4, trapPairAmplitudes v secondRotated (x j) := by
  simp only [trapPairAmplitudes_css]
  exact fourCSS_ideal_transversalBackward _ _ x

end QSampVerif.Distillation
