import Theorems.Lem_QSampVerif_TriorthogonalPauliExpansion
import Theorems.Lem_QSampVerif_TriorthogonalSyndromeReports
import Theorems.Lem_QSampVerif_TrapCodeReportAggregation

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode GardenHose
open scoped Matrix Classical

/-- Physical column of the inner trap-code isometry with the specified logical bit. -/
noncomputable def innerColumn (v : ℕ) (b : Bool) (y : Report v) : ℂ :=
  encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0) y ()

/-- Uniform logical overlap against a single physical Pauli, before the outer syndrome checks. -/
noncomputable def innerPauliOverlap (v : ℕ) (x z : Report v) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ b : Bool, ∑ y : Report v,
    (sign (z ⬝ᵥ (y + x)) * innerColumn v b (y + x)) * star (innerColumn v b y)

private theorem column_support (v : ℕ) (b : Bool) (y : Report v) :
    innerColumn v b y =
      if (zeroPart y = 0 ∧ dataPart y ∈ binDual (Steane.checks v)) ∧
        CSS.logicalParity (dataPart y) = b then plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v else 0 := by
  unfold innerColumn encodeWithTraps
  rw [zeroTraps_iff]
  by_cases ht : zeroPart y = 0 <;> by_cases hc : dataPart y ∈ binDual (Steane.checks v)
  · by_cases hp : CSS.logicalParity (dataPart y) = b
    · simp [ht, hc, hp, CSS.logicalState_amplitude, mul_ite]
    · simp [ht, hc, hp, CSS.logicalState_amplitude, mul_ite]
  · simp [ht, hc, CSS.logicalState_amplitude]
  · simp [ht]
  · simp [ht]

private theorem parity_add {n : ℕ} (a b : Fin n → ZMod 2) :
    CSS.logicalParity (a + b) = xor (CSS.logicalParity a) (CSS.logicalParity b) := by
  have h (a b : ZMod 2) : decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide +revert
  change decide ((∑ i, (a + b) i) = 1) = xor (decide ((∑ i, a i) = 1)) (decide ((∑ i, b i) = 1))
  rw [show (∑ i, (a + b) i) = (∑ i, a i) + ∑ i, b i by
    simp [Pi.add_apply, Finset.sum_add_distrib]]
  exact h _ _

private theorem word_double {ι : Type*} (a : BinaryWord ι) : a + a = 0 := by
  have h (a : ZMod 2) : a + a = 0 := by decide +revert
  exact funext fun i => h (a i)

private theorem parity_zero_iff {n : ℕ} (a : Fin n → ZMod 2) :
    CSS.logicalParity a = false ↔ (∑ i, a i) = 0 := by
  change decide ((∑ i, a i) = 1) = false ↔ _
  have h (a : ZMod 2) : decide (a = 1) = false ↔ a = 0 := by decide +revert
  exact h _

private theorem simultaneous_support_x (v : ℕ) (b : Bool) (y x : Report v)
    (h : innerColumn v b y ≠ 0) (h' : innerColumn v b (y + x) ≠ 0) :
    x ∈ trapXSupport v := by
  have get (a : Report v) (h : innerColumn v b a ≠ 0) :
      (zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v)) ∧ CSS.logicalParity (dataPart a) = b := by
    by_contra hn
    rw [column_support, if_neg hn] at h
    exact h rfl
  have h₀ := get y h
  have h₁ := get (y + x) h'
  have hd : dataPart (y + x) = dataPart y + dataPart x := rfl
  have hz : zeroPart (y + x) = zeroPart y + zeroPart x := rfl
  have hpar : CSS.logicalParity (dataPart x) = false := by
    rw [hd, parity_add, h₀.2] at h₁
    have he (b p : Bool) : xor b p = b → p = false := by decide +revert
    exact he _ _ h₁.2
  refine ⟨(Steane.mem_checks_iff v _).2 ⟨?_, (parity_zero_iff _).1 hpar⟩, ?_⟩
  · have h' := h₁.1.2
    rw [hd] at h'
    have hd' := (binDual (Steane.checks v)).sub_mem h' h₀.1.2
    rwa [add_comm, add_sub_cancel_right] at hd'
  · have h' := h₁.1.1
    rwa [hz, h₀.1.1, zero_add] at h'

private theorem innerColumn_shift (v : ℕ) (b : Bool) (y w : Report v)
    (hw : zeroPart w = 0 ∧ dataPart w ∈ binDual (Steane.checks v)) :
    innerColumn v (xor b (CSS.logicalParity (dataPart w))) (y + w) = innerColumn v b y := by
  rw [column_support, column_support]
  have hd : dataPart (y + w) = dataPart y + dataPart w := rfl
  have hz : zeroPart (y + w) = zeroPart y + zeroPart w := rfl
  simp only [hd, hz, hw.1, add_zero, (binDual (Steane.checks v)).add_mem_iff_left hw.2, parity_add]
  have h (a b c : Bool) : xor a c = xor b c ↔ a = b := by decide +revert
  simp only [h]

private theorem trapParts_dot (v : ℕ) (a b : Report v) :
    a ⬝ᵥ b = (dataPart a ⬝ᵥ dataPart b) + (zeroPart a ⬝ᵥ zeroPart b) +
      plusPart a ⬝ᵥ plusPart b := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, dataPart, zeroPart, plusPart]

/-- A phase word outside the Z stabilizer support has an odd overlap with an actually
supported computational translation, including the appropriate unrestricted traps. -/
private theorem nontrivialPhase_witness (v : ℕ) (z : Report v) (h : z ∉ trapZSupport v) :
    ∃ w : Report v, (zeroPart w = 0 ∧ dataPart w ∈ binDual (Steane.checks v)) ∧ z ⬝ᵥ w = 1 := by
  let e := splitBlock (Fin (7 ^ v))
  by_cases hz : plusPart z = 0
  · have hNot : dataPart z ∉ Steane.checks v := fun hd => h ⟨hd, hz⟩
    have hx : ∃ a ∈ binDual (Steane.checks v), dataPart z ⬝ᵥ a = 1 := by
      by_cases hDual : dataPart z ∈ binDual (Steane.checks v)
      · refine ⟨fun _ => 1, (Steane.allOnes_is_logical v).1, ?_⟩
        have hS : (∑ i, dataPart z i) ≠ 0 := fun hs =>
          hNot ((Steane.mem_checks_iff v _).2 ⟨hDual, hs⟩)
        have hb (b : ZMod 2) : b ≠ 0 → b = 1 := by decide +revert
        have hdot : (dataPart z ⬝ᵥ fun _ => 1) = ∑ i, dataPart z i := by simp [dotProduct]
        rw [hdot]
        exact hb _ hS
      · change ¬∀ a ∈ Steane.checks v, a ⬝ᵥ dataPart z = 0 at hDual
        push Not at hDual
        obtain ⟨a, ha, hn⟩ := hDual
        refine ⟨a, Steane.checks_le_binDual v ha, ?_⟩
        rw [dotProduct_comm]
        have hb (b : ZMod 2) : b ≠ 0 → b = 1 := by decide +revert
        exact hb _ hn
    obtain ⟨a, ha, hza⟩ := hx
    let w := e.symm (a, 0, 0)
    have he := e.apply_symm_apply (a, 0, 0)
    refine ⟨w, ⟨congrArg (fun p => p.2.1) he, ?_⟩, ?_⟩
    · have hd : dataPart w = a := congrArg Prod.fst he
      rw [hd]
      exact ha
    · rw [trapParts_dot, show dataPart w = a from congrArg Prod.fst he,
        show zeroPart w = 0 from congrArg (fun p => p.2.1) he, hz, dotProduct_zero,
        zero_dotProduct, add_zero, add_zero, hza]
  · have hn : ∃ j, plusPart z j ≠ 0 := by
      by_contra! hh
      exact hz (funext hh)
    obtain ⟨j, hj⟩ := hn
    let t : BinaryWord (Fin (7 ^ v)) := Pi.single j 1
    let w := e.symm (0, 0, t)
    have he := e.apply_symm_apply (0, 0, t)
    refine ⟨w, ⟨congrArg (fun p => p.2.1) he, ?_⟩, ?_⟩
    · have hd : dataPart w = 0 := congrArg Prod.fst he
      rw [hd]
      exact (binDual (Steane.checks v)).zero_mem
    · rw [trapParts_dot, show dataPart w = 0 from congrArg Prod.fst he,
        show zeroPart w = 0 from congrArg (fun p => p.2.1) he,
        show plusPart w = t from congrArg (fun p => p.2.2) he, dotProduct_zero,
        dotProduct_zero, zero_add, zero_add]
      have hv : plusPart z j = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hj
      simpa [t, dotProduct_single] using hv

private theorem column_weight (v : ℕ) (b : Bool) :
    (∑ y, innerColumn v b y * star (innerColumn v b y)) = 1 := by
  have hn : (∑ y, ‖innerColumn v b y‖ ^ 2) = 1 := by
    unfold innerColumn
    rw [encodeWithTraps_preserves_weight]
    cases b <;> simp
  have h (y : Report v) : innerColumn v b y * star (innerColumn v b y) = (↑(‖innerColumn v b y‖ ^ 2) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  simp only [h, ← Complex.ofReal_sum, hn, Complex.ofReal_one]

/-- The normalized trace of a physical Pauli restricted to the trapped logical space
detects exactly the universal inner-code and trap stabilizer coset. -/
theorem innerPauliOverlap_eq (v : ℕ) (x z : Report v) :
    innerPauliOverlap v x z = if x ∈ trapXSupport v ∧ z ∈ trapZSupport v then 1 else 0 := by
  by_cases hx : x ∈ trapXSupport v
  · by_cases hz : z ∈ trapZSupport v
    · have hTerm (b : Bool) (y : Report v) :
          sign (z ⬝ᵥ (y + x)) * innerColumn v b (y + x) = innerColumn v b y :=
        congrFun (congrFun (trapSupports_stabilize v x z hx hz (fun a (_ : Unit) => if a = b then 1 else 0)) y) ()
      simp only [innerPauliOverlap, hTerm, column_weight, hx, hz, true_and, if_true, Fintype.sum_bool]
      norm_num
    · obtain ⟨w, hw, hzw⟩ := nontrivialPhase_witness v z hz
      have hTerm (b : Bool) (y : Report v) : innerColumn v b (y + x) = innerColumn v b y := by
        have he := trapSupports_stabilize v x 0 hx (trapZSupport v).zero_mem
          (fun a (_ : Unit) => if a = b then 1 else 0)
        simpa [frame, innerColumn] using congrFun (congrFun he y) ()
      let c := CSS.logicalParity (dataPart w)
      let e := (show Function.Involutive (fun b : Bool => xor b c) from by
        intro b; cases b <;> cases c <;> rfl).toPerm
      let F (x' : Bool × Report v) :=
        (sign (z ⬝ᵥ (x'.2 + x)) * innerColumn v x'.1 x'.2) * star (innerColumn v x'.1 x'.2)
      have hF (a : Bool × Report v) : F ((Equiv.prodCongr e (Equiv.addRight w)) a) = -F a := by
        change sign (z ⬝ᵥ (a.2 + w + x)) *
            innerColumn v (xor a.1 c) (a.2 + w) * star (innerColumn v (xor a.1 c) (a.2 + w)) =
          -(sign (z ⬝ᵥ (a.2 + x)) * innerColumn v a.1 a.2 * star (innerColumn v a.1 a.2))
        rw [innerColumn_shift v _ _ _ hw,
          add_right_comm a.2 w x, dotProduct_add, hzw, sign_add, PauliBinary.sign_one]
        ring
      have hs : (∑ a, F a) = -(∑ a, F a) := by
        rw [← Finset.sum_neg_distrib]
        calc
          _ = ∑ a, F ((Equiv.prodCongr e (Equiv.addRight w)) a) :=
            (Equiv.sum_comp (Equiv.prodCongr e (Equiv.addRight w)) F).symm
          _ = _ := Finset.sum_congr rfl (fun a _ => hF a)
      have hzero : ∑ a, F a = 0 := by linear_combination hs / 2
      simp only [innerPauliOverlap, hTerm, hx, hz, true_and, if_false]
      rw [← (Fintype.sum_prod_type F), hzero, mul_zero]
  · simp only [innerPauliOverlap, hx, false_and, if_false]
    have hz (b : Bool) (y : Report v) :
        sign (z ⬝ᵥ (y + x)) * innerColumn v b (y + x) * star (innerColumn v b y) = 0 := by
      by_cases h : innerColumn v b y = 0
      · simp [h]
      · by_cases h' : innerColumn v b (y + x) = 0
        · simp [h']
        · exact (hx (simultaneous_support_x v b y x h h')).elim
    simp only [hz, Finset.sum_const_zero, mul_zero]

/-- Pauli-label differences in the universal inner and trap stabilizers. -/
def sameStabilizerCoset {v : ℕ} (P R : CoordinateFrame v) : Prop :=
  ∀ r, P.1 r + R.1 r ∈ trapXSupport v ∧ P.2 r + R.2 r ∈ trapZSupport v

private theorem sameCoset_report_support {ι : Type*} (S : AddSubgroup (BinaryWord ι))
    (H : ZMod 2) (a b q : BinaryWord ι) (h : a + b ∈ S) :
    ((fun j => H * a j) + q) ∈ S ↔ ((fun j => H * b j) + q) ∈ S := by
  have h01 : H = 0 ∨ H = 1 := by decide +revert
  rcases h01 with rfl | rfl
  · simp
  · simp only [one_mul]
    have hd : (a + q) + (a + b) = b + q := by
      calc
        _ = (a + a) + (b + q) := by abel
        _ = _ := by rw [word_double, zero_add]
    rw [← hd]
    exact (S.add_mem_cancel_right h).symm

/-- The output of each syndrome test depends only on the universal stabilizer coset. -/
theorem compatibleSyndromes_sameCoset {v : ℕ} (i : Fin 14) (P R : CoordinateFrame v)
    (Q : SyndromeFlips v) (h : sameStabilizerCoset P R) :
    compatibleSyndromes i P Q ↔ compatibleSyndromes i R Q := by
  unfold compatibleSyndromes
  apply and_congr
  · apply forall_congr'
    intro r
    apply forall_congr'
    intro c
    simp only [zCheckFlip, gatherMasks_single]
    exact sameCoset_report_support (trapXSupport v) _ _ _ _ (h r).1
  · apply forall_congr'
    intro r
    apply forall_congr'
    intro c
    simp only [xCheckFlip, gatherMasks_single]
    exact sameCoset_report_support (trapZSupport v) _ _ _ _ (h r).2

/-- The accepted Pauli components are exactly the reconstructed stabilizer coset, if
that coset is consistent with the non-selected checks. Otherwise none survive. -/
theorem compatibleSyndromes_iff_reconstructed {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (Q : SyndromeFlips v) :
    compatibleSyndromes i P Q ↔
      compatibleSyndromes i (reconstructedTriple i Q) Q ∧ sameStabilizerCoset P (reconstructedTriple i Q) := by
  constructor
  · intro hp
    have h : sameStabilizerCoset P (reconstructedTriple i Q) :=
      threeCoordinate_accepted_masks (trapXSupport v) (trapZSupport v) i P.1 P.2 Q.1 Q.2 hp.1 hp.2
    exact ⟨(compatibleSyndromes_sameCoset i P _ Q h).mp hp, h⟩
  · rintro ⟨hr, h⟩
    exact (compatibleSyndromes_sameCoset i P _ Q h).mpr hr

private theorem star_binaryPhase (z : ZMod 2) : star (sign z) = sign z := by
  have h : z = 0 ∨ z = 1 := by decide +revert
  rcases h with rfl | rfl <;> simp

private noncomputable def innerRelativeOverlap (v : ℕ) (px pz rx rz : Report v) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ b : Bool, ∑ y : Report v,
    (sign (pz ⬝ᵥ (y + px)) * innerColumn v b (y + px)) *
      star (sign (rz ⬝ᵥ (y + rx)) * innerColumn v b (y + rx))

private theorem innerRelativeOverlap_eq (v : ℕ) (px pz rx rz : Report v) :
    innerRelativeOverlap v px pz rx rz =
      sign (rz ⬝ᵥ (px + rx)) * innerPauliOverlap v (px + rx) (pz + rz) := by
  let dx := px + rx
  let e := Equiv.addRight rx
  let F (b : Bool) (y : Report v) :=
    (sign (pz ⬝ᵥ (y + px)) * innerColumn v b (y + px)) *
      star (sign (rz ⬝ᵥ (y + rx)) * innerColumn v b (y + rx))
  have hsum (b : Bool) : (∑ y : Report v, F b y) =
      ∑ y : Report v, (F b (e y)) := (Equiv.sum_comp e (F b)).symm
  unfold innerRelativeOverlap
  change (2 : ℂ)⁻¹ * (∑ b, ∑ y, F b y) = _
  simp only [hsum, innerPauliOverlap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  have hShift : y + rx + px = y + dx := by dsimp only [dx]; abel
  have hNoShift : y + rx + rx = y := by rw [add_assoc, word_double, add_zero]
  have hPhase : (pz ⬝ᵥ (y + dx)) + (rz ⬝ᵥ y) =
      (rz ⬝ᵥ dx) + (pz + rz) ⬝ᵥ (y + dx) := by
    rw [add_dotProduct, dotProduct_add rz y dx]
    symm
    calc
      _ = ((rz ⬝ᵥ dx) + (rz ⬝ᵥ dx)) + ((pz ⬝ᵥ (y + dx)) + (rz ⬝ᵥ y)) := by abel
      _ = _ := by
        have h (a : ZMod 2) : a + a = 0 := by decide +revert
        rw [h, zero_add]
  change (2 : ℂ)⁻¹ * ((sign (pz ⬝ᵥ (y + rx + px)) * innerColumn v b (y + rx + px)) *
      star (sign (rz ⬝ᵥ (y + rx + rx)) * innerColumn v b (y + rx + rx))) = _
  rw [hShift, hNoShift, star_mul, star_binaryPhase]
  calc
    _ = (2 : ℂ)⁻¹ * (sign ((pz ⬝ᵥ (y + dx)) + (rz ⬝ᵥ y)) *
        (innerColumn v b (y + dx) * star (innerColumn v b y))) := by rw [sign_add]; ring
    _ = _ := by rw [hPhase, sign_add]; ring

/-- The column of the tensor-product physical encoder for a logical coordinate triple. -/
noncomputable def coordinateCodeColumn (v : ℕ) (b : Fin 3 → Bool) (y : CoordinateTriple v) : ℂ :=
  ∏ j, innerColumn v (b j) (y j)

private noncomputable def coordinateRelativeOverlap (v : ℕ) (P R : CoordinateFrame v) : ℂ :=
  (8 : ℂ)⁻¹ * ∑ b : Fin 3 → Bool, ∑ y : CoordinateTriple v,
    coordinatePauli P (fun a (_ : Unit) => coordinateCodeColumn v b a) y () *
      star (coordinatePauli R (fun a (_ : Unit) => coordinateCodeColumn v b a) y ())

private theorem coordinateRelativeOverlap_factor (v : ℕ) (P R : CoordinateFrame v) :
    coordinateRelativeOverlap v P R =
      ∏ j, innerRelativeOverlap v (P.1 j) (P.2 j) (R.1 j) (R.2 j) := by
  let F (j : Fin 3) (b : Bool) (y : Report v) :=
    (sign (P.2 j ⬝ᵥ (y + P.1 j)) * innerColumn v b (y + P.1 j)) *
      star (sign (R.2 j ⬝ᵥ (y + R.1 j)) * innerColumn v b (y + R.1 j))
  have hEntry (b : Fin 3 → Bool) (y : CoordinateTriple v) :
      coordinatePauli P (fun a (_ : Unit) => coordinateCodeColumn v b a) y () *
        star (coordinatePauli R (fun a (_ : Unit) => coordinateCodeColumn v b a) y ()) =
        ∏ j, F j (b j) (y j) := by
    simp only [coordinatePauli, coordinateCodeColumn, Pi.add_apply, star_mul, star_prod,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [F, star_mul]
  unfold coordinateRelativeOverlap innerRelativeOverlap
  simp only [hEntry]
  have hInner (b : Fin 3 → Bool) : (∑ y : CoordinateTriple v, ∏ j, F j (b j) (y j)) =
      ∏ j, ∑ a : Report v, F j (b j) a :=
    (Fintype.prod_sum (fun j a => F j (b j) a)).symm
  rw [Finset.sum_congr rfl (fun b _ => hInner b),
    ← Fintype.prod_sum (fun (j : Fin 3) (b : Bool) => ∑ a : Report v, F j b a)]
  change (8 : ℂ)⁻¹ * (∏ j : Fin 3, ∑ b : Bool, ∑ a : Report v, F j b a) =
    ∏ j : Fin 3, ((2 : ℂ)⁻¹ * ∑ b : Bool, ∑ a : Report v, F j b a)
  rw [Finset.prod_mul_distrib]
  norm_num

/-- Normalized trace inner product against the reconstructed Pauli is either its
commutation phase or zero, depending only on its stabilizer coset. -/
theorem coordinateRelativeOverlap_eq (v : ℕ) (P R : CoordinateFrame v) :
    coordinateRelativeOverlap v P R =
      if sameStabilizerCoset P R then reconstructionPhase P R else 0 := by
  rw [coordinateRelativeOverlap_factor]
  simp only [innerRelativeOverlap_eq, innerPauliOverlap_eq]
  by_cases h : sameStabilizerCoset P R
  · simp only [if_pos h, if_pos (h _), mul_one, reconstructionPhase]
  · rw [if_neg h]
    have hn : ∃ j, ¬(P.1 j + R.1 j ∈ trapXSupport v ∧ P.2 j + R.2 j ∈ trapZSupport v) := by
      simpa only [sameStabilizerCoset, not_forall] using h
    obtain ⟨j, hj⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj, mul_zero])

/-- The three independently trapped logical wires embedded in the accused coordinate. -/
noncomputable def coordinateEncoder (v : ℕ) : Matrix (CoordinateTriple v) (Fin 3 → Bool) ℂ :=
  Matrix.of fun y b => coordinateCodeColumn v b y

/-- Matrix of the physical Pauli on the three accused coordinate registers. -/
noncomputable def coordinatePauliMatrix (v : ℕ) (P : CoordinateFrame v) :
    Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ :=
  Matrix.of fun y a => if a = y + P.1 then ∏ j, sign (P.2 j ⬝ᵥ (y j + P.1 j)) else 0

private theorem coordinatePauliMatrix_encoder (v : ℕ) (P : CoordinateFrame v)
    (b : Fin 3 → Bool) (y : CoordinateTriple v) :
    (coordinatePauliMatrix v P * coordinateEncoder v) y b =
      coordinatePauli P (fun a (_ : Unit) => coordinateCodeColumn v b a) y () := by
  simp only [Matrix.mul_apply, coordinatePauliMatrix, coordinateEncoder, Matrix.of_apply,
    coordinatePauli, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem innerColumn_orthonormal (v : ℕ) (a b : Bool) :
    (∑ y, star (innerColumn v a y) * innerColumn v b y) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simpa only [if_true, mul_comm (star _) _] using column_weight v a
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    rw [column_support, column_support]
    by_cases ha : CSS.logicalParity (dataPart y) = a
    · have hb : CSS.logicalParity (dataPart y) ≠ b := fun hb => h (ha.symm.trans hb)
      simp only [hb, and_false, if_false, mul_zero]
    · simp only [ha, and_false, if_false, star_zero, zero_mul]

/-- The native tensor encoder is an isometry, including all inner checks and traps. -/
theorem coordinateEncoder_isometry (v : ℕ) : (coordinateEncoder v)ᴴ * coordinateEncoder v = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateEncoder, Matrix.of_apply,
    coordinateCodeColumn, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Report v) =>
    star (innerColumn v (a j) w) * innerColumn v (b j) w)]
  simp only [innerColumn_orthonormal, Matrix.one_apply]
  by_cases he : a = b
  · simp [he]
  · rw [if_neg he]
    have hn : ∃ j, a j ≠ b j := by
      by_contra! h
      exact he (funext h)
    obtain ⟨j, hj⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

private theorem normalizedTrace_expansion (v : ℕ)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (R : CoordinateFrame v) :
    (8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
      (K * coordinateEncoder v)) =
    ∑ q : FlatCoordinateFrame v, localPauliCoefficient v K q *
      coordinateRelativeOverlap v (localPauliLabel v q) R := by
  have hK (y : CoordinateTriple v) (b : Fin 3 → Bool) :
      (K * coordinateEncoder v) y b =
      ∑ q : FlatCoordinateFrame v, localPauliCoefficient v K q *
        coordinatePauli (localPauliLabel v q) (fun a (_ : Unit) => coordinateCodeColumn v b a) y () :=
    localPauliExpansion v K (fun a (_ : Unit) => coordinateCodeColumn v b a) y ()
  let F (b : Fin 3 → Bool) (y : CoordinateTriple v) (q : FlatCoordinateFrame v) :=
    let θ := fun a (_ : Unit) => coordinateCodeColumn v b a
    localPauliCoefficient v K q * coordinatePauli (localPauliLabel v q) θ y () *
      star (coordinatePauli R θ y ())
  calc
    _ = (8 : ℂ)⁻¹ * ∑ b : Fin 3 → Bool, ∑ y : CoordinateTriple v, ∑ q, F b y q := by
      unfold Matrix.trace
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.conjTranspose_apply, hK, coordinatePauliMatrix_encoder, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      exact mul_comm _ _
    _ = (8 : ℂ)⁻¹ * ∑ q : FlatCoordinateFrame v, ∑ b : Fin 3 → Bool, ∑ y : CoordinateTriple v, F b y q := by
      congr 1
      have hSwap (b : Fin 3 → Bool) : (∑ y : CoordinateTriple v, ∑ q, F b y q) =
          ∑ q : FlatCoordinateFrame v, ∑ y : CoordinateTriple v, F b y q := Finset.sum_comm
      simp_rw [hSwap]
      exact Finset.sum_comm
    _ = _ := by
      simp only [coordinateRelativeOverlap, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      unfold F
      ring

/-- The one-bad coefficient is exactly the paper's normalized compressed trace when
the reconstructed coset passes the remaining checks. -/
theorem survivingCoefficient_eq_normalizedTrace (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v)
    (h : compatibleSyndromes i (reconstructedTriple i Q) Q) :
    let R := reconstructedTriple i Q
    (∑ q : FlatCoordinateFrame v, if compatibleSyndromes i (localPauliLabel v q) Q then
      localPauliCoefficient v K q * reconstructionPhase (localPauliLabel v q) R else 0) =
      (8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
        (K * coordinateEncoder v)) := by
  dsimp only
  rw [normalizedTrace_expansion]
  apply Finset.sum_congr rfl
  intro q _
  rw [coordinateRelativeOverlap_eq]
  have he := compatibleSyndromes_iff_reconstructed i (localPauliLabel v q) Q
  simp only [h, true_and] at he
  by_cases hq : compatibleSyndromes i (localPauliLabel v q) Q
  · simp [hq, he.mp hq]
  · simp [hq, he.not.mp hq]

/-- The reconstructed coordinate in physical ciphertext order depends on the selected
syndrome-register Paulis, irrespective of the common permutation. -/
theorem reconstructedPhysicalKeys {v : ℕ} (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) (r : Fin 3) :
    (reconstructedTriple i (unpermuteSyndromeFlips π q)).1 r ∘ π.symm =
      (q.1 r (selectedZ i)).x ∧
    (reconstructedTriple i (unpermuteSyndromeFlips π q)).2 r ∘ π.symm =
      (q.2 r (selectedX i)).z := by
  constructor <;> funext j <;> simp [reconstructedTriple, reconstructedMask, unpermuteSyndromeFlips]

/-- Complete native one-bad syndrome branch for an arbitrary local operator. When the
reconstructed coset passes, the raw report amplitude is the phased honest branch
multiplied by the normalized compressed trace. An inconsistent coset gives zero. -/
theorem acceptedSyndromeOperator {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    (∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
      extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
      coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) out r) =
      if compatibleSyndromes i R Q then
        ((8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
          (K * coordinateEncoder v))) *
        (referenceSyndromeAmplitude v π k q raw * coordinatePauli R (encodeTrapCoordinate v ψ) out r)
      else 0 := by
  dsimp only
  rw [acceptedSyndromeReports_coherent v π i k q raw h (localPauliLabel v)
    (localPauliCoefficient v K) ψ out r]
  by_cases hc : compatibleSyndromes i (reconstructedTriple i (unpermuteSyndromeFlips π q))
      (unpermuteSyndromeFlips π q)
  · rw [if_pos hc, survivingCoefficient_eq_normalizedTrace v i K _ hc]
  · rw [if_neg hc]
    have hn (j : FlatCoordinateFrame v) :
        ¬compatibleSyndromes i (localPauliLabel v j) (unpermuteSyndromeFlips π q) :=
      fun h => hc ((compatibleSyndromes_iff_reconstructed _ _ _).mp h).1
    simp only [hn, if_false, Finset.sum_const_zero, zero_mul]

private theorem coordinatePauliEncoder_weight (v : ℕ) (R : CoordinateFrame v) (b : Fin 3 → Bool) :
    (∑ y, ‖(coordinatePauliMatrix v R * coordinateEncoder v) y b‖ ^ 2) = 1 := by
  have hsign (z : ZMod 2) : ‖sign z‖ = 1 := by
    have h : z = 0 ∨ z = 1 := by decide +revert
    rcases h with rfl | rfl <;> simp
  simp only [coordinatePauliMatrix_encoder, coordinatePauli, coordinateCodeColumn, norm_mul,
    norm_prod, hsign, Finset.prod_const_one, one_mul, ← Finset.prod_pow]
  change (∑ y : CoordinateTriple v, ∏ j, ‖innerColumn v (b j) ((Equiv.addRight R.1) y j)‖ ^ 2) = _
  rw [Equiv.sum_comp (Equiv.addRight R.1) (fun y : CoordinateTriple v =>
    ∏ j, ‖innerColumn v (b j) (y j)‖ ^ 2)]
  rw [← Fintype.prod_sum (fun (j : Fin 3) (y : Report v) => ‖innerColumn v (b j) y‖ ^ 2)]
  have hWeight (j : Fin 3) : (∑ y, ‖innerColumn v (b j) y‖ ^ 2) = 1 := by
    unfold innerColumn
    rw [encodeWithTraps_preserves_weight]
    cases b j <;> simp
  simp only [hWeight, Finset.prod_const_one]

theorem coordinateEncoder_column_weight (v : ℕ) (b : Fin 3 → Bool) :
    (∑ y, ‖coordinateEncoder v y b‖ ^ 2) = 1 := by
  have hI : coordinatePauliMatrix v (0, 0) = 1 := by
    ext y a
    simp [coordinatePauliMatrix, Matrix.one_apply, eq_comm]
  simpa only [hI, Matrix.one_mul] using coordinatePauliEncoder_weight v (0, 0) b

/-- Hilbert–Schmidt Cauchy–Schwarz gives the precise coefficient bound for the actual
physical coordinate encoder and reconstructed Pauli. -/
theorem normalizedSyndromeTrace_sq_le (v : ℕ) (R : CoordinateFrame v)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) :
    ‖(8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
      (K * coordinateEncoder v))‖ ^ 2 ≤
      (∑ b : Fin 3 → Bool, ∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2) / 8 := by
  let U := coordinatePauliMatrix v R * coordinateEncoder v
  let Y := K * coordinateEncoder v
  let A : Type := (Fin 3 → Bool) × CoordinateTriple v
  let f (a : A) := U a.2 a.1
  let g (a : A) := Y a.2 a.1
  have hTrace : Matrix.trace (Uᴴ * Y) = ∑ a : A, star (f a) * g a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, f, g, A]
  have hSq : ‖∑ a : A, star (f a) * g a‖ ^ 2 ≤
      (∑ a : A, ‖f a‖ ^ 2) * (∑ a : A, ‖g a‖ ^ 2) := by
    have hn : ‖∑ a : A, star (f a) * g a‖ ≤ ∑ a : A, ‖f a‖ * ‖g a‖ := by
      simpa only [norm_mul, norm_star] using
        (norm_sum_le (Finset.univ : Finset A) (fun a => star (f a) * g a))
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : A => ‖f a‖) (fun a : A => ‖g a‖))
  have hWeight : (∑ a : A, ‖f a‖ ^ 2) = 8 := by
    simp [A, f, U, Fintype.sum_prod_type, coordinatePauliEncoder_weight]
  rw [hWeight] at hSq
  change ‖(8 : ℂ)⁻¹ * Matrix.trace (Uᴴ * Y)‖ ^ 2 ≤ _
  rw [hTrace, norm_mul, mul_pow]
  have hinv : ‖(8 : ℂ)⁻¹‖ ^ 2 = (1 : ℝ) / 64 := by norm_num
  rw [hinv]
  have hg : (∑ a : A, ‖g a‖ ^ 2) =
      ∑ b : Fin 3 → Bool, ∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2 := by
    simp only [A, g, Y, Fintype.sum_prod_type]
  rw [← hg]
  linarith

end QSampVerif.TriorthogonalCCZ
