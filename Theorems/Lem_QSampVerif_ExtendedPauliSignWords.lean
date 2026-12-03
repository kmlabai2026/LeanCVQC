import Theorems.Lem_QSampVerif_ExtendedPauliCoordinateSigns

set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms
open scoped Matrix

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

private def coordinateProductOn {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M) : M :=
  (l.map f).prod

private theorem coordinateProduct_commutes {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M)
    (m : M) (hm : ∀ i, Commute m (f i)) : Commute m (coordinateProductOn l f) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih => exact (hm i).mul_right ih

private theorem coordinateProduct_mul {ι M : Type*} [Monoid M] (l : List ι) (f g : ι → M)
    (h : ∀ i j, Commute (g i) (f j)) :
    coordinateProductOn l (fun i => f i * g i) = coordinateProductOn l f * coordinateProductOn l g := by
  induction l with
  | nil => simp [coordinateProductOn]
  | cons i l ih =>
    have hi := coordinateProduct_commutes l f (g i) (h i)
    change (f i * g i) * coordinateProductOn l (fun j => f j * g j) =
      (f i * coordinateProductOn l f) * (g i * coordinateProductOn l g)
    rw [ih]
    calc
      _ = f i * ((g i * coordinateProductOn l f) * coordinateProductOn l g) := by simp only [mul_assoc]
      _ = _ := by rw [hi.eq]; simp only [mul_assoc]

private theorem coordinateProduct_adjoint {ι : Type*} (l : List ι) (f : ι → Matrix D D ℂ)
    (hAdj : ∀ i, (f i)ᴴ = f i) (hComm : ∀ i j, Commute (f i) (f j)) :
    (coordinateProductOn l f)ᴴ = coordinateProductOn l f := by
  induction l with
  | nil => simp [coordinateProductOn]
  | cons i l ih =>
    change (f i * coordinateProductOn l f)ᴴ = f i * coordinateProductOn l f
    rw [Matrix.conjTranspose_mul, hAdj, ih]
    exact (coordinateProduct_commutes l f (f i) (hComm i)).symm.eq

private def maskedFactor {ι M : Type*} [One M] (f : ι → M) (a : ι → Bool) (j : ι) : M :=
  if a j then f j else 1

private theorem maskedFactor_commutes {ι M : Type*} [Monoid M] (f g : ι → M) (a b : ι → Bool)
    (h : ∀ i j, Commute (f i) (g j)) (i j : ι) :
    Commute (maskedFactor f a i) (maskedFactor g b j) := by
  cases ha : a i <;> cases hb : b j <;> simp only [maskedFactor, ha, hb, if_true, if_false, Bool.false_eq_true]
  · exact Commute.one_left _
  · exact Commute.one_left _
  · exact Commute.one_right _
  · exact h i j

private theorem maskedProduct_commutes {ι M : Type*} [Monoid M] (l : List ι) (f : ι → M)
    (a : ι → Bool) (m : M) (h : ∀ i, Commute m (f i)) :
    Commute m (coordinateProductOn l (maskedFactor f a)) := by
  apply coordinateProduct_commutes
  intro i
  unfold maskedFactor
  split
  · exact h i
  · exact Commute.one_right _

private theorem groupWord_productOn (w : Qubits n → ExtendedPauli n)
    (hZero : w (fun _ => false) = 1)
    (hMul : ∀ a b, w a * w b = w (fun i => xor (a i) (b i)))
    (l : List (Fin n)) (hNodup : l.Nodup) (a : Qubits n) :
    coordinateProductOn l (maskedFactor (fun j => w (axisMask j)) a) =
      w (fun j => if j ∈ l then a j else false) := by
  induction l with
  | nil => simp [coordinateProductOn, hZero]
  | cons j l ih =>
    obtain ⟨hNot, hTail⟩ := List.nodup_cons.mp hNodup
    change maskedFactor (fun i => w (axisMask i)) a j *
      coordinateProductOn l (maskedFactor (fun i => w (axisMask i)) a) =
        w (fun i => if i ∈ j :: l then a i else false)
    rw [ih hTail]
    cases ha : a j
    · simp only [maskedFactor, ha, Bool.false_eq_true, if_false, one_mul]
      congr 1
      funext i
      by_cases hi : i = j
      · subst i
        simp [hNot, ha]
      · simp [hi]
    · simp only [maskedFactor, ha, if_true, hMul]
      congr 1
      funext i
      by_cases hi : i = j
      · subst i
        simp [hNot, ha, axisMask]
      · simp [hi, axisMask]

private theorem coordinateProduct_map (ρ : ExtendedPauli n →* Matrix D D ℂ) (l : List (Fin n))
    (f : Fin n → ExtendedPauli n) :
    ρ (coordinateProductOn l f) = coordinateProductOn l (fun i => ρ (f i)) := by
  induction l with
  | nil => exact map_one ρ
  | cons i l ih =>
    change ρ (f i * coordinateProductOn l f) = ρ (f i) * coordinateProductOn l (fun i => ρ (f i))
    rw [map_mul, ih]

private def generatorOnMask (p : Fin 3) (a : Qubits n) : ExtendedPauli n := ![xWord a, zWord a, gWord a] p

private theorem generatorOnMask_xor (p : Fin 3) (a b : Qubits n) :
    generatorOnMask p a * generatorOnMask p b = generatorOnMask p (fun i => xor (a i) (b i)) := by
  fin_cases p
  · exact xWord_mul a b
  · exact zWord_mul a b
  · exact gWord_mul a b

private theorem generatorOnMask_zero (p : Fin 3) : generatorOnMask p (fun _ : Fin n => false) = 1 := by
  fin_cases p <;> rfl

private theorem representedGenerator_product (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (p : Fin 3) (a : Qubits n) :
    ρ (generatorOnMask p a) =
      coordinateProductOn (List.finRange n) (maskedFactor (fun i => ρ (coordinateGenerator i p)) a) := by
  have h := groupWord_productOn (generatorOnMask p) (generatorOnMask_zero p) (generatorOnMask_xor p)
    (List.finRange n) (List.nodup_finRange n) a
  simp only [List.mem_finRange, if_true] at h
  rw [← h, coordinateProduct_map]
  apply congrArg (coordinateProductOn (List.finRange n))
  funext i
  cases ha : a i <;> simp [maskedFactor, ha, coordinateGenerator, generatorOnMask]

section Representation

variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

private noncomputable abbrev axes (i : Fin n) := representedCoordinateAxes ρ hAdj hCentral i

/-- The represented sign word formed by multiplying the commuting signs on
the selected coordinates. -/
noncomputable def axisSignWord (a : Qubits n) : Matrix D D ℂ :=
  coordinateProductOn (List.finRange n) (maskedFactor (fun i => (axes ρ hAdj hCentral i).axisSign) a)

/-- The canonical G part, before the independently represented sign word. -/
noncomputable def canonicalGWord (a : Qubits n) : Matrix D D ℂ :=
  coordinateProductOn (List.finRange n) (maskedFactor (fun i => (axes ρ hAdj hCentral i).canonicalG) a)

noncomputable def canonicalFWord (a : Qubits n) : Matrix D D ℂ :=
  ρ (central n (hammingWeight a)) * (canonicalGWord ρ hAdj hCentral a * ρ (zWord a))

theorem axisSignWord_one : axisSignWord ρ hAdj hCentral (fun _ => false) = 1 := by
  change coordinateProductOn (List.finRange n) (fun _ => (1 : Matrix D D ℂ)) = 1
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => exact (one_mul (coordinateProductOn l (fun _ => (1 : Matrix D D ℂ)))).trans ih

/-- Sign words form an exact representation of the additive binary mask group. -/
theorem axisSignWord_mul (a b : Qubits n) :
    axisSignWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral b =
      axisSignWord ρ hAdj hCentral (fun i => xor (a i) (b i)) := by
  let S := fun i => (axes ρ hAdj hCentral i).axisSign
  let L := List.finRange n
  have hComm := maskedFactor_commutes S S b a (representedAxisSigns_commute ρ hAdj hCentral)
  change coordinateProductOn L (maskedFactor S a) * coordinateProductOn L (maskedFactor S b) = _
  rw [← coordinateProduct_mul L _ _ hComm]
  apply congrArg (coordinateProductOn L)
  funext i
  cases ha : a i <;> cases hb : b i <;>
    simp [maskedFactor, ha, hb, S, ExactCoordinateAxes.axisSign_square]

theorem axisSignWord_adjoint (a : Qubits n) :
    (axisSignWord ρ hAdj hCentral a)ᴴ = axisSignWord ρ hAdj hCentral a := by
  unfold axisSignWord
  apply coordinateProduct_adjoint
  · intro i
    unfold maskedFactor
    split
    · exact (axes ρ hAdj hCentral i).axisSign_adjoint
    · exact Matrix.conjTranspose_one
  · exact maskedFactor_commutes _ _ a a (representedAxisSigns_commute ρ hAdj hCentral)

theorem axisSignWord_eq_list (a : Qubits n) :
    axisSignWord ρ hAdj hCentral a = ((List.finRange n).map fun i =>
      if a i then (axes ρ hAdj hCentral i).axisSign else 1).prod := rfl

theorem axisSignWord_square (a : Qubits n) :
    axisSignWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral a = 1 := by
  rw [axisSignWord_mul]
  have h : (fun i => xor (a i) (a i)) = fun _ => false := by
    funext i
    cases a i <;> rfl
  rw [h, axisSignWord_one]

theorem representedAxisSign_commutes_word (j : Fin n) (g : ExtendedPauli n) :
    Commute (axes ρ hAdj hCentral j).axisSign (ρ g) := by
  have hAny (p : Fin 3) (a : Qubits n) :
      Commute (axes ρ hAdj hCentral j).axisSign (ρ (generatorOnMask p a)) := by
    rw [representedGenerator_product]
    exact maskedProduct_commutes _ _ a _ (fun i => representedAxisSign_commutes_generator ρ hAdj hCentral j i p)
  have hX : Commute (axes ρ hAdj hCentral j).axisSign (ρ (xWord (fun i => (g.word i).x))) := hAny 0 _
  have hG : Commute (axes ρ hAdj hCentral j).axisSign (ρ (gWord (fun i => (g.word i).g))) := hAny 2 _
  have hZ : Commute (axes ρ hAdj hCentral j).axisSign (ρ (zWord (fun i => (g.word i).z))) := hAny 1 _
  have hP := representedAxisSign_commutes_central ρ hAdj hCentral j g.phase
  have he := congrArg ρ (normalForm g)
  simp only [map_mul] at he
  rw [← he]
  exact ((hP.mul_right hX).mul_right hG).mul_right hZ

theorem axisSignWord_commutes_rep (a : Qubits n) (g : ExtendedPauli n) :
    Commute (axisSignWord ρ hAdj hCentral a) (ρ g) := by
  unfold axisSignWord
  exact (maskedProduct_commutes _ _ a _ (fun i => (representedAxisSign_commutes_word ρ hAdj hCentral i g).symm)).symm

theorem axisSignWord_commutes_canonicalGWord (a b : Qubits n) :
    Commute (axisSignWord ρ hAdj hCentral a) (canonicalGWord ρ hAdj hCentral b) := by
  unfold canonicalGWord
  apply maskedProduct_commutes
  intro j
  unfold axisSignWord
  exact (maskedProduct_commutes _ _ a _
    (fun i => (representedAxisSign_commutes_canonicalG ρ hAdj hCentral i j).symm)).symm

theorem axisSignWord_commutes_canonicalFWord (a b : Qubits n) :
    Commute (axisSignWord ρ hAdj hCentral a) (canonicalFWord ρ hAdj hCentral b) := by
  unfold canonicalFWord
  exact (axisSignWord_commutes_rep ρ hAdj hCentral a (central n (hammingWeight b))).mul_right
    ((axisSignWord_commutes_canonicalGWord ρ hAdj hCentral a b).mul_right
      (axisSignWord_commutes_rep ρ hAdj hCentral a (zWord b)))

/-- Split any represented G parity into its canonical axis word and the
additive sign word on the same mask. -/
theorem gWord_factorization (a : Qubits n) :
    ρ (gWord a) = canonicalGWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral a := by
  let G := fun i => (axes ρ hAdj hCentral i).canonicalG
  let S := fun i => (axes ρ hAdj hCentral i).axisSign
  let L := List.finRange n
  have hPairs := maskedFactor_commutes S G a a (representedAxisSign_commutes_canonicalG ρ hAdj hCentral)
  change ρ (generatorOnMask 2 a) = coordinateProductOn L (maskedFactor G a) * coordinateProductOn L (maskedFactor S a)
  rw [representedGenerator_product, ← coordinateProduct_mul L _ _ hPairs]
  apply congrArg (coordinateProductOn L)
  funext i
  cases ha : a i
  · simp [maskedFactor, ha]
  · simp only [maskedFactor, ha, if_true]
    exact (axes ρ hAdj hCentral i).g_factorization

/-- The same sign word appears in the F parity. F is the represented normal
form with exponents phase |a|, X=0, G=a and Z=a. -/
theorem fWord_factorization (a : Qubits n) :
    ρ (central n (hammingWeight a) * gWord a * zWord a) =
      canonicalFWord ρ hAdj hCentral a * axisSignWord ρ hAdj hCentral a := by
  rw [map_mul, map_mul, gWord_factorization ρ hAdj hCentral a, canonicalFWord]
  simp only [Matrix.mul_assoc]
  rw [(axisSignWord_commutes_rep ρ hAdj hCentral a (zWord a)).eq]

end Representation

end QSampVerif.ExtendedPauli
