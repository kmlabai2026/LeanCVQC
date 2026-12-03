import Theorems.Lem_QSampVerif_MBQCTrapBrickwork
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCCopyReplay
open scoped Matrix Classical

noncomputable section

namespace VerticalSweep

variable {rows cols n : ℕ}

/-- A matched edge in a single column with its in-bounds lower endpoint. -/
abbrev Pair (rows : ℕ) (column : ℕ) := { row : ℕ // row + 1 < rows ∧ brickworkVertical row column = true }

def upper {column : ℕ} (p : Pair rows column) : Fin rows := ⟨p.val,Nat.lt_of_succ_lt p.property.1⟩

def lower {column : ℕ} (p : Pair rows column) : Fin rows := ⟨p.val+1,p.property.1⟩

private theorem endpoints_disjoint {column : ℕ} {p q : Pair rows column} (h : p ≠ q) :
    upper p ≠ upper q ∧ upper p ≠ lower q ∧ lower p ≠ upper q ∧ lower p ≠ lower q := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun he => h (Subtype.ext (congrArg Fin.val he))
  · intro he
    have hVal : p.val = q.val+1 := congrArg Fin.val he
    have hp := verticalMate_upper p.property.1 p.property.2
    have hq := verticalMate_lower (rows := rows) q.property.2
    rw [hVal, hq] at hp
    simp only [Option.some.injEq] at hp
    omega
  · intro he
    have hVal : p.val+1 = q.val := congrArg Fin.val he
    have hp := verticalMate_lower (rows := rows) p.property.2
    have hq := verticalMate_upper q.property.1 q.property.2
    rw [← hVal, hp] at hq
    simp only [Option.some.injEq] at hq
    omega
  · intro he
    apply h
    apply Subtype.ext
    have hVal : p.val+1 = q.val+1 := congrArg Fin.val he
    omega

def round (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (p : Pair rows column.val) : RoundStep n :=
  L.edgeStep (.vertical p.val column.val) ⟨Nat.lt_of_succ_lt p.property.1,column.isLt,p.property.1,column.isLt⟩

def liveKet (B : MBQCCopyReplay) (color : Bool) (column : Fin cols) (row : Fin rows) : Bool → ℂ :=
  encryptedVertex (B.enteringKey row.val column.val) (checkedVertex color (row,column))

def matchedKet (B : MBQCCopyReplay) (color : Bool) (column : Fin cols) (row : Fin rows) : Bool → ℂ :=
  encryptedVertex (B.horizontalKey row.val column.val) (checkedVertex color (row,column))

def nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) : Fin n → Bool → ℂ :=
  Function.update
    (Function.update ket (L.data (lower p,column)) (matchedKet B color column (lower p)))
    (L.data (upper p,column)) (matchedKet B color column (upper p))

def response (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (ψ : QState n)
    (p : Pair rows column.val) : QState n :=
  runLayered (round L column p).circ ψ

private theorem applyOutside (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) (q : Fin n)
    (hu : q ≠ L.data (upper p,column)) (hl : q ≠ L.data (lower p,column)) :
    nextKets L B color column ket p q = ket q := by simp only [nextKets, Function.update_of_ne hu, Function.update_of_ne hl]

private theorem applyUpper (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) :
    nextKets L B color column ket p (L.data (upper p,column)) = matchedKet B color column (upper p) :=
  Function.update_self _ _ _

private theorem applyLower (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) :
    nextKets L B color column ket p (L.data (lower p,column)) = matchedKet B color column (lower p) := by
  have hd : L.data (lower p,column) ≠ L.data (upper p,column) := by
    intro he
    have h := congrArg (fun u => u.1.val) (L.data.injective he)
    change p.val+1 = p.val at h
    omega
  simp only [nextKets, Function.update_of_ne hd, Function.update_self]

private theorem dataOther (L : MBQCQuantumGrid rows cols n) (column : Fin cols) {p q : Pair rows column.val} (h : p ≠ q) :
    (L.data (upper p,column) ≠ L.data (upper q,column) ∧ L.data (upper p,column) ≠ L.data (lower q,column)) ∧
    (L.data (lower p,column) ≠ L.data (upper q,column) ∧ L.data (lower p,column) ≠ L.data (lower q,column)) := by
  obtain ⟨huu,hul,hlu,hll⟩ := endpoints_disjoint h
  exact ⟨⟨fun he => huu (congrArg Prod.fst (L.data.injective he)),fun he => hul (congrArg Prod.fst (L.data.injective he))⟩,
    ⟨fun he => hlu (congrArg Prod.fst (L.data.injective he)),fun he => hll (congrArg Prod.fst (L.data.injective he))⟩⟩

private theorem foldResponse_smul (L : MBQCQuantumGrid rows cols n) (column : Fin cols)
    (ps : List (Pair rows column.val)) (c : ℂ) (ψ : QState n) :
    ps.foldl (response L column) (c • ψ) = c • ps.foldl (response L column) ψ := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    have hStep : response L column (c • ψ) p = c • response L column ψ p := by
      simp only [response, ← nativeCircuitLinear_apply, map_smul]
    simp only [List.foldl_cons, hStep, ih]

/-- The complete native vertical matching has unit-modulus product
transport, changing the replay keys on precisely the matched endpoints. -/
theorem run_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (column : Fin cols) (ps : List (Pair rows column.val)) (hp : ps.Nodup)
    (ket : Fin n → Bool → ℂ)
    (hReady : ∀ p ∈ ps, ket (L.data (upper p,column)) = liveKet B color column (upper p) ∧
      ket (L.data (lower p,column)) = liveKet B color column (lower p)) :
    let final := ps.foldl (nextKets L B color column) ket
    ∃ c : ℂ, ‖c‖ = 1 ∧ ps.foldl (response L column) (wireProduct ket) = c • wireProduct final ∧
      (∀ p ∈ ps, final (L.data (upper p,column)) = matchedKet B color column (upper p) ∧
        final (L.data (lower p,column)) = matchedKet B color column (lower p)) ∧
      ∀ q : Fin n, (∀ p ∈ ps, q ≠ L.data (upper p,column) ∧ q ≠ L.data (lower p,column)) → final q = ket q := by
  induction ps generalizing ket with
  | nil => exact ⟨1,by simp,by simp,by simp,by simp⟩
  | cons p ps ih =>
    let next := nextKets L B color column ket p
    have hDifferent (q : Pair rows column.val) (hq : q ∈ ps) : q ≠ p :=
      fun he => (List.nodup_cons.mp hp).1 (he ▸ hq)
    obtain ⟨hu, hl⟩ := hReady p List.mem_cons_self
    obtain ⟨c,hC,hStep⟩ := brickworkVerticalProduct L B hRows color p.property.1 column.isLt p.property.2 ket hu hl
    have hStep' : response L column (wireProduct ket) p = c • wireProduct next := hStep
    obtain ⟨d,hD,hTail,hTouched,hOutside⟩ := ih (List.nodup_cons.mp hp).2 next (fun q hq => by
      obtain ⟨⟨huu,hul⟩,⟨hlu,hll⟩⟩ := dataOther L column (hDifferent q hq)
      have hr := hReady q (List.mem_cons_of_mem _ hq)
      exact ⟨(applyOutside L B color column ket p _ huu hul).trans hr.1,
        (applyOutside L B color column ket p _ hlu hll).trans hr.2⟩)
    refine ⟨c*d,by simp [hC,hD],?_,?_,?_⟩
    · rw [List.foldl_cons, hStep', foldResponse_smul, hTail, smul_smul]
      rfl
    · intro q hq
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨(hOutside _ (fun k hk => (dataOther L column (hDifferent k hk).symm).1)).trans
          (applyUpper L B color column ket q),
          (hOutside _ (fun k hk => (dataOther L column (hDifferent k hk).symm).2)).trans
          (applyLower L B color column ket q)⟩
      · exact hTouched q hq
    · intro q hq
      rw [List.foldl_cons, hOutside q (fun k hk => hq k (List.mem_cons_of_mem _ hk))]
      exact applyOutside L B color column ket p q (hq p List.mem_cons_self).1 (hq p List.mem_cons_self).2

end VerticalSweep

end

end QSampVerif.TrapCopy
