import Theorems.Lem_QSampVerif_CCZUseHonestChronology
import Theorems.Lem_QSampVerif_CCZUseOriginalPads
import Theorems.Lem_QSampVerif_CCZUseFreshTwirl

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical Matrix

/-- One physical packet read. The second endpoint of each Bell pair uses Z basis. -/
inductive UseReadSlot
  | hadamard (call : Fin 4) (second : Bool)
  | controlled (call : Fin 3) (pair : Fin 8) (second : Bool)
  | direct (call : Fin 3)
  deriving DecidableEq, Fintype

/-- The direct injection reports are X, Z, Z in order. -/
def UseReadSlot.basis : UseReadSlot → MeasurementBasis
  | .hadamard _ second | .controlled _ _ second => if second then .z else .x
  | .direct g => if g = 0 then .x else .z

private def hReads (g : Fin 4) : List UseReadSlot := [.hadamard g false, .hadamard g true]

private def controlledReads (g : Fin 3) : List UseReadSlot :=
  (List.finRange 8).flatMap fun j => [.controlled g j false, .controlled g j true]

/-- Original read order across the gated corrections in Figure CCZ-use.
A controlled use lists all first-layer pairs before all second-layer pairs. -/
def cczUseReadOrder : List UseReadSlot :=
  hReads 0 ++ [.direct 0] ++ hReads 1 ++ controlledReads 0 ++ hReads 2 ++ [.direct 1] ++
    controlledReads 1 ++ [.direct 2] ++ controlledReads 2 ++ hReads 3

theorem cczUseReadOrder_length : cczUseReadOrder.length = 59 := by decide

private theorem cczUseReadOrder_nodup : cczUseReadOrder.Nodup := by decide

private theorem card_useReadSlot : Fintype.card UseReadSlot = 59 := by decide

private noncomputable def baseReadEquiv : Fin 59 ≃ UseReadSlot := by
  let sameCard : Fin cczUseReadOrder.length ≃ UseReadSlot :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, cczUseReadOrder_length, card_useReadSlot])
  have hinj := cczUseReadOrder_nodup.injective_get
  exact (finCongr cczUseReadOrder_length.symm).trans
    (Equiv.ofBijective cczUseReadOrder.get ⟨hinj,
      (Finite.injective_iff_surjective_of_equiv sameCard).1 hinj⟩)

private def relabelControlledPairs (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) : Equiv.Perm UseReadSlot := by
  let e := (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm.trans split.symm
  exact {
    toFun := fun s => match s with
      | .controlled g j b => .controlled g (e j) b
      | .hadamard g b => .hadamard g b
      | .direct g => .direct g
    invFun := fun s => match s with
      | .controlled g j b => .controlled g (e.symm j) b
      | .hadamard g b => .hadamard g b
      | .direct g => .direct g
    left_inv := fun s => by cases s <;> simp
    right_inv := fun s => by cases s <;> simp }

noncomputable def cczUseReadEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) : Fin 59 ≃ UseReadSlot :=
  baseReadEquiv.trans (relabelControlledPairs split)

theorem cczUseReadEquiv_direct (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    cczUseReadEquiv split 2 = .direct 0 ∧
      cczUseReadEquiv split 23 = .direct 1 ∧
      cczUseReadEquiv split 40 = .direct 2 :=
  ⟨rfl,rfl,rfl⟩

/-- The grouped cut containing one original physical packet. Both
endpoints of every Bell pair and all pairs of one controlled invocation
have the same grouped rank. -/
def UseReadSlot.groupRank : UseReadSlot → Fin 10
  | .hadamard h _ => ![0,2,4,9] h
  | .controlled c _ _ => ![3,6,8] c
  | .direct d => ![1,5,7] d

private theorem cczUseReadEquiv_groupRank_base (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : Fin 59) :
    (cczUseReadEquiv split j).groupRank = (baseReadEquiv j).groupRank := by
  unfold cczUseReadEquiv
  rw [Equiv.trans_apply]
  cases baseReadEquiv j <;> rfl

private def groupedPacketCuts : Fin 9 → ℕ := ![2,3,5,21,23,24,40,41,57]

private theorem cczUseRead_groupRank_thresholds (j : Fin 59) :
    ((baseReadEquiv j).groupRank : ℕ) =
      ∑ t : Fin 9, if groupedPacketCuts t ≤ j.val then (1 : ℕ) else 0 := by
  fin_cases j <;> decide

/-- Reading all original packets in chronological order visits grouped
cuts in nondecreasing order, for every first/second Bell-layer layout. -/
theorem cczUseReadEquiv_groupRank_mono (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    Monotone (fun j : Fin 59 => (cczUseReadEquiv split j).groupRank) := by
  intro i j hij
  change (cczUseReadEquiv split i).groupRank ≤ (cczUseReadEquiv split j).groupRank
  rw [cczUseReadEquiv_groupRank_base, cczUseReadEquiv_groupRank_base]
  change ((baseReadEquiv i).groupRank : ℕ) ≤ ((baseReadEquiv j).groupRank : ℕ)
  rw [cczUseRead_groupRank_thresholds, cczUseRead_groupRank_thresholds]
  apply Finset.sum_le_sum
  intro t _
  change i.val ≤ j.val at hij
  split_ifs <;> omega

/-- Read a consumed key at its labeled physical packet. -/
def chooseUseReadPad {K : Type*} (p : UseConsumedPads K) : UseReadSlot → K
  | .hadamard g b => if b then (p.1 g).2 else (p.1 g).1
  | .controlled g j b => if b then (p.2.1 g j).2 else (p.2.1 g j).1
  | .direct g => p.2.2 g

/-- Repack the measured pads in the actual 59-packet execution order. -/
noncomputable def useChronologicalReadPads {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    UseConsumedPads K ≃ (Fin 59 → K) :=
  (show UseConsumedPads K ≃ (UseReadSlot → K) from
    { toFun := chooseUseReadPad
      invFun := fun f =>
        (fun g => (f (.hadamard g false),f (.hadamard g true)),
         fun g j => (f (.controlled g j false),f (.controlled g j true)),
         fun g => f (.direct g))
      left_inv := by intro p; rfl
      right_inv := by
        intro f
        funext s
        rcases s with ⟨g,b⟩ | ⟨g,j,b⟩ | g
        · cases b <;> rfl
        · cases b <;> rfl
        · rfl }).trans (Equiv.arrowCongr (cczUseReadEquiv split).symm (Equiv.refl _))

theorem useChronologicalReadPads_apply {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (p : UseConsumedPads K) (i : Fin 59) :
    useChronologicalReadPads split p i = chooseUseReadPad p (cczUseReadEquiv split i) := rfl

/-- All fourteen original physical pad tables are equivalent to separate live keys,
chronologically indexed measured-basis keys, and discarded lower-track keys. -/
noncomputable def originalUseChronologicalPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
        (Fin 14 → Fin 59 → Report v × Report v) ×
        (Fin 14 → UseDiscardedPads (Report v × Report v)) :=
  let E := Equiv.piCongrRight fun _ : Fin 14 =>
    (useConsumedMeasurementBasis v).trans (useChronologicalReadPads split)
  (originalUseLayerPadEquiv split tr π h c t).trans
    ((Equiv.refl _).prodCongr (E.prodCongr (Equiv.refl _)))

/-- The computational-word encoding of the flip and phase coordinates of one
prescribed physical trap packet. -/
abbrev UseTwirlWordPad (v : ℕ) :=
  (Fin (3 * 7 ^ v) → ZMod 2) × (Fin (3 * 7 ^ v) → ZMod 2)

/-- Flatten a coordinate-first schedule of fourteen injections into the exact
826 consecutive physical packet reads. -/
def flattenChronologicalUsePads (v : ℕ) :
    (Fin 14 → Fin 59 → Report v × Report v) ≃ (Fin (14 * 59) → UseTwirlWordPad v) := by
  let W := (useReportWord v).prodCongr (useReportWord v)
  let I : Fin 14 × Fin 59 ≃ Fin (14 * 59) := finProdFinEquiv
  exact {
    toFun := fun p i => W (p (I.symm i).1 (I.symm i).2)
    invFun := fun p i j => W.symm (p (I (i,j)))
    left_inv := by intro p; funext i j; simp
    right_inv := by intro p; funext i; simp }

/-- From original key samples to the exact tape expected by the word-basis twirl,
with every live and discarded lower-track pad still retained. -/
noncomputable def originalUseTwirlPadEquiv {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports) :
    (Fin 14 → OriginalUsePads v) ≃
      (Fin 14 → Fin 3 → Report v × Report v) ×
        (Fin (14 * 59) → UseTwirlWordPad v) ×
        (Fin 14 → UseDiscardedPads (Report v × Report v)) :=
  (originalUseChronologicalPadEquiv split tr π h c t).trans
    ((Equiv.refl _).prodCongr ((flattenChronologicalUsePads v).prodCongr (Equiv.refl _)))

private abbrev WordPad (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

private theorem wordPadTableAverage (m : ℕ → ℕ) (n : ℕ) :
    (Fintype.card (∀ i : Fin n, WordPad (m i)) : ℂ)⁻¹ =
      ∏ i ∈ Finset.range n, (Fintype.card (WordPad (m i)) : ℂ)⁻¹ := by
  rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
  exact Fin.prod_univ_eq_prod_range (fun i => (Fintype.card (WordPad (m i)) : ℂ)⁻¹) n

/-- An exact original key reindex lets the whole raw-record path use the
chronological partial twirl while still averaging the live and discarded keys. -/
theorem averagedOriginalPads_eq_twirl {Orig Live Discard : Type*}
    [Fintype Orig] [Fintype Live] [Fintype Discard]
    {V A R : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (n : ℕ) (E : Orig ≃ Live × (∀ i : Fin n, WordPad (m i)) × Discard)
    (round : Live → Discard → ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i)) :
    (Fintype.card Orig : ℂ)⁻¹ •
      (∑ o : Orig, let p := E o
        followUsePathAt (fun i k =>
          let a := round p.1 p.2.2 i
          acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p.2.1) =
      ((Fintype.card Live : ℂ)⁻¹ * (Fintype.card Discard : ℂ)⁻¹) •
        (∑ live : Live, ∑ discarded : Discard,
          followUsePath (fun i =>
            let a := round live discarded i
            acceptingTwirlRound a.prepare a.attack a.accept a.raw) n) := by
  let P := ∀ i : Fin n, WordPad (m i)
  let F (l : Live) (d : Discard) (p : P) := followUsePathAt (fun i k =>
    let a := round l d i
    acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) n p
  let a := (Fintype.card Live : ℂ)⁻¹
  let b := (Fintype.card Discard : ℂ)⁻¹
  let z := ∏ i ∈ Finset.range n, (Fintype.card (WordPad (m i)) : ℂ)⁻¹
  have hn : (Fintype.card Orig : ℂ)⁻¹ = a * b * z := by
    rw [Fintype.card_congr E]
    simp only [a, b, z, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, ← wordPadTableAverage]
    ring
  change _ • (∑ o, F (E o).1 (E o).2.2 (E o).2.1) = _
  rw [Equiv.sum_comp E (fun p => F p.1 p.2.2 p.2.1), hn]
  simp only [Fintype.sum_prod_type]
  have hComm : (∑ l : Live, ∑ p : P, ∑ d : Discard, F l d p) =
      ∑ l : Live, ∑ d : Discard, ∑ p : P, F l d p :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  refine (congrArg ((a * b * z) • ·) hComm).trans ?_
  rw [← smul_smul]
  apply congrArg ((a * b) • ·)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  exact freshUsePath_eq_twirl m (round l d) n

/-- The joint original input-pad average for the fourteen-injection layer is
exactly the chronological twirl of its 826 raw basis reads. Each branch may use
arbitrary compatible quantum dimensions and retain the original raw records. -/
theorem originalUseLayerPads_eq_twirl {v : ℕ} {V A R : ℕ → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (h : Fin 14 → Fin 4 → BellLabel)
    (c : Fin 14 → Fin 3 → Fin 8 → BellLabel) (t : Fin 14 → Reports)
    (round : (Fin 14 → Fin 3 → Report v × Report v) →
      (Fin 14 → UseDiscardedPads (Report v × Report v)) →
       ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (3 * 7 ^ v)) :
    (Fintype.card (Fin 14 → OriginalUsePads v) : ℂ)⁻¹ •
      (∑ o : Fin 14 → OriginalUsePads v, let p := originalUseTwirlPadEquiv split tr π h c t o
        followUsePathAt (fun i k =>
          let a := round p.1 p.2.2 i
          acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw k) (14 * 59) p.2.1) =
      ((Fintype.card (Fin 14 → Fin 3 → Report v × Report v) : ℂ)⁻¹ *
        (Fintype.card (Fin 14 → UseDiscardedPads (Report v × Report v)) : ℂ)⁻¹) •
        (∑ live, ∑ discarded,
          followUsePath (fun i =>
            let a := round live discarded i
            acceptingTwirlRound a.prepare a.attack a.accept a.raw) (14 * 59)) :=
  averagedOriginalPads_eq_twirl (fun _ => 3 * 7 ^ v) (14 * 59)
    (originalUseTwirlPadEquiv split tr π h c t) round

private def NativeUseInstruction.canonicalReadSlots : NativeUseInstruction → List UseReadSlot
  | .cnot .. | .pauli .. => []
  | .hadamard _ h => hReads h
  | .measure _ _ g => [.direct g]
  | .controlledCNOT g .. => controlledReads g

/-- Read the native instruction schedule in physical packet order. Within each
controlled use, preserve its two Bell layers and the specified pair ordering. -/
def nativeUsePhysicalReadOrder (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) : List UseReadSlot :=
  (nativeUseInstructions.flatMap NativeUseInstruction.canonicalReadSlots).map
    (relabelControlledPairs split)

private theorem nativeUseCanonicalReadOrder :
    nativeUseInstructions.flatMap NativeUseInstruction.canonicalReadSlots = cczUseReadOrder := by
  decide

theorem nativeUsePhysicalReadOrder_length (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    (nativeUsePhysicalReadOrder split).length = 59 := by
  simp only [nativeUsePhysicalReadOrder, nativeUseCanonicalReadOrder, List.length_map,
    cczUseReadOrder_length]

/-- The exact packet index used to rearrange the original pads is the index
used by the native injection instructions, including a noncanonical split. -/
theorem nativeUsePhysicalReadOrder_get (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (i : Fin 59) :
    (nativeUsePhysicalReadOrder split)[i.val]'(by
      rw [nativeUsePhysicalReadOrder_length]
      exact i.isLt) = cczUseReadEquiv split i := by
  simp only [nativeUsePhysicalReadOrder, nativeUseCanonicalReadOrder, List.getElem_map]
  rfl

/-- The pad table read by the physical instruction at each position is the
corresponding independent chronological pad used in the twirl. -/
theorem useChronologicalReadPads_native {K : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (p : UseConsumedPads K) (i : Fin 59) :
    useChronologicalReadPads split p i = chooseUseReadPad p
      ((nativeUsePhysicalReadOrder split)[i.val]'(by
        rw [nativeUsePhysicalReadOrder_length]
        exact i.isLt)) := by
  rw [nativeUsePhysicalReadOrder_get, useChronologicalReadPads_apply]

/-- Combining the fourteen actual invocation schedules gives exactly the
packet count of the chronological original-pad twirl. -/
theorem nativeUseLayerReadOrder_length (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    ((List.finRange 14).flatMap fun i => (nativeUsePhysicalReadOrder split).map (i, ·)).length =
      14 * 59 := by
  simp [List.length_flatMap, nativeUsePhysicalReadOrder_length]

end QSampVerif.CCZInjection
