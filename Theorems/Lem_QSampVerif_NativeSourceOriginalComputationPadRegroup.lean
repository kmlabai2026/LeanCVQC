import Theorems.Lem_QSampVerif_NativeSourceOriginalComputationTickets
import Theorems.Lem_QSampVerif_RSPOrientedPreparationInput

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

noncomputable section

private abbrev SourcePadTicket := (Qubits 2 × Bool) × Qubits 4
private abbrev SourcePadSpare (computational : Bool) :=
  OriginalIdealPreparationSparePadCoin computational × (if computational then Qubits 2 else Unit)

private instance sourcePadSpare_fintype (b : Bool) : Fintype (SourcePadSpare b) := by
  cases b <;> unfold SourcePadSpare <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

private instance sourcePadSpare_nonempty (b : Bool) : Nonempty (SourcePadSpare b) := by
  cases b <;> unfold SourcePadSpare <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

/-- Recover the actual first computation label from the original
source request coin and the proposed retained first answer. -/
def nativeSourceComputationTicketLabel (computational : Bool) (q : SourcePadTicket) : RSPComputationLabel :=
  if computational then .computational q.1.2
  else .equatorial (rspEquatorPhase (bitsEquivFin 2 q.1.1) q.1.2)

theorem nativeSourceComputationTicketLabel_request (computational : Bool) (q : SourcePadTicket) :
    let mode : RSPComputationMode := if computational then .computational else .equatorial
    computationSiteLabel (mode.axis (bitsEquivFin 2 q.1.1)) q.1.2 =
      nativeSourceComputationTicketLabel computational q := by
  intro mode
  let choice := bitsEquivFin 2 q.1.1
  cases computational
  · exact rspComputationLabel_equatorial ⟨0,fun _ => RSPComputationMode.equatorial.axis choice,
      fun _ => q.1.2⟩ choice rfl
  · exact rspComputationLabel_computational ⟨0,fun _ => Z,fun _ => q.1.2⟩ rfl

/-- Reindex the actual source request coin, proposed retained first
answer, and original graph seed into the initial X/T pad and the
original spare coins for the same computation mode. -/
def nativeSourceComputationKeyRegroup (computational : Bool) : SourcePadTicket ≃ Key × SourcePadSpare computational :=
  ((nativeSourceComputationPadCoinEquiv computational).trans
    ((originalIdealPreparationPadCoinEquiv computational).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

theorem nativeSourceComputationKeyRegroup_key (computational : Bool) (q : SourcePadTicket) :
    (nativeSourceComputationKeyRegroup computational q).1 =
      rspInitialPadKeyOfCoins (nativeSourceComputationTicketLabel computational q) q.2 := by
  let d := nativeSourceComputationPadCoinEquiv computational q
  change (originalIdealPreparationPadCoinEquiv computational d.1).1 = _
  rw [originalIdealPreparationPadCoinEquiv_key]
  cases computational <;> rfl

/-- The original computation description is recovered from the
initial physical key at that source address. This keeps all other
original setup and masked preparation coins as exact spares. -/
theorem nativeSourceComputationKeyRegroup_description (computational : Bool) (q : SourcePadTicket) :
    let k := (nativeSourceComputationKeyRegroup computational q).1
    nativeSourceComputationTicketLabel computational q =
      if computational then .computational (decide (k.1 = 1)) else .equatorial (equatorPadExponent k.1 k.2) := by
  intro k
  cases computational
  · change RSPComputationLabel.equatorial (rspEquatorPhase (bitsEquivFin 2 q.1.1) q.1.2) = RSPComputationLabel.equatorial (equatorPadExponent k.1 k.2)
    have h : k = (((q.2 0).toNat : ZMod 2), equatorPadExponent ((q.2 0).toNat : ZMod 2)
        (rspEquatorPhase (bitsEquivFin 2 q.1.1) q.1.2)) := nativeSourceComputationKeyRegroup_key false q
    rw [h]
    congr 1
    cases q.2 0 <;> simp [equatorPadExponent]
  · change RSPComputationLabel.computational q.1.2 = RSPComputationLabel.computational (decide (k.1 = 1))
    have h : k.1 = (q.1.2.toNat : ZMod 2) := congrArg Prod.fst (nativeSourceComputationKeyRegroup_key true q)
    rw [h]
    cases q.1.2 <;> decide

/-- Recover the original first request axis and first reply from its
long key and preparation mode. -/
def nativeSourceComputationKeyAxisReply (computational : Bool) (key : Key) : Axis × Bool :=
  if computational then (Z,decide (key.1 = 1))
  else
    let first := rspEquatorPhaseEquiv.symm (equatorPadExponent key.1 key.2)
    (RSPComputationMode.equatorial.axis first.1,first.2)

theorem nativeSourceComputationKeyRegroup_axisReply (computational : Bool) (q : SourcePadTicket) :
    let mode := if computational then RSPComputationMode.computational else .equatorial
    nativeSourceComputationKeyAxisReply computational (nativeSourceComputationKeyRegroup computational q).1 =
      (mode.axis (bitsEquivFin 2 q.1.1),q.1.2) := by
  intro mode
  let k := (nativeSourceComputationKeyRegroup computational q).1
  have h := nativeSourceComputationKeyRegroup_description computational q
  change nativeSourceComputationTicketLabel computational q =
    (if computational then .computational (decide (k.1 = 1)) else .equatorial (equatorPadExponent k.1 k.2)) at h
  cases computational
  · have he : rspEquatorPhase (bitsEquivFin 2 q.1.1) q.1.2 = equatorPadExponent k.1 k.2 :=
      RSPComputationLabel.equatorial.inj h
    change (RSPComputationMode.equatorial.axis (rspEquatorPhaseEquiv.symm (equatorPadExponent k.1 k.2)).1,
      (rspEquatorPhaseEquiv.symm (equatorPadExponent k.1 k.2)).2) = _
    rw [← he]
    exact congrArg (fun v => (RSPComputationMode.equatorial.axis v.1,v.2))
      (rspEquatorPhaseEquiv.symm_apply_apply (bitsEquivFin 2 q.1.1,q.1.2))
  · have he : q.1.2 = decide (k.1 = 1) := RSPComputationLabel.computational.inj h
    exact congrArg (fun v => (Z,v)) he.symm

/-- Every addressed active retained source call uses a distinct
uniform pad. The first-axis, answer and graph seed regrouping
preserves the whole original spare coin table. -/
def nativeSourceComputationKeyTableRegroup {J : Type} (mode : J → Bool) :
    (J → SourcePadTicket) ≃ (J → Key) × (∀ j, SourcePadSpare (mode j)) :=
  (Equiv.piCongrRight (fun j => nativeSourceComputationKeyRegroup (mode j))).trans
    (Equiv.arrowProdEquivProdArrow J (fun _ => Key) (fun j => SourcePadSpare (mode j)))

theorem nativeSourceComputationKeyTableRegroup_key {J : Type} (mode : J → Bool)
    (q : J → SourcePadTicket) :
    (nativeSourceComputationKeyTableRegroup mode q).1 = fun j =>
      rspInitialPadKeyOfCoins (nativeSourceComputationTicketLabel (mode j) (q j)) (q j).2 :=
  funext (fun j => nativeSourceComputationKeyRegroup_key (mode j) (q j))

/-- Every inverse of the same initial long key book supplies the same
actual first requests and replies at the original graph positions. -/
theorem nativeSourceComputationKeyTableRegroup_inverseAxisReply {J : Type} (mode : J → Bool)
    (key : J → Key) (spare : ∀ j, SourcePadSpare (mode j)) (j : J) :
    let q := (nativeSourceComputationKeyTableRegroup mode).symm (key,spare) j
    let slot := if mode j then RSPComputationMode.computational else .equatorial
    (slot.axis (bitsEquivFin 2 q.1.1),q.1.2) = nativeSourceComputationKeyAxisReply (mode j) (key j) := by
  intro q slot
  let E := nativeSourceComputationKeyTableRegroup mode
  have hKey : (nativeSourceComputationKeyRegroup (mode j) q).1 = key j :=
    congrFun (congrArg Prod.fst (E.apply_symm_apply (key,spare))) j
  exact (nativeSourceComputationKeyRegroup_axisReply (mode j) q).symm.trans
    (congrArg (nativeSourceComputationKeyAxisReply (mode j)) hKey)

/-- The real original early/late private computation coordinates
give the exact joint uniform initial long key book, with the original
spare coordinates carried independently until the callback uses them. -/
theorem nativeSourceComputationKeyTableRegroup_average {J : Type} [Fintype J] [DecidableEq J]
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (mode : J → Bool)
    (f : (J → Key) → (∀ j, SourcePadSpare (mode j)) → Y) :
    let E := nativeSourceComputationKeyTableRegroup mode
    (Fintype.card (J → SourcePadTicket) : ℂ)⁻¹ • ∑ q : J → SourcePadTicket, f (E q).1 (E q).2 =
      (Fintype.card (J → Key) : ℂ)⁻¹ • ∑ key : J → Key,
        (Fintype.card (∀ j, SourcePadSpare (mode j)) : ℂ)⁻¹ • ∑ spare : ∀ j, SourcePadSpare (mode j), f key spare := by
  intro E
  apply nativeMBQCUniform_reindex_split E
  intro key spare
  rw [Equiv.apply_symm_apply]

/-- Complete the first-answer word from the fixed marked replies and
an independent answer at every pristine active source position. -/
def nativeSourceComputationMarkedAnswers {J : Type*} [DecidableEq J] (T : Finset J)
    (word : ↥T → Bool) (free : {j : J // j ∉ T} → Bool) : J → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => Bool)).symm (word,free)

/-- Completing prescribed marked replies inside the original first
answer law contributes one factor of two per fixed reply. -/
theorem nativeSourceComputation_markedAnswers_average {J Y : Type*} [Fintype J] [DecidableEq J] [AddCommMonoid Y] [Module ℂ Y]
    (T : Finset J) (word : ↥T → Bool) (read : (J → Bool) → Y) :
    let A := {j : J // j ∉ T} → Bool
    let E := Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => Bool)
    (Fintype.card A : ℂ)⁻¹ • ∑ free : A, read (nativeSourceComputationMarkedAnswers T word free) =
      (2 : ℂ)^T.card • ((Fintype.card (J → Bool) : ℂ)⁻¹ • ∑ v : J → Bool, if (E v).1 = word then read v else 0) := by
  intro A E
  let B := ↥T → Bool
  let pay (v : J → Bool) := if (E v).1 = word then read v else 0
  have hSum : (∑ v, pay v) = ∑ free : A, read (nativeSourceComputationMarkedAnswers T word free) := by
    rw [← E.symm.sum_comp pay,Fintype.sum_prod_type]
    simp only [pay,Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single word]
    · simp only [if_true,nativeSourceComputationMarkedAnswers,E]
      exact Finset.sum_congr (by ext i; simp) (fun _ _ => rfl)
    · intro v _ hv
      simp [hv]
    · simp
  have hCard : Fintype.card (J → Bool) = 2^T.card * Fintype.card A := by
    rw [Fintype.card_congr E,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  change _ = (2 : ℂ)^T.card • ((Fintype.card (J → Bool) : ℂ)⁻¹ • ∑ v, pay v)
  have hTwo : (2 : ℂ)^T.card ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hSum,smul_smul,hCard,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_inv_rev,mul_left_comm,
    mul_inv_cancel₀ hTwo,mul_one]

/-- A fixed subset of marked replies can be charged to the uniform
word average when every complete-word contribution is nonnegative. -/
theorem nativeSourceComputation_markedAnswers_average_le {J : Type*} [Fintype J] [DecidableEq J]
    (T : Finset J) (word : ↥T → Bool) (mass : (J → Bool) → ℝ) (hMass : ∀ w, 0 ≤ mass w) :
    let A := {j : J // j ∉ T} → Bool
    (Fintype.card A : ℝ)⁻¹ * ∑ free : A, mass (nativeSourceComputationMarkedAnswers T word free) ≤
      (2 : ℝ)^T.card * ((Fintype.card (J → Bool) : ℝ)⁻¹ * ∑ v : J → Bool, mass v) := by
  intro A
  let E := Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => Bool)
  have h := congrArg Complex.re (nativeSourceComputation_markedAnswers_average T word (fun w => (mass w : ℂ)))
  have hCast (w : J → Bool) : (if (E w).1 = word then (mass w : ℂ) else 0).re =
      if (E w).1 = word then mass w else 0 := by
    split <;> simp
  have hExact : (Fintype.card A : ℝ)⁻¹ * ∑ free : A, mass (nativeSourceComputationMarkedAnswers T word free) =
      (2 : ℝ)^T.card * ((Fintype.card (J → Bool) : ℝ)⁻¹ * ∑ v : J → Bool, if (E v).1 = word then mass v else 0) := by
    simp only [smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_pow,
      ← Complex.ofReal_ofNat (n := 2),Complex.re_ofReal_mul,Complex.re_sum,Complex.ofReal_re] at h
    exact h.trans (by simp only [E,hCast])
  rw [hExact]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun w _ => by split <;> simp [hMass]

/-- Push the prescribed original marked first replies through the
uniform long-key regrouping. The exact indicator on the inverse
key coordinates is available to both rectangular arms. -/
theorem nativeSourceComputationKeyTableRegroup_markedAverage {J : Type} {Y : Type*} [Fintype J] [DecidableEq J] [AddCommMonoid Y] [Module ℂ Y]
    (mode : J → Bool) (T : Finset J) (word : ↥T → Bool)
    (read : (J → Key) → (∀ j, SourcePadSpare (mode j)) → Y) :
    let A := {j : J // j ∉ T} → Bool
    let Tickets := J → SourcePadTicket
    let E : Tickets ≃ (J → Key) × (∀ j, SourcePadSpare (mode j)) := nativeSourceComputationKeyTableRegroup mode
    let F := Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => Bool)
    let valid (q : Tickets) := (F (fun j => (q j).1.2)).1 = word
    let ticket (axis : J → Qubits 2) (free : A) (pad : J → Qubits 4) : Tickets :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers T word free j),pad j)
    (Fintype.card (J → Qubits 2) : ℂ)⁻¹ • ∑ axis : J → Qubits 2,
      (Fintype.card A : ℂ)⁻¹ • ∑ free : A,
        (Fintype.card (J → Qubits 4) : ℂ)⁻¹ • ∑ pad : J → Qubits 4,
          read (E (ticket axis free pad)).1 (E (ticket axis free pad)).2 =
    (2 : ℂ)^T.card • ((Fintype.card (J → Key) : ℂ)⁻¹ • ∑ key : J → Key,
      (Fintype.card (∀ j, SourcePadSpare (mode j)) : ℂ)⁻¹ • ∑ spare : ∀ j, SourcePadSpare (mode j),
        if valid (E.symm (key,spare)) then read key spare else 0) := by
  intro A Tickets E F valid ticket
  let Ax := J → Qubits 2
  let Ans := J → Bool
  let Pad := J → Qubits 4
  let book : Tickets ≃ Ax × Ans × Pad := (Equiv.arrowProdEquivProdArrow _ _ _).trans
    (((Equiv.arrowProdEquivProdArrow J (fun _ => Qubits 2) (fun _ => Bool)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  let readQ (q : Tickets) := if valid q then read (E q).1 (E q).2 else 0
  have hChoose (axis : Ax) := nativeSourceComputation_markedAnswers_average T word
    (fun v => (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad,
      let q := book.symm (axis,v,p)
      read (E q).1 (E q).2)
  have hMask (axis : Ax) (v : Ans) :
      (if (F v).1 = word then (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad,
        read (E (book.symm (axis,v,p))).1 (E (book.symm (axis,v,p))).2 else 0) =
      (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad, readQ (book.symm (axis,v,p)) := by
    change (if (F v).1 = word then _ else 0) =
      (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad, if (F v).1 = word then
        read (E (book.symm (axis,v,p))).1 (E (book.symm (axis,v,p))).2 else 0
    by_cases h : (F v).1 = word <;> simp [h]
  have hSplit := nativeMBQCUniform_reindex_split book readQ
    (fun axis (vp : Ans × Pad) => readQ (book.symm (axis,vp.1,vp.2))) (fun _ _ => rfl)
  have hTapes : (Fintype.card Tickets : ℂ)⁻¹ • ∑ q : Tickets, readQ q =
      (Fintype.card Ax : ℂ)⁻¹ • ∑ axis : Ax, (Fintype.card Ans : ℂ)⁻¹ • ∑ v : Ans,
        (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad, readQ (book.symm (axis,v,p)) := by
    simpa only [Equiv.symm_apply_apply,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
      Finset.smul_sum,smul_smul,mul_comm] using hSplit
  have hKeys : (Fintype.card Tickets : ℂ)⁻¹ • ∑ q : Tickets, readQ q =
      (Fintype.card (J → Key) : ℂ)⁻¹ • ∑ key : J → Key,
        (Fintype.card (∀ j, SourcePadSpare (mode j)) : ℂ)⁻¹ • ∑ spare : ∀ j, SourcePadSpare (mode j),
          if valid (E.symm (key,spare)) then read key spare else 0 := by
    simpa only [readQ,E,Prod.eta,Equiv.symm_apply_apply] using nativeSourceComputationKeyTableRegroup_average mode
      (fun key spare => if valid (E.symm (key,spare)) then read key spare else 0)
  let norm (axis : Ax) := (Fintype.card Ans : ℂ)⁻¹ • ∑ v : Ans,
    (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, readQ (book.symm (axis,v,pad))
  have hEach (axis : Ax) :
      (Fintype.card A : ℂ)⁻¹ • ∑ free : A,
        (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
          read (E (ticket axis free pad)).1 (E (ticket axis free pad)).2 = (2 : ℂ)^T.card • norm axis := by
    have h := hChoose axis
    dsimp only at h
    refine h.trans (congrArg (((2 : ℂ)^T.card) • ·) (congrArg (((Fintype.card Ans : ℂ)⁻¹) • ·) ?_))
    exact Finset.sum_congr rfl fun v _ => hMask axis v
  rw [← hKeys,hTapes]
  change _ = (2 : ℂ)^T.card • ((Fintype.card Ax : ℂ)⁻¹ • ∑ axis : Ax, norm axis)
  calc
    _ = (Fintype.card Ax : ℂ)⁻¹ • ∑ axis : Ax, (2 : ℂ)^T.card • norm axis :=
      congrArg (((Fintype.card Ax : ℂ)⁻¹) • ·) (Finset.sum_congr rfl fun axis _ => hEach axis)
    _ = _ := by
      simp only [← Finset.smul_sum,smul_smul]
      rw [mul_comm ((Fintype.card Ax : ℂ)⁻¹) ((2 : ℂ)^T.card)]

/-- A readout using the original first requests and replies can
enforce the marked-answer condition directly on the uniform key book. -/
theorem nativeSourceComputationKeyTableRegroup_markedKeyAverage {J : Type} {Y : Type*} [Fintype J] [DecidableEq J]
    [AddCommMonoid Y] [Module ℂ Y] (mode : J → Bool) (T : Finset J) (word : ↥T → Bool)
    (read : (J → Key) → Y) :
    let A := {j : J // j ∉ T} → Bool
    let E := nativeSourceComputationKeyTableRegroup mode
    let ticket (axis : J → Qubits 2) (free : A) (pad : J → Qubits 4) : J → SourcePadTicket :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers T word free j),pad j)
    (Fintype.card (J → Qubits 2) : ℂ)⁻¹ • ∑ axis : J → Qubits 2,
      (Fintype.card A : ℂ)⁻¹ • ∑ free : A,
        (Fintype.card (J → Qubits 4) : ℂ)⁻¹ • ∑ pad : J → Qubits 4, read (E (ticket axis free pad)).1 =
    (2 : ℂ)^T.card • ((Fintype.card (J → Key) : ℂ)⁻¹ • ∑ key : J → Key,
      if (fun j : ↥T => (nativeSourceComputationKeyAxisReply (mode j) (key j)).2) = word then read key else 0) := by
  intro A E ticket
  let F := Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => Bool)
  let Spare := ∀ j, SourcePadSpare (mode j)
  let keyWord (key : J → Key) (j : ↥T) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).2
  have hWord (key : J → Key) (spare : Spare) :
      (F (fun j => ((E.symm (key,spare)) j).1.2)).1 = keyWord key := by
    funext j
    exact congrArg Prod.snd (nativeSourceComputationKeyTableRegroup_inverseAxisReply mode key spare j.val)
  have h := nativeSourceComputationKeyTableRegroup_markedAverage mode T word (fun key (_ : Spare) => read key)
  refine h.trans (congrArg (((2 : ℂ)^T.card) • ·) (congrArg (((Fintype.card (J → Key) : ℂ)⁻¹) • ·) ?_))
  refine Finset.sum_congr rfl fun key _ => ?_
  let v := if keyWord key = word then read key else 0
  have hCard : (Fintype.card Spare : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card Spare : ℂ)⁻¹ • ∑ spare : Spare, (if
    (F (fun j => (E.symm (key,spare) j).1.2)).1 = word then read key else 0) = v
  calc
    _ = (Fintype.card Spare : ℂ)⁻¹ • ∑ _ : Spare, v := by
      apply congrArg (((Fintype.card Spare : ℂ)⁻¹) • ·)
      refine Finset.sum_congr rfl fun spare _ => ?_
      exact congrArg (fun w => if w = word then read key else 0) (hWord key spare)
    _ = v := by
      rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hCard,one_smul]

/-- The average reference depending only on original first axes is
identical before and after forming the complete long key table. The
independent free replies and pad components contribute unit mass. -/
theorem nativeSourceComputationKeyTableRegroup_axisAverage {J : Type} [Fintype J] [DecidableEq J]
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (mode : J → Bool) (read : (J → Axis) → Y) :
    let axis (j : J) (bits : Qubits 2) :=
      (if mode j then RSPComputationMode.computational else .equatorial).axis (bitsEquivFin 2 bits)
    (Fintype.card (J → Key) : ℂ)⁻¹ • ∑ key : J → Key,
      read (fun j => (nativeSourceComputationKeyAxisReply (mode j) (key j)).1) =
    (Fintype.card (J → Qubits 2) : ℂ)⁻¹ • ∑ ticket : J → Qubits 2, read (fun j => axis j (ticket j)) := by
  intro axis
  let marked : Finset J := ∅
  let word : ↥marked → Bool := fun _ => false
  let A := {j : J // j ∉ marked} → Bool
  let Pad := J → Qubits 4
  let E := nativeSourceComputationKeyTableRegroup mode
  let ticket (x : J → Qubits 2) (a : A) (p : Pad) : J → SourcePadTicket :=
    fun j => ((x j,nativeSourceComputationMarkedAnswers marked word a j),p j)
  let value (key : J → Key) := read (fun j => (nativeSourceComputationKeyAxisReply (mode j) (key j)).1)
  have hGuard (key : J → Key) : (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) =
      word := by
    funext j
    exact False.elim (Finset.notMem_empty _ j.property)
  have h := nativeSourceComputationKeyTableRegroup_markedKeyAverage mode marked word value
  change (Fintype.card (J → Qubits 2) : ℂ)⁻¹ • ∑ x : J → Qubits 2,
    (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card Pad : ℂ)⁻¹ • ∑ p : Pad, value (E (ticket x a p)).1 =
      (2 : ℂ)^marked.card • ((Fintype.card (J → Key) : ℂ)⁻¹ • ∑ key : J → Key,
        if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word then
          value key else 0) at h
  simp only [hGuard,if_true,marked,Finset.card_empty,pow_zero,one_smul] at h
  have hValue (x : J → Qubits 2) (a : A) (p : Pad) : value (E (ticket x a p)).1 = read (fun j => axis j (x j)) := by
    apply congrArg read
    funext j
    exact congrArg Prod.fst (nativeSourceComputationKeyRegroup_axisReply (mode j) (ticket x a p j))
  rw [← h]
  apply congrArg (((Fintype.card (J → Qubits 2) : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPad : (Fintype.card Pad : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hValue,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ hPad,inv_mul_cancel₀ hA,one_smul]

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
