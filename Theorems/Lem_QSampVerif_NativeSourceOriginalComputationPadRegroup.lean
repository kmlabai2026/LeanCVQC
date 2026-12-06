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

/-- The real original early/late private computation coordinates
give the exact joint uniform initial long key book, with the original
spare coordinates carried independently until the callback uses them. -/
theorem nativeSourceComputationKeyTableRegroup_average {J : Type} [Fintype J]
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
def nativeSourceComputationMarkedAnswers {J : Type*} (T : Finset J)
    (word : ↥T → Bool) (free : {j : J // j ∉ T} → Bool) : J → Bool :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => Bool)).symm (word,free)

/-- Completing prescribed marked replies inside the original first
answer law contributes one factor of two per fixed reply. -/
theorem nativeSourceComputation_markedAnswers_average {J Y : Type*} [Fintype J] [AddCommMonoid Y] [Module ℂ Y]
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

/-- Push the prescribed original marked first replies through the
uniform long-key regrouping. The exact indicator on the inverse
key coordinates is available to both rectangular arms. -/
theorem nativeSourceComputationKeyTableRegroup_markedAverage {J : Type} {Y : Type*} [Fintype J] [AddCommMonoid Y] [Module ℂ Y]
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


end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
