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

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
