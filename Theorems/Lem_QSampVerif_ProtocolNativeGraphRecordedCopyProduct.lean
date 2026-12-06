import Theorems.Lem_QSampVerif_NativeMBQCOriginalRankedGraphRecord
import Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalRecordedProduct
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceFourierStart

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12500

namespace QSampVerif.MBQCOriginalRankedGraphRecord

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev I (p : List MBQCCopyPlan) := Fin p.length
private abbrev Rows (p : List MBQCCopyPlan) := Σ i : I p, Fin p[i].shape.rows
private abbrev Vertices (p : List MBQCCopyPlan) := Σ i : I p, MBQCOriginalRosterVertex p 0 i
private abbrev Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- One copy's original decoded graph record, with an idle singleton at
clocks owned by other copies. -/
abbrev CopyRecord (r : MBQCOriginalRankedGraphRecord P p S cap start) (i : I p) :=
  MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord (mbqcOriginalGraphRecordOwner p) r.width j i) 0 r.count

/-- Original private graph records are independently indexed by their
physical copy, with the chronological native replies unchanged. -/
def splitRecord (r : MBQCOriginalRankedGraphRecord P p S cap start) :
    MBQCOriginalDecodedWords r.width 0 r.count ≃ ∀ i, r.CopyRecord i :=
  mbqcOriginalAddressedRecords (mbqcOriginalGraphRecordOwner p) r.width 0 r.count
    (fun j _ hj => ⟨mbqcOriginalEdgeCopy p (by simpa only [Nat.zero_add] using hj),
      mbqcOriginalGraphRecordOwner_of_lt p (by simpa only [Nat.zero_add] using hj)⟩)

/-- The actual local clear product factor, including the private graph
record, terminal gauge and admitted decoded outcomes on its own copy. -/
def copyFactor (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (i : I p) :
    r.CopyRecord i × (Fin p[i].shape.rows → Bool) → ℂ :=
  mbqcOriginalRosterRecordedTerminalFactor p cap (fun i => p[i].choice.mode)
    (fun j => nativePacketProverStep P (start+j)) r.raw r.angle r.label b r.last_ge i (hCols i)
    ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩

/-- Each charged original graph arm is a contraction on every private
copy factor, including its complete record. -/
theorem copyFactor_mass_le (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (i : I p) :
    bornWeight (r.copyFactor hCols b u i) ≤ 1 := by
  have h := mbqcOriginalRosterRecordedTerminalFactor_mass_le p cap (fun i => p[i].choice.mode)
    (fun j => nativePacketProverStep P (start+j)) r.raw r.angle r.label b
    (show 0+r.count ≤ mbqcPlanEdgeRounds p by simp only [Nat.zero_add,count,le_refl])
    r.last_ge i (hCols i) (⟨mbqcOriginalGraphModeInput p i,u.charge i⟩ : MBQCOriginalCopyFactor p 0 i)
  rwa [mbqcOriginalGraphModeInput_weight] at h

/-- A full original private tape has exactly the product of its
recorded copy amplitudes. The gauge acts on the original live clear rows. -/
theorem copyFactor_product (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (η : S → ℂ)
    (hClear : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :
    let out := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d
      (MBQCOriginalCopyChoices.ofFunction b 0 r.count) u
    let decoded := r.splitRecord (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val
    let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
    mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm) =
      (fun x : (Rows p → Bool) × S =>
        (∏ i, r.copyFactor hCols b u i (decoded i,fun a => x.1 ⟨i,a⟩)) * η x.2) := by
  intro out decoded E F
  let t := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d
  let init i : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
  have hTime : 0+r.count ≤ mbqcPlanEdgeRounds p := by simp only [Nat.zero_add,count,le_refl]
  have h := mbqcOriginalRosterTerminalRecordedProduct p cap (fun i => p[i].choice.mode)
    (fun j => nativePacketProverStep P (start+j)) r.raw r.angle r.label b hTime r.last_ge hCols u init η
    hClear rfl t.val
  dsimp only at h
  rw [if_pos t.property] at h
  have hOut : out = mbqcOriginalDecodedWordsRun r.width r.advance 0 r.count r.masks t.val
      (MBQCOriginalCopyChoices.ofFunction b 0 r.count) u :=
    nativeOriginalCoherentSidePath_eq_decodedWordsRun r.width r.accepts r.advance 0 r.count r.masks d _ u
  rw [hOut]
  exact h

/-- Two actual charged graph arms have the same private terminal factor
on every copy outside their genuine source mark sets. A vanishing local
arm makes the entire paired product vanish. -/
theorem sourceCopyFactor_agrees {K e₁ z₁ e₂ z₂ : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b c : ℕ → Bool) (fit : mbqcPlanVertices p ≤ K)
    (marksL marksR : Finset (Fin K))
    (eqL : Fin e₁ ↪ Vertices p) (cpL : Fin z₁ ↪ Vertices p)
    (eqR : Fin e₂ ↪ Vertices p) (cpR : Fin z₂ ↪ Vertices p)
    (heL : ∀ j, let a := eqL j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksL)
    (hcL : ∀ j, let a := cpL j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksL)
    (heR : ∀ j, let a := eqR j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksR)
    (hcR : ∀ j, let a := cpR j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksR)
    (X : Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (Y : Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ν : Label e₁ z₁) (ω : Label e₂ z₂) (ψ φ : MBQCOriginalRosterBasis p S 0 → ℂ) :
    let u := mbqcOriginalRosterSourceFourierSide eqL cpL X ψ ν
    let v := mbqcOriginalRosterSourceFourierSide eqR cpR Y φ ω
    (∀ i, r.copyFactor hCols b u i ≠ 0) → (∀ i, r.copyFactor hCols c v i ≠ 0) →
    ∀ i ∉ mbqcTouchedCopies p marksL ∪ mbqcTouchedCopies p marksR,
      r.copyFactor hCols b u i = r.copyFactor hCols c v i := by
  intro u v hL hR
  let a i : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
  let w i : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,v.charge i⟩
  have hInitial i (hi : i ∉ mbqcTouchedCopies p marksL ∪ mbqcTouchedCopies p marksR) :
      (a i).clear = (w i).clear ∧ (a i).charge = 0 ∧ (w i).charge = 0 :=
    ⟨rfl,mbqcOriginalRosterSourceCharge_zero_of_defects fit marksL eqL cpL ν heL hcL i
      (fun h => hi (Finset.mem_union_left _ h)),
      mbqcOriginalRosterSourceCharge_zero_of_defects fit marksR eqR cpR ω heR hcR i
        (fun h => hi (Finset.mem_union_right _ h))⟩
  exact mbqcOriginalRosterRecordedTerminalFactor_clean_agrees p cap (fun i => p[i].choice.mode)
    (fun j => nativePacketProverStep P (start+j)) r.raw r.angle r.label b c
    (show 0+r.count ≤ mbqcPlanEdgeRounds p by simp only [Nat.zero_add,count,le_refl]) r.last_ge hCols
    (mbqcTouchedCopies p marksL) (mbqcTouchedCopies p marksR) a w hInitial hL hR

end

end QSampVerif.MBQCOriginalRankedGraphRecord
