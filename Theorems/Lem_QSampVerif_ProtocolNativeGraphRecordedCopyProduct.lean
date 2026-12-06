import Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedGauged
import Theorems.Lem_QSampVerif_NativeMBQCOriginalFrameSupport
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

/-- The physical ciphertext and final character for a fixed frame
depend on the public row alone. Every private decoded graph record
has this same ciphertext and character. -/
theorem out_cipher_charge (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :
    (r.out u d).cipher = (r.fixed u).cipher ∧ (r.out u d).charge = (r.fixed u).charge := by
  have hOut := nativeOriginalCoherentSidePath_eq_decodedWordsRun r.width r.accepts r.advance 0 r.count
    r.masks d r.frames u
  have hFixed := mbqcOriginalRosterDecodedWords_cipherFrame p cap (fun i => p[i].choice.mode)
    (fun j => nativePacketProverStep P (start+j)) r.raw r.angle 0 r.count
    (show 0+r.count ≤ mbqcPlanEdgeRounds p by simp only [Nat.zero_add,count,le_refl]) u u rfl rfl r.masks
    (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val
    (MBQCOriginalCopyChoices.ofFunction (fun j => (0 : NativeMeasuredWord (r.width j))) 0 r.count) r.frames
  change r.out u d = _ at hOut
  rw [hOut]
  exact hFixed

private abbrev CopyRows (p : List MBQCCopyPlan) (i : I p) := Fin p[i].shape.rows → Bool

/-- A private decoded row determines the recorded axes of each
original copy. -/
def decodedCopies (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) : ∀ i, r.CopyRecord i :=
  r.splitRecord (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val

/-- The terminal gauged clear product on that same decoded row. -/
def decodedClear (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (η : S → ℂ)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) (x : (Rows p → Bool) × S) : ℂ :=
  (∏ i, r.copyFactor hCols b u i (r.decodedCopies d i,fun j => x.1 ⟨i,j⟩)) * η x.2

/-- At a single admitted decoded row, both arms give the exact
recorded local products on their common selected-pad reader. -/
theorem selectedPairAt_copyFactors {A : Type*} [Fintype A]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : I p, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (l b : ℕ → Bool) (η ξ : S → ℂ)
    (hLeft : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (hRight : v.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) ξ)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ) (pad : A → ZMod 2 × ZMod 2)
    (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :
    let s := {r with frame := l}
    let t := {r with frame := b}
    let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
    let G := r.matrix hCols (s.fixed u)
    let H := r.matrix hCols (t.fixed v)
    let f := F (s.fixed u).charge
    let g := F (t.fixed v).charge
    let left := s.out u d
    let right := t.out v d
    mbqcOriginalTerminalSelectedCoherentAt selected r.correction pad aux (r.matrix hCols left) (r.matrix hCols right)
      (left.clear ∘ E.symm) (right.clear ∘ E.symm) (F left.charge) (F right.charge) =
    mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli pad aux)
      (mbqcOriginalTerminalSelectedOperator selected r.correction G f)
      (mbqcOriginalTerminalSelectedOperator selected r.correction H g)
      (r.decodedClear hCols l u η d) (r.decodedClear hCols b v ξ d) := by
  intro s t E F G H f g left right
  rw [mbqcOriginalTerminalSelectedCoherentAt_gauged]
  have hA : left.cipher = (s.fixed u).cipher ∧ left.charge = (s.fixed u).charge := s.out_cipher_charge u d
  have hB : right.cipher = (t.fixed v).cipher ∧ right.charge = (t.fixed v).charge := t.out_cipher_charge v d
  have hG : r.matrix hCols left = G := by unfold G matrix; rw [hA.1]
  have hH : r.matrix hCols right = H := by unfold H matrix; rw [hB.1]
  have hLeftClear : mbqcOriginalTerminalCharacterGauge (F left.charge) *ᵥ (left.clear ∘ E.symm) =
      r.decodedClear hCols l u η d := r.copyFactor_product hCols l u η hLeft d
  have hRightClear : mbqcOriginalTerminalCharacterGauge (F right.charge) *ᵥ (right.clear ∘ E.symm) =
      r.decodedClear hCols b v ξ d := r.copyFactor_product hCols b v ξ hRight d
  rw [hLeftClear,hRightClear,hG,hH,congrArg F hA.2,congrArg F hB.2]


/-- The exact selected output uses the canonical private copy factors
and one private-record-independent rectangular ciphertext operator on
each arm. The same completed private records are traced in both arms. -/
theorem selectedPairedOutput_copyFactors {A O : Type*} [Fintype A]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : I p, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (l b : ℕ → Bool) (η ξ : S → ℂ)
    (hLeft : u.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) η)
    (hRight : v.clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput p) ξ)
    (selected : A ↪ Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let s := {r with frame := l}
    let t := {r with frame := b}
    let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
    let G := r.matrix hCols (s.fixed u)
    let H := r.matrix hCols (t.fixed v)
    let f := F (s.fixed u).charge
    let g := F (t.fixed v).charge
    let left := r.copyFactor hCols l u
    let right := r.copyFactor hCols b v
    let clear (a : ∀ i, r.CopyRecord i × CopyRows p i → ℂ) (c : S → ℂ)
        (decoded : ∀ i, r.CopyRecord i) (x : (Rows p → Bool) × S) :=
      (∏ i, a i (decoded i,fun j => x.1 ⟨i,j⟩)) * c x.2
    r.selectedPairedOutput hCols u v s.frames t.frames selected aux observe =
      (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ pad : A → ZMod 2 × ZMod 2,
        ∑ decoded : ∀ i, r.CopyRecord i,
          observe pad (mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli pad aux)
            (mbqcOriginalTerminalSelectedOperator selected r.correction G f)
            (mbqcOriginalTerminalSelectedOperator selected r.correction H g)
            (clear left η decoded) (clear right ξ decoded)) := by
  intro s t F G H f g left right clear
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let w (pad : A → ZMod 2 × ZMod 2) (d : ∀ i, r.CopyRecord i) :=
    observe pad (mbqcOriginalTerminalSelectedGauged selected (mbqcOriginalTerminalBankPauli pad aux)
      (mbqcOriginalTerminalSelectedOperator selected r.correction G f)
      (mbqcOriginalTerminalSelectedOperator selected r.correction H g) (clear left η d) (clear right ξ d))
  let sub (d : NativeFramedOutcomes r.width r.accepts 0 r.count) := mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d
  have hRow (pad : A → ZMod 2 × ZMod 2) (d : NativeFramedOutcomes r.width r.accepts 0 r.count) :
      observe pad (mbqcOriginalTerminalSelectedCoherentAt selected r.correction pad aux
        (r.matrix hCols (s.out u d)) (r.matrix hCols (t.out v d)) ((s.out u d).clear ∘ E.symm)
        ((t.out v d).clear ∘ E.symm) (F (s.out u d).charge) (F (t.out v d).charge)) =
      w pad (r.splitRecord (sub d).val) :=
    congrArg (observe pad) (r.selectedPairAt_copyFactors hCols u v l b η ξ hLeft hRight selected aux pad d)
  have hRejected (pad : A → ZMod 2 × ZMod 2) (d : MBQCOriginalDecodedWords r.width 0 r.count)
      (hNo : ¬ mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count d) : w pad (r.splitRecord d) = 0 := by
    let init i : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
    have hTime : 0+r.count ≤ mbqcPlanEdgeRounds p := by simp only [Nat.zero_add,count,le_refl]
    have h := mbqcOriginalRosterTerminalRecordedProduct p cap (fun i => p[i].choice.mode)
      (fun j => nativePacketProverStep P (start+j)) r.raw r.angle r.label l hTime r.last_ge hCols u init η hLeft rfl d
    dsimp only at h
    rw [if_neg hNo] at h
    change 0 = clear left η (r.splitRecord d) at h
    unfold w
    rw [← h,mbqcOriginalTerminalSelectedGauged_zero_left,map_zero]
  calc
    _ = (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ pad : A → ZMod 2 × ZMod 2,
        ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count, w pad (r.splitRecord (sub d).val) := by
      unfold selectedPairedOutput
      simp only [← Finset.smul_sum]
      rw [Finset.sum_comm]
      refine congrArg (_ • ·) (Finset.sum_congr rfl fun pad _ => ?_)
      exact Finset.sum_congr rfl fun d _ => hRow pad d
    _ = _ := by
      refine congrArg (_ • ·) (Finset.sum_congr rfl fun pad _ => ?_)
      change (∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
        (w pad ∘ r.splitRecord) (mbqcOriginalStrictRecordEquiv r.width r.accepts 0 r.count d).val) =
        ∑ d : ∀ i, r.CopyRecord i, w pad d
      rw [mbqcOriginalStrictRecord_sum r.width r.accepts 0 r.count (w pad ∘ r.splitRecord)]
      have hNo (d : MBQCOriginalDecodedWords r.width 0 r.count) :
          (if mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count d then (w pad ∘ r.splitRecord) d else 0) =
            (w pad ∘ r.splitRecord) d := by
        by_cases hPass : mbqcOriginalDecodedWordsPass r.width r.accepts 0 r.count d
        · exact if_pos hPass
        · exact (if_neg hPass).trans (hRejected pad d hPass).symm
      simp only [hNo]
      exact r.splitRecord.sum_comp (w pad)


/-- On the literal supported frame chart, every source-untouched copy
enters the two arms with the same local private record vector. -/
theorem sourceCopyFactor_agrees_of_supportedFrames {K e₁ z₁ e₂ z₂ : ℕ}
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b c : ℕ → Bool) (fit : mbqcPlanVertices p ≤ K)
    (marksL marksR : Finset (Fin K))
    (eqL : Fin e₁ ↪ Vertices p) (cpL : Fin z₁ ↪ Vertices p)
    (eqR : Fin e₂ ↪ Vertices p) (cpR : Fin z₂ ↪ Vertices p)
    (heL : ∀ j, let a := eqL j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksL)
    (hcL : ∀ j, let a := cpL j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksL)
    (heR : ∀ j, let a := eqR j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksR)
    (hcR : ∀ j, let a := cpR j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marksR)
    (hBL : ∀ j < r.count, b j = true → j ∈ mbqcOriginalMarkedFrameClocks eqL)
    (hBR : ∀ j < r.count, c j = true → j ∈ mbqcOriginalMarkedFrameClocks eqR)
    (X : Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (Y : Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ν : Label e₁ z₁) (ω : Label e₂ z₂) (ψ φ : MBQCOriginalRosterBasis p S 0 → ℂ) :
    let u := mbqcOriginalRosterSourceFourierSide eqL cpL X ψ ν
    let v := mbqcOriginalRosterSourceFourierSide eqR cpR Y φ ω
    ∀ i ∉ mbqcTouchedCopies p marksL ∪ mbqcTouchedCopies p marksR,
      r.copyFactor hCols b u i = r.copyFactor hCols c v i := by
  intro u v
  let a i : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,u.charge i⟩
  let w i : MBQCOriginalCopyFactor p 0 i := ⟨mbqcOriginalGraphModeInput p i,v.charge i⟩
  have hInitial i (hi : i ∉ mbqcTouchedCopies p marksL ∪ mbqcTouchedCopies p marksR) : a i = w i := by
    have hL := mbqcOriginalRosterSourceCharge_zero_of_defects fit marksL eqL cpL ν heL hcL i
      (fun h => hi (Finset.mem_union_left _ h))
    have hR := mbqcOriginalRosterSourceCharge_zero_of_defects fit marksR eqR cpR ω heR hcR i
      (fun h => hi (Finset.mem_union_right _ h))
    exact congrArg (MBQCOriginalCopyFactor.mk (mbqcOriginalGraphModeInput p i)) (hL.trans hR.symm)
  have hAway {e : ℕ} (E : Fin e ↪ Vertices p) (marks : Finset (Fin K))
      (hE : ∀ j, let a := E j; mbqcCopySourceSlot p fit a.1 a.2.val.1 a.2.val.2 ∈ marks)
      (i : I p) (hi : i ∉ mbqcTouchedCopies p marks) (j : ℕ)
      (hOwner : mbqcOriginalGraphRecordOwner p j = some i) : j ∉ mbqcOriginalMarkedFrameClocks E := by
    intro hj
    obtain ⟨ht,k,hK⟩ := mbqcOriginalMarkedFrameClock_copy E hj
    have hI := Option.some.inj ((mbqcOriginalGraphRecordOwner_of_lt p ht).symm.trans hOwner)
    rcases hv : E k with ⟨copy,site⟩
    rw [hv] at hK
    have eq : copy = i := hK.symm.trans hI
    have hMem := hE k
    dsimp only at hMem
    rw [hv] at hMem
    subst copy
    exact mbqcTouchedCopies_unaffected p marks i hi site.val.1.val site.val.2.val site.val.1.isLt site.val.2.isLt
      _ rfl hMem
  have hBits (i : I p) (hi : i ∉ mbqcTouchedCopies p marksL ∪ mbqcTouchedCopies p marksR)
      (j : ℕ) (_ : 0 ≤ j) (hj : j < 0+r.count) (hOwner : mbqcOriginalGraphRecordOwner p j = some i) : b j = c j := by
    have ht : j < r.count := by simpa only [Nat.zero_add] using hj
    have hb : b j = false := Bool.eq_false_of_not_eq_true (fun h =>
      hAway eqL marksL heL i (fun hk => hi (Finset.mem_union_left _ hk)) j hOwner (hBL j ht h))
    have hc : c j = false := Bool.eq_false_of_not_eq_true (fun h =>
      hAway eqR marksR heR i (fun hk => hi (Finset.mem_union_right _ hk)) j hOwner (hBR j ht h))
    exact hb.trans hc.symm
  exact mbqcOriginalRosterRecordedTerminalFactor_agrees p cap (fun i => p[i].choice.mode)
    (fun j => nativePacketProverStep P (start+j)) r.raw r.angle r.label b c
    (show 0+r.count ≤ mbqcPlanEdgeRounds p by simp only [Nat.zero_add,count,le_refl]) r.last_ge hCols
    (mbqcTouchedCopies p marksL) (mbqcTouchedCopies p marksR) a w hInitial hBits

/-- Basis of a single original copy with its independently retained
decoded graph record and true terminal clear rows. -/
abbrev RecordedCopyBasis (r : MBQCOriginalRankedGraphRecord P p S cap start) (i : I p) :=
  r.CopyRecord i × CopyRows p i

/-- The literal private copy vector used in the copy-wise polarization. -/
def copyVector (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (i : I p) : EuclideanSpace ℂ (r.RecordedCopyBasis i) :=
  WithLp.toLp 2 (r.copyFactor hCols b u i)

theorem copyVector_norm_le (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (hCols : ∀ i : I p, 0 < p[i].shape.columns) (b : ℕ → Bool)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (i : I p) : ‖r.copyVector hCols b u i‖ ≤ 1 := by
  have hSq : ‖r.copyVector hCols b u i‖^2 = bornWeight (r.copyFactor hCols b u i) :=
    PiLp.norm_sq_eq_of_L2 (fun _ : r.RecordedCopyBasis i => ℂ) (r.copyVector hCols b u i)
  have hBound := r.copyFactor_mass_le hCols b u i
  nlinarith [norm_nonneg (r.copyVector hCols b u i)]


/-- The local copy vectors of two equal nonzero products are
proportional, including their literal terminal phases. -/
theorem copyFactor_proportional_of_product {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} (a b : ∀ i, W i → ℂ) (h : ∀ x : ∀ i, W i, (∏ i, a i (x i)) = ∏ i, b i (x i))
    (x : ∀ i, W i) (hx : (∏ i, a i (x i)) ≠ 0) (i : I) :
    ∃ c : ℂ, a i = c • b i := by
  let A : ℂ := ∏ j : {j : I // j ≠ i}, a j.val (x j.val)
  let B : ℂ := ∏ j : {j : I // j ≠ i}, b j.val (x j.val)
  have hA : A ≠ 0 := by
    intro hZero
    apply hx
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    change a i (x i) * A = 0
    rw [hZero,mul_zero]
  refine ⟨B/A,funext fun z => ?_⟩
  have hz := h (Function.update x i z)
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,Fintype.prod_eq_mul_prod_subtype_ne _ i] at hz
  have hA' : (∏ j : {j : I // j ≠ i}, a j.val ((Function.update x i z) j.val)) = A :=
    Finset.prod_congr rfl fun j _ => congrArg (a j.val) (Function.update_of_ne j.property z x)
  have hB' : (∏ j : {j : I // j ≠ i}, b j.val ((Function.update x i z) j.val)) = B :=
    Finset.prod_congr rfl fun j _ => congrArg (b j.val) (Function.update_of_ne j.property z x)
  rw [hA',hB',Function.update_self] at hz
  change a i z = (B/A) * b i z
  calc
    a i z = b i z * B / A := (eq_div_iff hA).2 hz
    _ = (B/A) * b i z := by ring

/-- With the unchanged original spectator, equality of two nonzero
terminal clear products identifies the line of each copied factor. -/
theorem terminalCopyFactor_proportional {S : Type*}
    (a b : ∀ i : I p, CopyRows p i → ℂ) (η : S → ℂ)
    (h : (fun x : (Rows p → Bool) × S => (∏ i, a i (fun j => x.1 ⟨i,j⟩)) * η x.2) =
      fun x => (∏ i, b i (fun j => x.1 ⟨i,j⟩)) * η x.2)
    (hn : (fun x : (Rows p → Bool) × S => (∏ i, a i (fun j => x.1 ⟨i,j⟩)) * η x.2) ≠ 0)
    (i : I p) : ∃ c : ℂ, a i = c • b i := by
  have hPoint : ∃ x : (Rows p → Bool) × S, (∏ i, a i (fun j => x.1 ⟨i,j⟩)) * η x.2 ≠ 0 := by
    by_contra! hZero
    exact hn (funext hZero)
  obtain ⟨⟨x,s⟩,hx⟩ := hPoint
  have hs : η s ≠ 0 := right_ne_zero_of_mul hx
  have ha : (∏ i, a i (fun j => x ⟨i,j⟩)) ≠ 0 := left_ne_zero_of_mul hx
  refine copyFactor_proportional_of_product a b (fun y => ?_) (fun i j => x ⟨i,j⟩) ha i
  have hAt := congrFun h (fun z : Rows p => y z.1 z.2,s)
  exact mul_right_cancel₀ hs hAt



end

end QSampVerif.MBQCOriginalRankedGraphRecord
