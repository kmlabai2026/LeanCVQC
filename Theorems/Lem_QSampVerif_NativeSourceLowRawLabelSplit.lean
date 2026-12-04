import Theorems.Lem_QSampVerif_NativeSourceLowActiveRaw
import Theorems.Lem_QSampVerif_NativeSourcePristineLabelSum

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- The pristine low-source choice supplies one independent nine-bit
label. At a designated mark the actual reconstructed record stays fixed. -/
abbrev NativeSourceLowFreshLabel : Option SourceDefectFamily → Type
  | none => Qubits 9
  | some _ => PUnit

noncomputable instance nativeSourceLowFreshLabelFintype : (family : Option SourceDefectFamily) → Fintype (NativeSourceLowFreshLabel family)
  | none => inferInstanceAs (Fintype (Qubits 9))
  | some _ => inferInstanceAs (Fintype PUnit)

abbrev NativeSourceLowKeptBackgroundRaw {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (reference : Question 9) : Option SourceDefectFamily → Type
  | none => SourceRecord S κ L first × Qubits next.outW.length
  | some _ => ↥(nativeSourceQuestionSupport S κ L first reference) × Qubits next.outW.length

noncomputable instance nativeSourceLowKeptBackgroundRawFintype {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (reference : Question 9) :
    (family : Option SourceDefectFamily) → Fintype (NativeSourceLowKeptBackgroundRaw S κ L first next reference family)
  | none => inferInstanceAs (Fintype (SourceRecord S κ L first × Qubits next.outW.length))
  | some _ => inferInstanceAs (Fintype (↥(nativeSourceQuestionSupport S κ L first reference) × Qubits next.outW.length))

/-- Split the actual retained ideal label from the original encrypted
first record and literal second reply. All marked private labels stay
with the original physical marked packet. -/
def nativeSourceLowActiveKeptRaw_labelSplit {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (reference : Question 9) : (family : Option SourceDefectFamily) →
    NativeSourceLowActiveKeptRaw S κ L first next reference family ≃
      NativeSourceLowKeptBackgroundRaw S κ L first next reference family × NativeSourceLowFreshLabel family
  | none => Equiv.prodComm _ _
  | some _ => (Equiv.prodPUnit _).symm

abbrev NativeSourceLowWindowBackgroundRaw (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (reference : Question 9) (window : List ℕ)
    (family : Option SourceDefectFamily) :=
  NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P k j false) (nativeOriginalSourceStep P k j true)) window ×
      NativeSourceLowKeptBackgroundRaw S κ L first next reference family

/-- Every unretained original raw reply in the before-window also stays
with the fixed physical history when fresh pristine labels vary. -/
def nativeSourceLowActiveWindowRaw_labelSplit (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth P.n k)) (reference : Question 9) (window : List ℕ)
    (family : Option SourceDefectFamily) :
    NativeSourceLowActiveWindowRaw P S κ L k first next reference window family ≃
      NativeSourceLowWindowBackgroundRaw P S κ L k first next reference window family × NativeSourceLowFreshLabel family :=
  ((Equiv.refl _).prodCongr (nativeSourceLowActiveKeptRaw_labelSplit S κ L first next reference family)).trans
    (Equiv.prodAssoc _ _ _).symm

private def sourceLabelPiSplit {A : Type*} (B C : A → Type*) :
    (∀ i, B i × C i) ≃ (∀ i, B i) × (∀ i, C i) where
  toFun f := (fun i => (f i).1,fun i => (f i).2)
  invFun f i := (f.1 i,f.2 i)
  left_inv f := by funext i; exact Prod.eta _
  right_inv f := rfl

/-- The full chronological retained raw tape is a product of fixed
physical response histories and independent fresh pristine labels. -/
def nativeSourceLowWindowLabelsSplit (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (reference : Question 9) (family : Fin windows.before.length → Option SourceDefectFamily) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    (∀ i : Fin N, NativeSourceLowActiveWindowRaw P S κ L i.val (first i.val) (next i.val) reference
        (windows.before.get i).1 (family i)) ≃
      (∀ i : Fin N, NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val) reference
        (windows.before.get i).1 (family i)) × (∀ i : Fin N, NativeSourceLowFreshLabel (family i)) :=
  (Equiv.piCongrRight fun i => nativeSourceLowActiveWindowRaw_labelSplit P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (family i)).trans (sourceLabelPiSplit _ _)

theorem nativeSourceLowWindowLabels_sum {Y : Type*} [AddCommMonoid Y] (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (reference : Question 9) (family : Fin windows.before.length → Option SourceDefectFamily)
    (value : (∀ i : Fin windows.before.length, NativeSourceLowActiveWindowRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      reference (windows.before.get i).1 (family i)) → Y) :
    let N := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let R (i : Fin N) := NativeSourceLowWindowBackgroundRaw P S κ L i.val (first i.val) (next i.val) reference
      (windows.before.get i).1 (family i)
    (∑ raw, value raw) = ∑ fixed : ∀ i, R i, ∑ label : ∀ i, NativeSourceLowFreshLabel (family i),
      value ((nativeSourceLowWindowLabelsSplit P S κ L windows reference family).symm (fixed,label)) := by
  intro N first next R
  let e := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
  rw [← Equiv.sum_comp e.symm value,Fintype.sum_prod_type]

private def sourceLabelNoneEquiv {family : Option SourceDefectFamily} (h : ¬ family.isSome = true) :
    NativeSourceLowFreshLabel family ≃ Qubits 9 := by
  cases family with
  | none => exact Equiv.refl _
  | some f => exact False.elim (h rfl)

private def sourceLabelSomeEquiv {family : Option SourceDefectFamily} (h : family.isSome = true) :
    NativeSourceLowFreshLabel family ≃ PUnit := by
  cases family with
  | none => exact Bool.noConfusion h
  | some f => exact Equiv.refl _

private def sourceLabelPiPUnit (A : Type*) : (A → (PUnit : Type)) ≃ (PUnit : Type) where
  toFun _ := PUnit.unit
  invFun _ _ := PUnit.unit
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The fresh coordinates of the original active raw tape are exactly
one private label at each pristine graph site. Every designated mark
has the one-point auxiliary chart used by the original raw split. -/
noncomputable def nativeSourceLowFreshLabelsPristine {r : ℕ} [NeZero r] (marks : Finset (RSPTagVertex r))
    (family : Fin (r*r) → Option SourceDefectFamily)
    (hMarks : ∀ i, (family i).isSome = true ↔ (rspTagVertexOrder r).symm i ∈ marks) :
    (∀ i, NativeSourceLowFreshLabel (family i)) ≃ (NativeSourcePristineSite r marks → Qubits 9) :=
  let cmp := rspTagVertexOrder r
  let choose (i : Fin (r*r)) := ¬ (family i).isSome = true
  let e : {i : Fin (r*r) // choose i} ≃ NativeSourcePristineSite r marks :=
    { toFun := fun i => ⟨cmp.symm i.val,fun h => i.property ((hMarks i.val).mpr h)⟩
      invFun := fun v => ⟨cmp v.val,fun h => v.property (by simpa only [cmp,Equiv.symm_apply_apply] using (hMarks (cmp v.val)).mp h)⟩
      left_inv := fun i => Subtype.ext (cmp.apply_symm_apply i.val)
      right_inv := fun v => Subtype.ext (cmp.symm_apply_apply v.val) }
  let parts := Equiv.piEquivPiSubtypeProd choose (fun i => NativeSourceLowFreshLabel (family i))
  let fresh := (Equiv.piCongrRight fun i : {i // choose i} => sourceLabelNoneEquiv i.property).trans
    (Equiv.piCongrLeft (fun _ => Qubits 9) e)
  let solid := (Equiv.piCongrRight fun i : {i // ¬ choose i} => sourceLabelSomeEquiv (not_not.mp i.property)).trans
    (sourceLabelPiPUnit _)
  (parts.trans (fresh.prodCongr solid)).trans (Equiv.prodPUnit _)

end QSampVerif.HNTest.NativeLabel
