import Theorems.Lem_QSampVerif_NativeSourceLowKeptEnumeration
import Theorems.Lem_QSampVerif_NativeSourceLowActiveRaw

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

attribute [local irreducible] nativeSourcePublicTransform nativeRetainedSecondTransform nativeCompleteSourceCall
  nativeSourceIdealFixedRawCall NativeSourceFixedIdealCall.original nativeSourceMarkedSidePacketKraus

private theorem nativeSourceKeptOption_eq {A Y : Type*} (left right : Option A → Y)
    (hNone : left none = right none) (hSome : ∀ a, left (some a) = right (some a)) (option : Option A) :
    left option = right option := by
  cases option with
  | none => exact hNone
  | some a => exact hSome a

private theorem nativeSourceLowKeptEnumerated_ideal {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose ideal : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (hCanonical : (ideal k history) = { choose k history with ideal := true })
    (hIdeal : (ideal k history).ideal = true) :
    nativeRetainedSecondTransform (n := n) k (next k) (choose k history).anchor
      (nativeSourcePublicTransform (n := n) S κ L first next ideal k
        (Finsupp.single history (before * ρ * beforeᴴ))) =
      nativeSourceLowKeptEnumerated (n := n) S κ L k (first k) (next k) (choose k history) right history before ρ none := by
  let c := choose k history
  let C := nativeSourcePublicTransform (n := n) S κ L first next ideal k
    (Finsupp.single history (before * ρ * beforeᴴ))
  let anchor (a : Fin 9) := nativeRetainedSecondTransform (n := n) k (next k) a C
  let emit (x : NativeSourceChoice) (p : Qubits 9 × SourceRecord S κ L (first k) × Qubits (next k).outW.length) :
        NativeSourcePublicState n (k+1) :=
    let q := nativeSourceLowKeptBranch S κ L (first k) (next k) x x.anchor none right history before (.inl p)
    Finsupp.single q.record (q.density none ρ)
  let sum (x : NativeSourceChoice) := ∑ p, emit x p
  have hChoiceAnchor : (ideal k history).anchor = ({c with ideal := true} : NativeSourceChoice).anchor :=
    congrArg NativeSourceChoice.anchor hCanonical
  have hAnchor : anchor (ideal k history).anchor = anchor c.anchor :=
    congrArg anchor hChoiceAnchor
  have hSum : sum (ideal k history) = sum {c with ideal := true} := congrArg sum hCanonical
  have hRaw : anchor (ideal k history).anchor = sum (ideal k history) :=
    nativeSourceLowKeptNone_density (n := n) S κ L k first next ideal right history hIdeal before ρ
  have hFinal : nativeSourceLowKeptEnumerated (n := n) S κ L k (first k) (next k) c right history before ρ none =
       sum {c with ideal := true} :=
    nativeSourceLowKeptEnumerated_none (n := n) S κ L k (first k) (next k) c right history before ρ
  exact hAnchor.symm.trans (hRaw.trans (hSum.trans hFinal.symm))

private theorem nativeSourceLowKeptEnumerated_density_none {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLowKeptOriginal (n := n) S κ L k first next choose right history before ρ none =
      nativeSourceLowKeptEnumerated (n := n) S κ L k (first k) (next k) (choose k history) right history before ρ none := by
  have h := nativeSourceLowKeptOriginal_none (n := n) S κ L k first next choose right history before ρ
  have hh := nativeSourceLowKeptEnumerated_ideal (n := n) S κ L k first next choose
    (fun j h => {choose j h with ideal := true}) right history before ρ rfl rfl
  exact h.trans hh

private theorem nativeSourceLowKeptEnumerated_density_some {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord) (f : SourceDefectFamily)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLowKeptOriginal (n := n) S κ L k first next choose right history before ρ (some f) =
      nativeSourceLowKeptEnumerated (n := n) S κ L k (first k) (next k) (choose k history) right history before ρ (some f) := by
  let c := choose k history
  have hOriginal := nativeSourceLowKeptOriginal_some (n := n) S κ L k first next choose right history before ρ f
  have hEnumerated := nativeSourceLowKeptEnumerated_some (n := n) S κ L k (first k) (next k) c right history before ρ f
  have hRaw := nativeSourceLowKeptSome_density (n := n) S κ L k first next choose f right history before ρ
  exact hOriginal.trans (hRaw.trans hEnumerated.symm)

private theorem nativeSourceLowKeptEnumerated_density {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (family : Option SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLowKeptOriginal (n := n) S κ L k first next choose right history before ρ family =
      nativeSourceLowKeptEnumerated (n := n) S κ L k (first k) (next k) (choose k history) right history before ρ family := by
  exact nativeSourceKeptOption_eq (nativeSourceLowKeptOriginal (n := n) S κ L k first next choose right history before ρ)
    (nativeSourceLowKeptEnumerated (n := n) S κ L k (first k) (next k) (choose k history) right history before ρ)
    (nativeSourceLowKeptEnumerated_density_none (n := n) S κ L k first next choose right history before ρ)
    (fun f => nativeSourceLowKeptEnumerated_density_some (n := n) S κ L k first next choose right history f before ρ) family

private theorem nativeSourceLowKeptEnumerated_raw {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (family : Option SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLowKeptEnumerated (n := n) S κ L k first next c right history before ρ family =
      ∑ raw : NativeSourceLowActiveKeptRaw S κ L first next c.reference family,
        let q := nativeSourceLowKeptBranch S κ L first next c c.anchor family right history before
          (nativeSourceLowActiveKeptRaw_toRaw family raw)
        Finsupp.single q.record (q.density family ρ) := by
  cases family with
  | none =>
    rw [nativeSourceLowKeptEnumerated_none]
    simp only [nativeSourceLowActiveKeptRaw_toRaw]
    apply Finset.sum_congr rfl
    rintro ⟨v,r,second⟩ _
    exact (nativeSourceLowKeptIdeal_emit S κ L first next {c with ideal := true} right history before ρ v r second).trans
      (nativeSourceLowKeptIdeal_emit S κ L first next c right history before ρ v r second).symm
  | some f => rw [nativeSourceLowKeptEnumerated_some]; rfl

/-- Expand one actual retained source window into the exact physical
low-order branches used in the relative orientation calculation. -/
theorem nativeSourceLowKeptBranch_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (family : Option SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let c := choose k history
    let mode := family.elim (.inl true) Sum.inr
    nativeRetainedSecondTransform (n := P.n) k (next k) c.anchor
        (nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first next choose right k mode
          (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ raw : NativeSourceLowActiveKeptRaw S κ L (first k) (next k) c.reference family,
        let q := nativeSourceLowKeptBranch S κ L (first k) (next k) c c.anchor family right history before
          (nativeSourceLowActiveKeptRaw_toRaw family raw)
        Finsupp.single q.record (q.density family ρ) := by
  intro c mode
  exact (nativeSourceLowKeptEnumerated_density (n := P.n) S κ L k first next choose family right history before ρ).trans
    (nativeSourceLowKeptEnumerated_raw (n := P.n) S κ L k (first k) (next k) c family right history before ρ)

theorem nativeSourceLowKeptBranch_density_chart (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (family : Option SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ)
    (anchor : Fin 9) (reference : Question 9)
    (hAnchor : (choose k history).anchor = anchor) (hReference : (choose k history).reference = reference) :
    let c := choose k history
    let mode := family.elim (.inl true) Sum.inr
    nativeRetainedSecondTransform (n := P.n) k (next k) anchor
        (nativeSourceMarkedSideRetainedDensity (n := P.n) S κ L first next choose right k mode
          (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ raw : NativeSourceLowActiveKeptRaw S κ L (first k) (next k) reference family,
        let x := (show NativeSourceLowActiveKeptRaw S κ L (first k) (next k) c.reference family from hReference.symm ▸ raw)
        let q := nativeSourceLowKeptBranch S κ L (first k) (next k) c anchor family right history before
          (nativeSourceLowActiveKeptRaw_toRaw family x)
        Finsupp.single q.record (q.density family ρ) := by
  subst anchor reference
  exact nativeSourceLowKeptBranch_density P S κ L k first next choose family right history before ρ

end QSampVerif.HNTest.NativeLabel
