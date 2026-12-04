import Theorems.Lem_QSampVerif_NativeSourceLowKeptDensities

set_option autoImplicit false
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable def nativeSourceLowKeptEnumerated {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    Option SourceDefectFamily → NativeSourcePublicState n (k+1)
  | none =>
    let ideal : NativeSourceChoice := { c with ideal := true }
    ∑ p : Qubits 9 × SourceRecord S κ L first × Qubits next.outW.length,
      let q := nativeSourceLowKeptBranch S κ L first next ideal ideal.anchor none right history before (.inl p)
      Finsupp.single q.record (q.density none ρ)
  | some f =>
    ∑ p : ↥(nativeSourceQuestionSupport S κ L first c.reference) × Qubits next.outW.length,
      let q := nativeSourceLowKeptBranch S κ L first next c c.anchor (some f) right history before (.inr p)
      Finsupp.single q.record (q.density (some f) ρ)

theorem nativeSourceLowKeptEnumerated_none {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLowKeptEnumerated (n := n) S κ L k first next c right history before ρ none =
      let ideal : NativeSourceChoice := { c with ideal := true }
      ∑ r : Qubits 9 × SourceRecord S κ L first × Qubits next.outW.length,
        let q := nativeSourceLowKeptBranch S κ L first next ideal ideal.anchor none right history before (.inl r)
        Finsupp.single q.record (q.density none ρ) := rfl

theorem nativeSourceLowKeptEnumerated_some {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (c : NativeSourceChoice)
    (right : Bool) (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) (f : SourceDefectFamily) :
    nativeSourceLowKeptEnumerated (n := n) S κ L k first next c right history before ρ (some f) =
      ∑ r : ↥(nativeSourceQuestionSupport S κ L first c.reference) × Qubits next.outW.length,
        let q := nativeSourceLowKeptBranch S κ L first next c c.anchor (some f) right history before (.inr r)
        Finsupp.single q.record (q.density (some f) ρ) := rfl

noncomputable def nativeSourceLowKeptOriginal {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ)
    (family : Option SourceDefectFamily) : NativeSourcePublicState n (k+1) :=
  nativeRetainedSecondTransform (n := n) k (next k) (choose k history).anchor
    (nativeSourceMarkedSideRetainedDensity (n := n) S κ L first next choose right k (family.elim (.inl true) Sum.inr)
      (Finsupp.single history (before * ρ * beforeᴴ)))

theorem nativeSourceLowKeptOriginal_none {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceLowKeptOriginal (n := n) S κ L k first next choose right history before ρ none =
      nativeRetainedSecondTransform (n := n) k (next k) (choose k history).anchor
        (nativeSourcePublicTransform (n := n) S κ L first next (fun j h => {choose j h with ideal := true}) k
          (Finsupp.single history (before * ρ * beforeᴴ))) := by
  simp only [nativeSourceLowKeptOriginal,Option.elim_none,nativeSourceMarkedSideRetainedDensity]

theorem nativeSourceLowKeptOriginal_some {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (right : Bool)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) (f : SourceDefectFamily) :
    nativeSourceLowKeptOriginal (n := n) S κ L k first next choose right history before ρ (some f) =
      nativeRetainedSecondTransform (n := n) k (next k) (choose k history).anchor
        (nativeSourceMarkedSideFirstDensity (n := n) k S κ L (first k) (next k) (choose k) f right
          (Finsupp.single history (before * ρ * beforeᴴ))) := by
  simp only [nativeSourceLowKeptOriginal,Option.elim_some,nativeSourceMarkedSideRetainedDensity]

end QSampVerif.HNTest.NativeLabel
