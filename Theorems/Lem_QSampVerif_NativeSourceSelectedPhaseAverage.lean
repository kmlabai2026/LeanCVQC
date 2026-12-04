import Theorems.Lem_QSampVerif_NativeSourceSelectedPhasePaths
import Theorems.Lem_QSampVerif_NativeSourceSelectedWordDyad
import Theorems.Lem_QSampVerif_NativeSourceLabelEnsemble
import Theorems.Lem_QSampVerif_NativeSourceOrdinaryLoggedCalls

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] nativeSourceSelectedFirstKet nativeSourceRetainedWordKet nativeMarkedSecondLinear

/-- The literal selected source word carries the original raw first
and reserved second replies in each verifier label sector. -/
noncomputable def nativeSourceSelectedLabelDensity {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (q : Question 9)
    (word : Layered (regularTagWidth m)) (labels : List (Qubits 9))
    (ψ : QState m) : List (Qubits 9) →₀ Matrix (Qubits (regularTagWidth m)) (Qubits (regularTagWidth m)) ℂ :=
  ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
    let φ := nativeMarkedSecondLinear next anchor [] raw (nativeSourceSelectedFirstKet S κ L first next anchor q word r v ψ)
    Finsupp.single (labels++[v]) (Matrix.vecMulVec φ (star φ))

/-- The selected raw branches and their fixed-cipher average use
the same exact matrix in every recorded label sector. -/
theorem nativeSourceSelectedWordBranches_density_eq {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (q : Question 9)
    (word : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    let T := nativeSourceSelectedWordBranches k S κ L first next anchor q word ψ
    T.density Finset.univ next anchor labels = nativeSourceSelectedLabelDensity S κ L first next anchor q word labels ψ := by
  intro T
  ext label x y
  simp only [NativeSourceReservedBranches.density,nativeSourceSelectedLabelDensity,Finsupp.finsetSum_apply,
    Matrix.sum_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [T,nativeSourceSelectedWordBranches]

/-- A selected physical raw outcome contributes exactly its original
key and ciphertext probability times the normalized circuit dyad. -/
theorem nativeSourceSelectedWord_physicalDyad {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (q : Question 9)
    (word : Layered (regularTagWidth m)) (a : RSPAttemptCipherCoins S κ L)
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState m) :
    let φ := nativeMarkedSecondLinear next anchor [] raw
      (nativeSourceSelectedFirstKet S κ L first next anchor q word (a.1,a.2,u) v ψ)
    let θ := nativeSourceRetainedWordKet first next (nativeSourceSelectedMessage S κ L q a) anchor word ψ u v raw
    Matrix.vecMulVec φ (star φ) = nativeSourceCipherWeight S κ L • Matrix.vecMulVec θ (star θ) := by
  intro φ θ
  let c : ℂ := Real.sqrt (nativeSourceCipherWeight S κ L)
  let B := nativeMarkedSecondLinear next anchor [] raw
  let prepare := fun msg => nativeSourceRetainedWordPreparedKet first next msg anchor word ψ u v
  have hFirst : nativeSourceSelectedFirstKet S κ L first next anchor q word (a.1,a.2,u) v ψ =
      c • prepare (nativeSourceSelectedMessage S κ L q a) := by
    have h := nativeSourceSelectedFirstKet_fixedCipher S κ L first next anchor q word (a.1,a.2,u) v ψ
    have hMsg := congrArg (fun msg => c • prepare msg) (nativeSourceSelectedMessage_eq_original S κ L first q a u).symm
    exact h.trans hMsg
  have hPoint (x : Qubits (regularTagWidth m)) : φ x = c * θ x := by
    simp only [φ,hFirst,map_smul,Pi.smul_apply,smul_eq_mul,θ,prepare,nativeSourceRetainedWordKet,
      nativeSourceRetainedWordPreparedKet]
  have hWeight : 0 ≤ nativeSourceCipherWeight S κ L := by unfold nativeSourceCipherWeight; positivity
  have hC : c*c = (nativeSourceCipherWeight S κ L : ℂ) := by
    simp only [c,← Complex.ofReal_mul,Real.mul_self_sqrt hWeight]
  have hStar : star c = c := by simp [c]
  ext x y
  simp only [Matrix.vecMulVec_apply,Pi.star_apply,Matrix.smul_apply,Complex.real_smul, hPoint,star_mul,hStar]
  rw [← hC]
  ring

/-- The selected source label density is exactly one genuine cipher
sample followed by the native fixed-message circuit. -/
theorem nativeSourceSelectedWord_average {m tape : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (q : Question 9)
    (word : Layered (regularTagWidth m)) (labels : List (Qubits 9)) (ψ : QState m)
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall m (regularTagWidth m) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r, (T a).call.ket (e a r) ψ =
      nativeSourceRetainedWordKet first next (nativeSourceSelectedMessage S κ L q a) anchor word ψ r.1 r.2.1 r.2.2) :
    nativeSourceSelectedLabelDensity S κ L first next anchor q word labels ψ =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))) := by
  let A := RSPAttemptCipherCoins S κ L
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let read (r : SourceRecord S κ L first) (v : Qubits 9) (raw : Qubits next.outW.length) :=
    nativeMarkedSecondLinear next anchor [] raw (nativeSourceSelectedFirstKet S κ L first next anchor q word r v ψ)
  let value (r : SourceRecord S κ L first) (v : Qubits 9) (raw : Qubits next.outW.length) :=
    Finsupp.single (labels++[v]) (Matrix.vecMulVec (read r v raw) (star (read r v raw)))
  calc
    _ = ∑ a : A, ∑ r : R, value (a.1,a.2,r.1) r.2.1 r.2.2 := nativeSourceCipherTripleSum S κ L first next value
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      refine (T a).call.publicDensityStep_weighted (e a) (fun prev r => prev ++ [(T a).label ((T a).call.record r)])
        labels ψ (nativeSourceCipherWeight S κ L) (fun r => labels++[r.2.1])
        (fun r => read (a.1,a.2,r.1) r.2.1 r.2.2)
        (fun r => congrArg (fun v => labels++[v]) (hLabel a r).symm) fun r => ?_
      exact (nativeSourceSelectedWord_physicalDyad S κ L first next anchor q word a r.1 r.2.1 r.2.2 ψ).trans
        (congrArg (fun φ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec φ (star φ)) (hKet a r).symm)

/-- The selected word is exactly the canonical native retained circuit
on each original selected ciphertext, including both raw replies. -/
theorem nativeSourceSelectedWord_loggedAverage {m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep m) (anchor : Fin 9) (q : Question 9) (word : Layered (regularTagWidth m)) (work : ℕ)
    (labels : List (Qubits 9)) (ψ : QState m) :
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    let T (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceRetainedWordLoggedCall first next (nativeSourceSelectedMessage S κ L q a) anchor word work
    nativeSourceSelectedLabelDensity S κ L first next anchor q word labels ψ =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro x T
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let e (a : RSPAttemptCipherCoins S κ L) : R ≃ (T a).call.Report := Equiv.refl _
  refine nativeSourceSelectedWord_average S κ L first next anchor q word labels ψ T e ?_ ?_
  · intro a r
    exact nativeSourceRetainedWordLoggedCall_label first next (nativeSourceSelectedMessage S κ L q a) anchor word work r.1 r.2.1 r.2.2
  · intro a r
    exact (nativeSourceCanonicalRetainedCall_report first next (nativeSourceSelectedMessage S κ L q a)
      anchor word work r.1 r.2.1 r.2.2 ψ).1

/-- On the original clock the selected word's analytic value uses the
genuine selected ciphertext average of the actual native local call. -/
theorem nativeSourceSelectedWord_loggedPaths {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (q : Question 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (work : ℕ) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := word.circuit (nativeSourceWidth n k) axes
    let K := nativeSourceWordKetStep k S κ L first next anchor axes word q
    let x := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec ψ (star ψ))
    let T (a : RSPAttemptCipherCoins S κ L) :=
      nativeSourceRetainedWordLoggedCall first next (nativeSourceSelectedMessage S κ L q a) anchor w work
    nativeSourceLabelKetDensity n (k+1) (nativeSourceSecondKetStep k next anchor (K (Finsupp.single (history,ψ) 1))) =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) x := by
  intro w K x T
  have h := nativeSourceSelectedWord_labelPaths k S κ L first next anchor q axes word history ψ
  have hRaw := nativeSourceSelectedWordBranches_density_eq k S κ L first next anchor q w (nativeSourceLabels history) ψ
  exact h.trans (hRaw.trans (nativeSourceSelectedWord_loggedAverage S κ L first next anchor q w work (nativeSourceLabels history) ψ))

end QSampVerif.HNTest.NativeLabel
