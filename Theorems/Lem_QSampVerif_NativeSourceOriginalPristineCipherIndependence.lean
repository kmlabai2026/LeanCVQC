import Theorems.Lem_QSampVerif_NativeSourceLowPathResampling
import Theorems.Lem_QSampVerif_NativeSourceLowPathOrientation
import Theorems.Lem_QSampVerif_NativeSourceCoherentOrientationOperators

set_option autoImplicit false
set_option maxHeartbeats 8600000
set_option maxRecDepth 12100

namespace QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath

open QAlgorithms QAlgorithms.Complexity NativeMeasurement MarkedSourcePrepass
open scoped Matrix Classical MatrixOrder ComplexOrder

noncomputable section

private abbrev Live (n k : ℕ) := Qubits (nativeSourceWidth n k)
private abbrev Density (n k : ℕ) := Matrix (Live n k) (Live n k) ℂ

/-- A fresh pristine computation axis and answer change the supplied
state and verifier log. They leave the full original ciphertext
operator at every fixed source path record unchanged. A marked
operator continues to use its own exact retained request and record. -/
theorem withFreshLabels_cipherPath
    {P : Prover} {S : QFHEScheme} {κ L : ℕ} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family) {r : ℕ} [NeZero r]
    (hLen : windows.before.length = r*r) (marks : Finset (RSPTagVertex r))
    (hMark : ∀ i : Fin (r*r), (family (Fin.cast hLen.symm i)).isSome = true ↔
      (rspTagVertexOrder r).symm i ∈ marks)
    (request : ℕ → RSPAttemptRequest) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
    (hBefore : ∀ i : Fin windows.before.length, ∀ j ∈ (windows.before.get i).1, p.request j = request j)
    (hAfter : ∀ j ∈ windows.after, p.request j = request j)
    (hRequest : ∀ i : Fin windows.before.length, (family i).isSome = true →
      p.request (windows.before.get i).2 = request (windows.before.get i).2)
    (hP : r*r ≤ (p.log (r*r)).retained.length)
    (hQ : r*r ≤ ((p.withFreshLabels request fresh).log (r*r)).retained.length)
    (input : Density P.n 0) (hInput : 0 ≤ input) (s : Fin (r*r) → Bool) (right : Bool) :
    let q := p.withFreshLabels request fresh
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
    let X := p.orientationHistory hLen hP input hInput right
    let Y := q.orientationHistory hLen hQ input hInput right
    let T₁ := cast (congrArg (Density P.n) hLen) p.trailing.2
    let T₂ := cast (congrArg (Density P.n) hLen) q.trailing.2
    nativeSourceOrientationPathOperator X.calls D I X.defect s T₁ =
      nativeSourceOrientationPathOperator Y.calls D I Y.defect s T₂ := by
  intro q D I X Y T₁ T₂
  have hOut : T₁ = T₂ := congrArg (cast (congrArg (Density P.n) hLen)) (p.withFreshLabels_trailing request fresh hAfter)
  have hOrdinal (j : Fin (r*r)) : j ∈ D ↔ (rspTagVertexOrder r).symm j ∈ marks := by
    constructor
    · intro hj
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hj
      have h : rspTagVertexOrder r v = j := he
      rw [← h,Equiv.symm_apply_apply]
      exact hv
    · intro hj
      exact Finset.mem_map.mpr ⟨_,hj,(rspTagVertexOrder r).apply_symm_apply j⟩
  have hK : nativeSourceFixedTagHistoryKraus X.calls D I X.defect s =
      nativeSourceFixedTagHistoryKraus Y.calls D I Y.defect s := by
    funext j
    let i := Fin.cast hLen.symm j
    by_cases hj : j ∈ D
    · have hM : (family i).isSome = true := (hMark j).2 ((hOrdinal j).1 hj)
      have hDef : Y.defect j = X.defect j :=
        p.withFreshLabels_retained_marked request fresh i right (hBefore i) (hRequest i hM) hM
      simp only [nativeSourceFixedTagHistoryKraus,if_pos hj,hDef]
    · have hM : family i = none := by
        cases h : family i with
        | none => rfl
        | some f =>
          have hm : (family i).isSome = true := by simp only [h,Option.isSome_some]
          exact False.elim (hj ((hOrdinal j).2 ((hMark j).1 hm)))
      have hIdeal := p.withFreshLabels_retained_ideal request fresh i right (hBefore i) hM
      have hSupplied : (Y.calls j).supplied (s j) = (X.calls j).supplied (s j) := by
        change (q.retained i right).ideal.supplied (s j) = (p.retained i right).ideal.supplied (s j)
        dsimp only at hIdeal
        rw [hIdeal,NativeSourceFixedIdealCall.withLabels_supplied]
      simp only [nativeSourceFixedTagHistoryKraus,if_neg hj,hSupplied]
  rw [hOut]
  unfold nativeSourceOrientationPathOperator
  simp only [hK]

end

end QSampVerif.HNTest.NativeLabel.NativeSourceLowFixedPath
