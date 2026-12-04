import Theorems.Lem_QSampVerif_NativeSourceSignedOrientationPayoff

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private theorem weightedSourceCross_le {X : Type*} (U : Finset X) (w a b c : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hc : ∀ x, |c x| ≤ Real.sqrt (a x) * Real.sqrt (b x)) :
    |∑ x ∈ U, w x * c x| ≤ Real.sqrt (∑ x ∈ U, w x * a x) * Real.sqrt (∑ x ∈ U, w x * b x) := by
  have hLeft (x : X) : 0 ≤ w x * a x := mul_nonneg (hw x) (ha x)
  have hRight (x : X) : 0 ≤ w x * b x := mul_nonneg (hw x) (hb x)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => ?_).trans
    (Real.sum_sqrt_mul_sqrt_le U hLeft hRight))
  rw [abs_mul,abs_of_nonneg (hw x),Real.sqrt_mul (hw x),Real.sqrt_mul (hw x)]
  calc
    _ ≤ w x * (Real.sqrt (a x) * Real.sqrt (b x)) := mul_le_mul_of_nonneg_left (hc x) (hw x)
    _ = (Real.sqrt (w x) * Real.sqrt (w x)) * (Real.sqrt (a x) * Real.sqrt (b x)) := by
      rw [Real.mul_self_sqrt (hw x)]
    _ = _ := by ring

/-- Average the signed accepted contribution over the original fixed
raw histories using the same weights on both positive comparisons. -/
theorem nativeSourceWeightedSignedBound {X : Type*} (U : Finset X) (w left right signed : X → ℝ) (loss : ℝ)
    (hLoss : 0 ≤ loss) (hw : ∀ x, 0 ≤ w x) (hl : ∀ x, 0 ≤ left x) (hr : ∀ x, 0 ≤ right x)
    (hs : ∀ x ∈ U, |signed x| ≤ loss * Real.sqrt (left x) * Real.sqrt (right x)) :
    |∑ x ∈ U, w x * signed x| ≤ loss * Real.sqrt (∑ x ∈ U, w x * left x) * Real.sqrt (∑ x ∈ U, w x * right x) := by
  have hLeft (x : X) : 0 ≤ w x * left x := mul_nonneg (hw x) (hl x)
  have hRight (x : X) : 0 ≤ w x * right x := mul_nonneg (hw x) (hr x)
  calc
    |∑ x ∈ U, w x * signed x| ≤ ∑ x ∈ U, |w x * signed x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ U, loss * (Real.sqrt (w x * left x) * Real.sqrt (w x * right x)) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul,abs_of_nonneg (hw x),Real.sqrt_mul (hw x),Real.sqrt_mul (hw x)]
      calc
        _ ≤ w x * (loss * Real.sqrt (left x) * Real.sqrt (right x)) :=
          mul_le_mul_of_nonneg_left (hs x hx) (hw x)
        _ = loss * ((Real.sqrt (w x) * Real.sqrt (left x)) * (Real.sqrt (w x) * Real.sqrt (right x))) := by
          conv_lhs => rw [← Real.mul_self_sqrt (hw x)]
          ring
    _ ≤ loss * Real.sqrt (∑ x ∈ U, w x * left x) * Real.sqrt (∑ x ∈ U, w x * right x) := by
      rw [← Finset.mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le U hLeft hRight) hLoss

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

/-- Signed source mass at one physical orientation and one assignment
of the original checked private labels. Both marked sides use the same
raw refinements and all pristine operators use the same fresh bank. -/
noncomputable def NativeSourceOrientationHistory.signedPhysicalMass
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ) : ℝ :=
  let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  let F := nativeSourceSignedOrientationStep J D I x.defect right (some x.copied)
  x.finish (dependentChronologicalApply V x.input (r*r) F ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r))

/-- The signed response before expanding the original ideal twirls. -/
noncomputable def NativeSourceOrientationHistory.signedOriginalMass
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ) : ℝ :=
  let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
  let D := marks.map (rspTagVertexOrder r).toEmbedding
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  let F := nativeSourceSignedOrientationStep J D I x.defect right none
  x.finish (dependentChronologicalApply V x.input (r*r) F ⊗ₖ nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r))

theorem NativeSourceOrientationHistory.signedOriginalMass_copied
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r))
    (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ) :
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    x.signedOriginalMass marks a right =
      ∑ s : Fin (r*r) → Bool, nativeSourceFixedOrientationWeight D *
        ({x with copied := s} : NativeSourceOrientationHistory S κ L n r I).signedPhysicalMass marks a right := by
  intro D
  let V (i : ℕ) := Matrix (Qubits (nativeSourceWidth n i)) (Qubits (nativeSourceWidth n i)) ℂ
  let J (i : Fin (r*r)) := (x.calls i).withLabels (x.labels marks a ((rspTagVertexOrder r).symm i))
  let done := nativeSourceUnreadBankInput (x.physicalBank marks a) (r*r)
  let B := Qubits (nativeSourceWidth n (r*r)) × (NativeSourceUnreadBank (r*r) (r*r) → Qubits 9)
  let addTail : V (r*r) →ₗ[ℝ] Matrix B B ℂ := {
    toFun Y := Y ⊗ₖ done
    map_add' Y Z := Matrix.add_kronecker Y Z done
    map_smul' c Y := by simpa only [RingHom.id_apply] using Matrix.smul_kronecker c Y done }
  let read := x.finish.comp addTail
  have h := nativeSourceSignedOrientation_chronological J D I x.defect right x.input
  change dependentChronologicalApply V x.input (r*r) (nativeSourceSignedOrientationStep J D I x.defect right none) = _ at h
  have hRead := congrArg read h
  rw [map_sum] at hRead
  simp only [map_smul,smul_eq_mul] at hRead
  refine hRead.trans ?_
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  let X : NativeSourceOrientationHistory S κ L n r I := {x with copied := s}
  have hDone : done = nativeSourceUnreadBankInput (X.physicalBank marks a) (r*r) := by
    ext u v
    simp only [done,nativeSourceUnreadBankInput_done]
  change x.finish (dependentChronologicalApply V x.input (r*r)
    (nativeSourceSignedOrientationStep J D I x.defect right (some s)) ⊗ₖ done) = X.signedPhysicalMass marks a right
  rw [hDone]; rfl

/-- The exact signed high-minority contribution of an original fixed
raw history is bounded by the common graph penalty times the geometric
mean of the two unfiltered native positive masses. -/
theorem NativeSourceOrientationHistory.signedHighMinority_le
    (x : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord) (hEffect : (effect history).PosSemidef)
    (trailing : Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ)
    (hFinish : ∀ Y (bank : Fin (r*r) → Matrix (Qubits 9) (Qubits 9) ℂ),
      x.finish (Y ⊗ₖ nativeSourceUnreadBankInput bank (r*r)) =
        nativeSourceHistoryObservable n (r*r) effect (Finsupp.single history (trailing * Y * trailingᴴ))) :
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let X (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L n r I := {x with copied := s}
    let xR : NativeSourceOrientationHistory S κ L n r I := {x with defect := right}
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let U := Finset.univ.filter (fun s => t ≤ tagMinority marks ((X s).orientation marks))
    let pass (a : A) := rspTagReplyAccepted r (x.log.withCheckedTags r marks a) x.report
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |∑ s ∈ U, W * ∑ a : A, if pass a then (X s).signedPhysicalMass marks a right else 0| ≤
      loss * Real.sqrt (∑ a : A, x.originalMass marks a) * Real.sqrt (∑ a : A, xR.originalMass marks a) := by
  intro A X xR W U pass loss
  let P (p : (Fin (r*r) → Bool) × A) := if pass p.2 then (X p.1).physicalMass marks p.2 else 0
  let Q (p : (Fin (r*r) → Bool) × A) :=
    if pass p.2 then ({X p.1 with defect := right} : NativeSourceOrientationHistory S κ L n r I).physicalMass marks p.2 else 0
  let C (p : (Fin (r*r) → Bool) × A) := if pass p.2 then (X p.1).signedPhysicalMass marks p.2 right else 0
  let B := U ×ˢ (Finset.univ : Finset A)
  have hw : 0 ≤ W := by
    unfold W nativeSourceFixedOrientationWeight
    apply Finset.prod_nonneg
    intro i _
    split <;> norm_num
  have hLocal (p : (Fin (r*r) → Bool) × A) : 0 ≤ P p ∧ 0 ≤ Q p ∧ |C p| ≤ Real.sqrt (P p) * Real.sqrt (Q p) := by
    by_cases hp : pass p.2
    · have h := (X p.1).signedTerm_le marks p.2 right effect history hEffect trailing (fun Y => hFinish Y _)
      simpa only [P,Q,C,if_pos hp,NativeSourceOrientationHistory.signedPhysicalMass] using h
    · simp only [P,Q,C,if_neg hp,Real.sqrt_zero,abs_zero,mul_zero,le_refl,and_self]
  have hPair := weightedSourceCross_le B (fun _ => W) P Q C (fun _ => hw) (fun p => (hLocal p).1)
    (fun p => (hLocal p).2.1) (fun p => (hLocal p).2.2)
  have hLeft := x.originalMass_highMinority_label_sum_le (S := marks) t
  have hRight := xR.originalMass_highMinority_label_sum_le (S := marks) t
  have hs (f : (Fin (r*r) → Bool) × A → ℝ) : (∑ p ∈ B, W * f p) = ∑ s ∈ U, W * ∑ a : A, f (s,a) := by
    simp only [B,Finset.sum_product,Finset.mul_sum]
  rw [hs C,hs P,hs Q] at hPair
  change |∑ s ∈ U, W * ∑ a : A, C (s,a)| ≤ _
  refine hPair.trans ?_
  have hL : (∑ s ∈ U, W * ∑ a : A, P (s,a)) ≤ loss * ∑ a : A, x.originalMass marks a := hLeft
  have hR : (∑ s ∈ U, W * ∑ a : A, Q (s,a)) ≤ loss * ∑ a : A, xR.originalMass marks a := hRight
  refine (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  have hLoss : 0 ≤ loss := Real.rpow_nonneg (by norm_num) _
  rw [Real.sqrt_mul hLoss,Real.sqrt_mul hLoss]
  calc
    _ = (Real.sqrt loss * Real.sqrt loss) * Real.sqrt (∑ a : A, x.originalMass marks a) *
        Real.sqrt (∑ a : A, xR.originalMass marks a) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hLoss]

end QSampVerif.HNTest.NativeLabel
