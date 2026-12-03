import Theorems.Lem_QSampVerif_NativeSourceFilteredDefect
import Theorems.Lem_QSampVerif_NativeSourcePublicGrouping

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The record set for a fixed sent packet and raw first reply under the
question in that particular source alternative. -/
noncomputable def nativeSourcePublicSelection {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n)
    (packet : Str × Str) (q : Question 9) : Finset (SourceRecord S κ L first) :=
  Finset.univ.filter (fun r => nativeSourceOriginalPacket S κ L first q r = packet)

/-- The physical public preparation branch matches the original labelled
source in the real case and the exact selected reference twirl in the
ideal case. The sent packet is retained in both cases. -/
theorem nativeSourcePublicBranch_eq_filtered {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (packet : Str × Str) (v : Qubits 9)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let select := nativeSourcePublicSelection S κ L first packet
    let real := nativeSourceFilteredLabels S κ L first next choose.anchor choose.axes choose.decode false
      (select (preparationQuestion 9 choose.axes)) ρ
    let reference := nativeSourceFilteredQuestion S κ L first next choose.anchor choose.reference
      (select choose.reference) ρ
    let ideal := measureRetainedLabel n choose.axes (nativeDephaseTwirl reference)
    let e := retainedLayoutBasis n
    nativeSourcePublicBranch S κ L first next choose (packet.1,packet.2,v) ρ =
      (if choose.ideal then ideal v else real v).submatrix e e := by
  intro select real reference ideal e
  let label := nativeSourcePublicRecord S κ L first choose
  let X (p : Qubits 9 × NativePreparationRecord S κ L first) :=
    let M := nativePreparationOperator S κ L first next choose.anchor choose.axes choose.reference choose.decode choose.ideal p.1 p.2
    M*ρ*Mᴴ
  change (∑ p ∈ Finset.univ.filter (fun p => label p = (packet.1,packet.2,v)), (X p).submatrix e e) = _
  suffices h : (∑ p ∈ Finset.univ.filter (fun p => label p = (packet.1,packet.2,v)), X p) =
      if choose.ideal then ideal v else real v by
    rw [← h]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  cases hChoice : choose.ideal
  · simp only [hChoice,Bool.false_eq_true,if_false,X,nativePreparationOperator,Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,
      ite_self,Finset.sum_const_zero,add_zero]
    have hReport (r : SourceRecord S κ L first) (b : Qubits 9) :
        label (b,Sum.inl r) = (packet.1,packet.2,v) ↔
          b = v ∧ nativeSourceOriginalPacket S κ L first (preparationQuestion 9 choose.axes) r = packet := by
      unfold label nativeSourcePublicRecord
      simp only [Prod.ext_iff]
      tauto
    simp_rw [hReport,ite_and]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold real nativeSourceFilteredLabels select nativeSourcePublicSelection
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split
    · by_cases h : v = preparationBits (oldSourceLabel S κ L first choose.axes choose.decode r) <;>
        simp [nativeRealBranchOperator,h]
    · rfl
  · simp only [hChoice,if_true,X,nativePreparationOperator,Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,
      ite_self,Finset.sum_const_zero,zero_add]
    let X' (b : Qubits 9) (p : IdealTwirlCoins × SourceRecord S κ L first) :=
      if label (b,Sum.inr p) = (packet.1,packet.2,v) then
        let K := nativeIdealBranchOperator S κ L first next choose.anchor choose.axes choose.reference b p
        K*ρ*Kᴴ
      else 0
    change (∑ b : Qubits 9, ∑ p : IdealTwirlCoins × SourceRecord S κ L first, X' b p) = _
    simp_rw [fun b => Fintype.sum_prod_type (X' b)]
    unfold X'
    have hReport (r : SourceRecord S κ L first) (b : Qubits 9) (c : IdealTwirlCoins) :
        label (b,Sum.inr (c,r)) = (packet.1,packet.2,v) ↔
          b = v ∧ nativeSourceOriginalPacket S κ L first choose.reference r = packet := by
      unfold label nativeSourcePublicRecord
      simp only [Prod.ext_iff]
      tauto
    simp_rw [hReport,ite_and]
    have hSum (b : Qubits 9) :
        (∑ c : IdealTwirlCoins, ∑ r : SourceRecord S κ L first,
            if b = v then (if nativeSourceOriginalPacket S κ L first choose.reference r = packet then
              let K := nativeIdealBranchOperator S κ L first next choose.anchor choose.axes choose.reference b (c,r)
              K*ρ*Kᴴ else 0) else 0) =
          if b = v then ∑ c : IdealTwirlCoins, ∑ r ∈ select choose.reference,
            let K := nativeIdealBranchOperator S κ L first next choose.anchor choose.axes choose.reference b (c,r)
            K*ρ*Kᴴ else 0 := by
      by_cases h : b = v <;> simp [h,select,nativeSourcePublicSelection,Finset.sum_filter]
    simp_rw [hSum]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact nativeSourceFilteredIdeal_eq S κ L first next choose.anchor choose.axes choose.reference _ ρ v

/-- The actual native public branch has the exact 120-family defect
identity, on every incoming operator and every original sent-packet
and reply selection. Its hiding residual keeps that same public record. -/
theorem nativeSourcePublicBranch_defect_120 {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (reference : Question 9) (packet : Str × Str) (v : Qubits 9) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let select := nativeSourcePublicSelection S κ L first packet
    let request := preparationQuestion 9 axes
    let state (q : Question 9) := nativeSourceFilteredQuestion S κ L first next anchor q (select q) ρ
    let alternate (i : Fin 19) := sourceAxisMean (fun W => state (forcedSourceQuestion i W))
    let J := measureRetainedLabel n axes
    let T (i : Fin 19) := sourceTwirlTerm (nativeTwirlGenerator n) i.val
    let real : NativeSourceChoice := ⟨false,anchor,axes,reference,decode⟩
    let ideal : NativeSourceChoice := ⟨true,anchor,axes,reference,decode⟩
    let e := retainedLayoutBasis n
    nativeSourcePublicBranch S κ L first next real (packet.1,packet.2,v) ρ -
      nativeSourcePublicBranch S κ L first next ideal (packet.1,packet.2,v) ρ =
      (((∑ f : SourceDefectFamily, sourceDefectCoefficient f • nativeSourceFilteredFamily S κ L first next
        anchor axes decode select ρ f) +
      J ((state request - state reference) + ∑ i, T i (state reference - alternate i))) v).submatrix e e := by
  intro select request state alternate J T real ideal e
  rw [nativeSourcePublicBranch_eq_filtered,nativeSourcePublicBranch_eq_filtered]
  simp only [real,ideal,Bool.false_eq_true,if_false,if_true]
  have h := nativeSourceFilteredDefect_120 S κ L first next anchor axes decode reference select ρ
  exact congrArg (fun X : RetainedLabelBlocks n => (X v).submatrix e e) h

end QSampVerif.HNTest.NativeLabel
