import Theorems.Lem_QSampVerif_NativeSourceFixedRawWindow
import Theorems.Lem_QSampVerif_NativeSourceFixedTagHistory

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

theorem nativeSourceIdealOp_real_zero {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (h : choose.ideal = true)
    (v : Qubits 9) (r : SourceRecord S κ L first) :
    (nativeCompleteSourceCall S κ L first next choose).op (v,.inl r) = 0 := by
  ext x y
  change nativePreparationOperator S κ L first next choose.anchor choose.axes choose.reference choose.decode
    choose.ideal v (.inl r) ((retainedLayoutBasis n) x) y = 0
  simp only [nativePreparationOperator, h, if_true, Sum.elim_inl, Matrix.zero_apply]

/-- The reserved second native response appends to the fixed ideal call
independently of its private axes and reported preparation labels. -/
noncomputable def nativeSourceIdealFixedRawAfter {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (secondRaw : Qubits next.outW.length) :
    Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
  (nativeMarkedSecondLinear next anchor [] secondRaw).toMatrix'

/-- The original retained ideal branch at one exact ciphertext and
complete first and reserved second response. The incoming before
matrix can be the entire preceding original unretained window. -/
noncomputable def nativeSourceIdealFixedRawCall {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choose : NativeSourceChoice) (hIdeal : choose.ideal = true)
    (label : Qubits 9) (r : SourceRecord S κ L first) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (secondRaw : Qubits next.outW.length) : NativeSourceFixedIdealCall S κ L n where
  first := first
  next := next
  choice := choose
  ideal := hIdeal
  record := r
  label := label
  before := before
  after := nativeSourceIdealFixedRawAfter next choose.anchor secondRaw

theorem nativeSourceIdealFixedRawCall_withLabels {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (choice : NativeSourceChoice) (hIdeal : choice.ideal = true)
    (raw : SourceRecord S κ L first) (before : Matrix (Qubits n) (Qubits n) ℂ)
    (secondRaw : Qubits next.outW.length) (axes : SourceAxisRequest) (label₁ label₂ : Qubits 9) :
    nativeSourceIdealFixedRawCall S κ L first next {choice with axes := axes} hIdeal label₂ raw before secondRaw =
      (nativeSourceIdealFixedRawCall S κ L first next choice hIdeal label₁ raw before secondRaw).withLabels
        (fun j => (axes j,label₂ j)) := by
  simp only [nativeSourceIdealFixedRawCall,NativeSourceFixedIdealCall.withLabels]

/-- The retained ideal call contributes its exact original encrypted
packet, both raw replies, and the private reported preparation label. -/
def nativeSourceIdealFixedRawRecord {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (choose : NativeSourceChoice) (v : Qubits 9) (r : SourceRecord S κ L first) (second : Str) :
    NativeSourcePublicRecord :=
  let q := nativeSourceOriginalPacket S κ L first choose.reference r
  (q.1,tup [q.2, second],v)

/-- Split only the ideal retained branch, keeping the complete original
raw encrypted record and second reply. Each branch's density is the
fixed history tested by the Bell-orientation argument. -/
theorem nativeSourceIdealFixedRawCall_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (history : List NativeSourcePublicRecord) (hIdeal : (choose k history).ideal = true)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose k history
    nativeRetainedSecondTransform k (next k) c.anchor
        (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ v : Qubits 9, ∑ r : SourceRecord S κ L (first k), ∑ second : Qubits (next k).outW.length,
        let call := nativeSourceIdealFixedRawCall S κ L (first k) (next k) c hIdeal v r before second
        Finsupp.single (history ++ [nativeSourceIdealFixedRawRecord S κ L (first k) c v r (List.ofFn second)])
          (krausApply call.original ρ) := by
  intro c
  rw [nativeSourcePublicTransform_single, Fintype.sum_prod_type, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_sum_type]
  have hZero : ∀ r : SourceRecord S κ L (first k),
      (nativeCompleteSourceCall S κ L (first k) (next k) (choose k history)).op (v,.inl r) = 0 :=
    nativeSourceIdealOp_real_zero S κ L (first k) (next k) (choose k history) hIdeal v
  simp only [hZero, Matrix.zero_mul, Finsupp.single_zero, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_prod_type]
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  let p (tw : IdealTwirlCoins) := nativeSourcePublicRecord S κ L (first k) c (v,.inr (tw,r))
  let K (tw : IdealTwirlCoins) := (nativeCompleteSourceCall S κ L (first k) (next k) c).op (v,.inr (tw,r))
  let M (second : Qubits (next k).outW.length) := (nativeMarkedSecondLinear (next k) c.anchor [] second).toMatrix'
  have hSecond (tw : IdealTwirlCoins) :
      nativeRetainedSecondTransform k (next k) c.anchor
         (Finsupp.single (history ++ [p tw]) (K tw * (before * ρ * beforeᴴ) * (K tw)ᴴ)) =
        ∑ second : Qubits (next k).outW.length,
          Finsupp.single (history ++ [((p tw).1,tup [(p tw).2.1,List.ofFn second],(p tw).2.2)])
            (M second * (K tw * (before * ρ * beforeᴴ) * (K tw)ᴴ) * (M second)ᴴ) :=
    nativeRetainedSecondTransform_single k (next k) c.anchor history (p tw) _
  change (∑ tw : IdealTwirlCoins,
    nativeRetainedSecondTransform k (next k) c.anchor
      (Finsupp.single (history ++ [p tw]) (K tw * (before * ρ * beforeᴴ) * (K tw)ᴴ))) = _
  simp only [hSecond]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  let out : Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ →ₗ[ℝ]
      NativeSourcePublicState n (k+1) := Finsupp.lsingle
    (history ++ [nativeSourceIdealFixedRawRecord S κ L (first k) c v r (List.ofFn second)])
  change (∑ tw : IdealTwirlCoins, out (M second * (K tw * (before * ρ * beforeᴴ) * (K tw)ᴴ) * (M second)ᴴ)) =
    out (krausApply (nativeSourceIdealFixedRawCall S κ L (first k) (next k) c hIdeal v r before second).original ρ)
  rw [krausApply, ← map_sum out]
  apply congrArg out
  apply Finset.sum_congr rfl
  intro tw _
  simp only [K, M, nativeSourceIdealFixedRawCall, nativeSourceIdealFixedRawAfter, NativeSourceFixedIdealCall.original,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The original attempts leading to a pristine retained window
produce the exact before-matrix and classical record of its ideal
fixed raw call. -/
theorem nativeSourceOriginalIdealWindow_density (P : Prover) (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth P.n i)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (anchor : Fin 9) (hAnchor : ∀ h, (choose k h).anchor = anchor)
    (hIdeal : ∀ h, (choose k h).ideal = true)
    (window : List ℕ) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) :
    let R (i : ℕ) := NativeUnretainedAttemptRecord S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true)
    let D (i : ℕ) := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
      (nativeOriginalSourceStep P k i true) decode (request i)
    nativeRetainedSecondTransform k (next k) anchor
      (nativeSourcePublicTransform S κ L first next choose k
        (nativeAttemptWindow D window (Finsupp.single history ρ))) =
      ∑ before : NativeSourceRawWindow R window, ∑ v : Qubits 9, ∑ r : SourceRecord S κ L (first k),
        ∑ second : Qubits (next k).outW.length,
        let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history before
        let c := choose k q.1
        let call := nativeSourceIdealFixedRawCall S κ L (first k) (next k) c (hIdeal q.1) v r q.2 second
        Finsupp.single (q.1 ++ [nativeSourceIdealFixedRawRecord S κ L (first k) c v r (List.ofFn second)])
          (krausApply call.original ρ) := by
  intro R D
  rw [nativeSourceOriginalRawWindow_density P S κ L k decode request window history ρ,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro raw _
  let q := nativeSourceRawWindowPath (nativeSourceOriginalRawWindowStep P S κ L k decode request) window history raw
  rw [← hAnchor q.1]
  exact nativeSourceIdealFixedRawCall_density k S κ L first next choose q.1 (hIdeal q.1) q.2 ρ

end QSampVerif.HNTest.NativeLabel
