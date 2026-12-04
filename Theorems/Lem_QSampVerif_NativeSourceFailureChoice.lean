import Theorems.Lem_QSampVerif_NativeSourceHistoryFailureAux

set_option autoImplicit false
set_option maxRecDepth 10600
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativePacket
open scoped BigOperators Classical Matrix

abbrev SourceFailureChoice (bits : ℕ) :=
  Option SourceDefectFamily × Qubits (sourceAuxBlockWidth bits) × Qubits (tagSampleBits bits) × Qubits 2

noncomputable def sourceFailureChoiceWeight (bits : ℕ) (a : SourceFailureChoice bits) : ℝ :=
  (sourceDefectFamilyTicketCount (2^bits) a.1 : ℝ)/(2^bits : ℕ) *
    (((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹ * (((2 : ℝ)^tagSampleBits bits)⁻¹ * ((2 : ℝ)^2)⁻¹))

theorem sourceFailureChoiceWeight_nonneg (bits : ℕ) (a : SourceFailureChoice bits) : 0 ≤ sourceFailureChoiceWeight bits a := by
  unfold sourceFailureChoiceWeight
  positivity

theorem sourceFailureChoiceWeight_sum (bits : ℕ) : ∑ a, sourceFailureChoiceWeight bits a = 1 := by
  have hFamily : (∑ f : Option SourceDefectFamily, (sourceDefectFamilyTicketCount (2^bits) f : ℝ)/(2^bits : ℕ)) = 1 := by
    rw [← Finset.sum_div,← Nat.cast_sum,sourceDefectFamilyTicketCount_sum,div_self (by positivity)]
  have hProduct {A B : Type} [Fintype A] [Fintype B] (u : A → ℝ) (v : B → ℝ) :
      (∑ p : A × B, u p.1 * v p.2) = (∑ a, u a) * ∑ b, v b := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hUniform (w : ℕ) : (∑ _ : Qubits w, ((2 : ℝ)^w)⁻¹) = 1 := by
    simpa only [rspFairAverage,Finset.mul_sum,mul_one] using rspFairAverage_const w 1
  let a : Qubits (sourceAuxBlockWidth bits) → ℝ := fun _ => ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹
  let t : Qubits (tagSampleBits bits) → ℝ := fun _ => ((2 : ℝ)^tagSampleBits bits)⁻¹
  let e : Qubits 2 → ℝ := fun _ => ((2 : ℝ)^2)⁻¹
  let f : Option SourceDefectFamily → ℝ := fun f => (sourceDefectFamilyTicketCount (2^bits) f : ℝ)/(2^bits : ℕ)
  have h₁ := hProduct t e
  have h₂ := hProduct a (fun p : Qubits (tagSampleBits bits) × Qubits 2 => t p.1 * e p.2)
  have h₃ := hProduct f (fun p : Qubits (sourceAuxBlockWidth bits) × Qubits (tagSampleBits bits) × Qubits 2 => a p.1 * (t p.2.1 * e p.2.2))
  change (∑ p : SourceFailureChoice bits, f p.1 * (a p.2.1 * (t p.2.2.1 * e p.2.2.2))) = 1
  rw [h₃,h₂,h₁,show ∑ k, f k = 1 from hFamily,
    show ∑ k, a k = 1 from hUniform _,show ∑ k, t k = 1 from hUniform _,show ∑ k, e k = 1 from hUniform _]
  norm_num

def sourceFailureChoiceActive {bits t K d : ℕ} (c : SourceCounters t K d) (a : SourceFailureChoice bits) : Bool :=
  decide (c.keeps.val < K ∧ c.marks.val < d) && a.1.isSome

noncomputable def sourceFailureChoiceAxes {bits t d : ℕ} (modes : List RSPComputationMode)
    (c : SourceCounters t modes.length d) (a : SourceFailureChoice bits) : Fin 9 → Axis :=
  match a.1 with
  | none => fun _ => Z
  | some f => sourceFailureAxes modes c (a.2.1 ∘ coreWire (tagSampleBits bits) (19+1)) a.2.2.1 a.2.2.2 f

noncomputable def sourceFailureChoiceEffect {rounds bits t : ℕ} (S : QFHEScheme) (P : Prover) (d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters t modes.length d) (a : SourceFailureChoice bits) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  physicalSourceBadEffect S κ L (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1))
    (sourceFirstDecoder code) (anchor i) (sourceFailureChoiceAxes modes c a)

theorem sourceFailure_choiceAverage {rounds bits t : ℕ} (S : QFHEScheme) (P : Prover) (d κ L : ℕ)
    (modes : List RSPComputationMode) (code : Str) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters t modes.length d) (φ : QState (nativeSourceWidth P.n i.val)) :
    let K := modes.length
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false true
    let W := sourceAuxBlockWidth bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    (∑ aux : Qubits W, μ aux * ∑ entry, sourceTapeEntryWeight K bits d entry *
      sourceFailureAtEntry S P d κ L modes code anchor i c φ (aux ∘ coreWire (tagSampleBits bits) (19+1)) entry) =
      mark * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
        (if sourceFailureChoiceActive c a then
          sourceEffectValue (embedOp (sourceFailureChoiceEffect S P d κ L modes code anchor i c a) (nativeSourceLiveCore P.n i.val)) φ else 0) := by
  intro K mark W μ
  let score (f : Option SourceDefectFamily) (aux : Qubits W) :=
    match f with
    | none => 0
    | some g => rspFairAverage fun tags => rspFairAverage fun equatorial =>
      sourceEffectValue (embedOp (physicalSourceBadEffect S κ L (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1))
        (sourceFirstDecoder code) (anchor i) (sourceFailureAxes modes c (aux ∘ coreWire (tagSampleBits bits) (19+1)) tags equatorial g))
        (nativeSourceLiveCore P.n i.val)) φ
  let w (f : Option SourceDefectFamily) := (sourceDefectFamilyTicketCount (2^bits) f : ℝ)/(2^bits : ℕ)
  have hAux : (∑ aux : Qubits W, μ aux * ∑ entry, sourceTapeEntryWeight K bits d entry *
      sourceFailureAtEntry S P d κ L modes code anchor i c φ (aux ∘ coreWire (tagSampleBits bits) (19+1)) entry) =
      ∑ aux : Qubits W, μ aux * (if c.keeps.val < modes.length ∧ c.marks.val < d then mark * ∑ f, w f * score f aux else 0) := by
    exact Finset.sum_congr rfl (fun aux _ => congrArg (μ aux * ·)
      (sourceFailureAtEntry_average S P d κ L modes code anchor i c φ (aux ∘ coreWire (tagSampleBits bits) (19+1))))
  rw [hAux]
  by_cases h : c.keeps.val < modes.length ∧ c.marks.val < d
  · simp only [if_pos h,sourceFailureChoiceWeight,Fintype.sum_prod_type]
    have hSwap : (∑ aux : Qubits W, μ aux * (mark * ∑ f, w f * score f aux)) =
        mark * ∑ f, ∑ aux : Qubits W, w f * (μ aux * score f aux) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    refine hSwap.trans (congrArg (mark * ·) ?_)
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro aux _
    cases f with
    | none =>
      have hOff (t : Qubits (tagSampleBits bits)) (e : Qubits 2) :
          sourceFailureChoiceActive c ((none,aux,t,e) : SourceFailureChoice bits) = false := by simp [sourceFailureChoiceActive]
      simp only [score,hOff,Bool.false_eq_true,if_false,mul_zero,Finset.sum_const_zero]
    | some g =>
      have hOn (t : Qubits (tagSampleBits bits)) (e : Qubits 2) :
          sourceFailureChoiceActive c ((some g,aux,t,e) : SourceFailureChoice bits) = true := by simp [sourceFailureChoiceActive,h]
      simp only [score,rspFairAverage,Finset.mul_sum,hOn,if_true]
      apply Finset.sum_congr rfl
      intro tags _
      apply Finset.sum_congr rfl
      intro equatorial _
      have hE : sourceFailureChoiceEffect S P d κ L modes code anchor i c ((some g,aux,tags,equatorial) : SourceFailureChoice bits) =
          physicalSourceBadEffect S κ L (markedOriginalStep P (2*i.val)) (markedOriginalStep P (2*i.val+1))
            (sourceFirstDecoder code) (anchor i) (sourceFailureAxes modes c (aux ∘ coreWire (tagSampleBits bits) (19+1)) tags equatorial g) := rfl
      rw [hE]
      change w (some g) * (μ aux * (((2 : ℝ)^tagSampleBits bits)⁻¹ * (((2 : ℝ)^2)⁻¹ * _))) =
        (w (some g) * (μ aux * (((2 : ℝ)^tagSampleBits bits)⁻¹ * ((2 : ℝ)^2)⁻¹))) * _
      ring
  · have hOff (a : SourceFailureChoice bits) : sourceFailureChoiceActive c a = false := by
      simp [sourceFailureChoiceActive,h]
    simp only [if_neg h,hOff,Bool.false_eq_true,if_false,mul_zero,Finset.sum_const_zero]

/-- The exact finite failure mixture acts on the same counter-conditioned
state as the test-win observable. Its weights sum to one. -/
theorem sourceHistoryFailureValueAt_choiceAverage {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9)
    (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str)
    (clip : ℕ) (anchor : Fin rounds → Fin 9) (i : Fin rounds) (c : SourceCounters i.val modes.length d)
    (x : NativeSourceHistoryInputs rounds modes.length bits) :
    let K := modes.length
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false true
    let W := sourceAuxBlockWidth bits
    let μ : Qubits W → ℝ := fun _ => ((2 : ℝ)^W)⁻¹
    let F := NativeSourceHistoryInputs.counterValue S reference right P C₀ d κ L modes (sourceFirstDecoder code) code clip anchor c
    (∑ aux : Qubits W, μ aux * ∑ entry, sourceTapeEntryWeight K bits d entry *
      sourceHistoryFailureValueAt S reference right P C₀ d κ L modes code clip anchor i c entry
        (aux ∘ coreWire (tagSampleBits bits) (19+1)) x) =
      mark * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
        (if sourceFailureChoiceActive c a then F (sourceFailureChoiceEffect S P d κ L modes code anchor i c a) x else 0) := by
  intro K mark W μ F
  let count (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :=
    x.counters S right (sourceFirstDecoder code) C₀ d κ L clip modes p
  let state := nativeArenaHistoryKet (x.step S reference right P C₀ d κ L modes code clip anchor) (zeroState P.n) i.val
  let score (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) (a : SourceFailureChoice bits) :=
    sourceEffectValue (embedOp (sourceFailureChoiceEffect S P d κ L modes code anchor i c a) (nativeSourceLiveCore P.n i.val)) (state p)
  have hMove (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) :
      (∑ aux : Qubits W, μ aux * ∑ entry, sourceTapeEntryWeight K bits d entry *
        (if count p = c then sourceFailureAtEntry S P d κ L modes code anchor i c (state p)
          (aux ∘ coreWire (tagSampleBits bits) (19+1)) entry else 0)) =
      mark * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
        (if sourceFailureChoiceActive c a then (if count p = c then score p a else 0) else 0) := by
    by_cases h : count p = c
    · simp only [h,if_true,score]
      exact sourceFailure_choiceAverage S P d κ L modes code anchor i c (state p)
    · simp [h]
  calc
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ aux : Qubits W, μ aux * ∑ entry,
        sourceTapeEntryWeight K bits d entry * (if count p = c then sourceFailureAtEntry S P d κ L modes code anchor i c
          (state p) (aux ∘ coreWire (tagSampleBits bits) (19+1)) entry else 0) := by
      let v (p : NativeArenaHistory (ScheduledHistoryReport P) i.val) (aux : Qubits W)
          (entry : Bool × Option SourceDefectFamily) :=
        if count p = c then sourceFailureAtEntry S P d κ L modes code anchor i c
          (state p) (aux ∘ coreWire (tagSampleBits bits) (19+1)) entry else 0
      let w (entry : Bool × Option SourceDefectFamily) := sourceTapeEntryWeight K bits d entry
      calc
        _ = ∑ aux : Qubits W, μ aux * ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, ∑ entry, w entry * v p aux entry := by
          apply Finset.sum_congr rfl
          intro aux _
          apply congrArg (μ aux * ·)
          change (∑ entry, w entry * ∑ p, v p aux entry) = _
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
        _ = _ := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ p : NativeArenaHistory (ScheduledHistoryReport P) i.val, mark * ∑ a : SourceFailureChoice bits,
        sourceFailureChoiceWeight bits a * (if sourceFailureChoiceActive c a then (if count p = c then score p a else 0) else 0) :=
      Finset.sum_congr rfl (fun p _ => hMove p)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      cases sourceFailureChoiceActive c a <;> simp [F,NativeSourceHistoryInputs.counterValue,Finset.mul_sum,score,count,state]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
