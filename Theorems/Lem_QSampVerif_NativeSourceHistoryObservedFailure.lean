import Theorems.Lem_QSampVerif_NativeSourceFailureChoice

set_option autoImplicit false
set_option maxRecDepth 12600
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativePacket
open scoped BigOperators Classical Matrix

noncomputable def sourceHistoryProductAverage {rounds K bits : ℕ} (S : QFHEScheme) (κ L d : ℕ)
    (F : NativeSourceHistoryInputs rounds K bits → ℝ) : ℝ :=
  let W := rspAttemptCoinWidth S κ L bits
  ∑ aux : Fin rounds → Qubits (sourceAuxBlockWidth bits), (∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹) *
    ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
      ∑ b : Fin rounds → Qubits W, (∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹) * F (sourceHistoryOfBlocks S κ L b z aux)

private theorem sourceHistoryProductAverage_mul {rounds K bits : ℕ} (S : QFHEScheme) (κ L d : ℕ)
    (w : ℝ) (F : NativeSourceHistoryInputs rounds K bits → ℝ) :
    sourceHistoryProductAverage S κ L d (fun x => w * F x) = w * sourceHistoryProductAverage S κ L d F := by
  simp only [sourceHistoryProductAverage,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro aux _
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem sourceHistoryProductAverage_sum {A : Type*} [Fintype A] {rounds K bits : ℕ} (S : QFHEScheme) (κ L d : ℕ)
    (F : A → NativeSourceHistoryInputs rounds K bits → ℝ) :
    sourceHistoryProductAverage S κ L d (fun x => ∑ a, F a x) = ∑ a, sourceHistoryProductAverage S κ L d (F a) := by
  let W := rspAttemptCoinWidth S κ L bits
  let u (_ : Fin rounds → Qubits (sourceAuxBlockWidth bits)) := ∏ _ : Fin rounds, ((2 : ℝ)^sourceAuxBlockWidth bits)⁻¹
  let v (z : Fin K → Bool × Option SourceDefectFamily) := ∏ j, sourceTapeEntryWeight K bits d (z j)
  let w (_ : Fin rounds → Qubits W) := ∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹
  let x aux z b (a : A) := F a (sourceHistoryOfBlocks S κ L b z aux)
  have swap {B : Type} [Fintype B] (weight : B → ℝ) (score : B → A → ℝ) :
      (∑ b, weight b * ∑ a, score b a) = ∑ a, ∑ b, weight b * score b a := by
    simpa only [one_mul] using weightedSum_swap weight (fun _ : A => 1) score
  have hInner (aux : Fin rounds → Qubits (sourceAuxBlockWidth bits)) :
      (∑ z, v z * ∑ b, w b * ∑ a, x aux z b a) = ∑ a, ∑ z, v z * ∑ b, w b * x aux z b a := by
    calc
      _ = ∑ z, v z * ∑ a, ∑ b, w b * x aux z b a :=
        Finset.sum_congr rfl (fun z _ => congrArg (v z * ·) (swap w _))
      _ = _ := swap v _
  calc
    _ = ∑ aux, u aux * ∑ a, ∑ z, v z * ∑ b, w b * x aux z b a :=
      Finset.sum_congr rfl (fun aux _ => congrArg (u aux * ·) (hInner aux))
    _ = _ := swap u _

private theorem sourceFailure_twoAuxiliaries {A B C D E : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (u : A → ℝ) (v : B → ℝ) (w : C → ℝ) (r : D → ℝ) (q : E → ℝ)
    (F : A → B → C → D → ℝ) (G : A → B → C → D → E → ℝ)
    (h : ∀ b c d, (∑ a, u a * F a b c d) = ∑ a, u a * ∑ e, q e * G a b c d e) :
    (∑ a, u a * ∑ b, v b * ∑ c, w c * ∑ d, r d * F a b c d) =
      ∑ a, u a * ∑ b, v b * ∑ c, w c * ∑ e, q e * ∑ d, r d * G a b c d e := by
  have hReorder (T : A → B → C → ℝ) :
      (∑ a, u a * ∑ b, v b * ∑ c, w c * T a b c) = ∑ b, v b * ∑ c, w c * ∑ a, u a * T a b c := by
    rw [weightedSum_swap u v]
    exact Finset.sum_congr rfl (fun b _ => congrArg (v b * ·) (weightedSum_swap u w _))
  have hOne (b : B) (c : C) :
      (∑ a, u a * ∑ d, r d * F a b c d) = ∑ a, u a * ∑ e, q e * ∑ d, r d * G a b c d e := by
    calc
      _ = ∑ d, r d * ∑ a, u a * F a b c d := weightedSum_swap u r _
      _ = ∑ d, r d * ∑ a, u a * ∑ e, q e * G a b c d e :=
        Finset.sum_congr rfl (fun d _ => congrArg (r d * ·) (h b c d))
      _ = ∑ a, u a * ∑ d, r d * ∑ e, q e * G a b c d e := weightedSum_swap r u _
      _ = _ := Finset.sum_congr rfl (fun a _ => congrArg (u a * ·) (weightedSum_swap r q _))
  exact (hReorder _).trans ((Finset.sum_congr rfl (fun b _ => congrArg (v b * ·)
    (Finset.sum_congr rfl (fun c _ => congrArg (w c * ·) (hOne b c))))).trans (hReorder _).symm)

/-- The actual keep-failure mass comes from the same conditioned prefix
state as the test-win mass, with the independent finite mixture of the
current preparation questions and the rounded mark probability. -/
theorem sourceHistoryProductAverage_failure {rounds bits : ℕ} (S : QFHEScheme) (reference : Question 9) (right : Bool)
    (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str) (clip : ℕ)
    (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters i.val modes.length d)
    (hFit : ∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let K := modes.length
    let r := (d : ℝ)/(2*K)
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin r) false true
    let q := ((rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits)
    let decode := sourceFirstDecoder code
    let F := NativeSourceHistoryInputs.tagWeight (bits := bits) S reference right P C₀ d κ L modes decode code clip anchor c .keepFailure
    let G := NativeSourceHistoryInputs.counterValue (bits := bits) S reference right P C₀ d κ L modes decode code clip anchor c
    sourceHistoryProductAverage S κ L d F = q * ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
      (if sourceFailureChoiceActive c a then mark * sourceHistoryProductAverage S κ L d
        (G (sourceFailureChoiceEffect S P d κ L modes code anchor i c a)) else 0) := by
  intro K r mark q decode F G
  let W := rspAttemptCoinWidth S κ L bits
  let A := sourceAuxBlockWidth bits
  let u (_ : Fin rounds → Qubits A) := ∏ _ : Fin rounds, ((2 : ℝ)^A)⁻¹
  let v (z : Fin K → Bool × Option SourceDefectFamily) := ∏ j, sourceTapeEntryWeight K bits d (z j)
  let w (_ : Fin rounds → Qubits W) := ∏ _ : Fin rounds, ((2 : ℝ)^W)⁻¹
  let ticket := sourceTapeEntryWeight K bits d
  let draw (_ : Qubits A) := ((2 : ℝ)^A)⁻¹
  let score := sourceHistoryFailureValue (bits := bits) S reference right P C₀ d κ L modes code clip anchor i c
  let scoreAt := sourceHistoryFailureValueAt (bits := bits) S reference right P C₀ d κ L modes code clip anchor i c
  let x (aux : Fin rounds → Qubits A) (z : Fin K → Bool × Option SourceDefectFamily) (b : Fin rounds → Qubits W) :=
    sourceHistoryOfBlocks S κ L b z aux
  let J (s : NativeSourceHistoryInputs rounds K bits) :=
    ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
      (if sourceFailureChoiceActive c a then mark * G (sourceFailureChoiceEffect S P d κ L modes code anchor i c a) s else 0)
  have hChoices (s : NativeSourceHistoryInputs rounds K bits) :
      (∑ fresh : Qubits A, draw fresh * ∑ entry, ticket entry * scoreAt entry
        (fresh ∘ coreWire (tagSampleBits bits) (19+1)) s) = J s := by
    refine (sourceHistoryFailureValueAt_choiceAverage S reference right P C₀ d κ L modes code clip anchor i c s).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    cases sourceFailureChoiceActive c a <;> simp [J] <;> ring
  calc
    _ = ∑ aux, u aux * (q * ∑ z, v z * ∑ b, w b * ∑ entry, ticket entry * score entry (x aux z b)) :=
      Finset.sum_congr rfl (fun aux _ => congrArg (u aux * ·)
        (sourceHistory_keepFailure_coinAndMark S reference right P C₀ d κ L modes code clip hC hd hdK anchor i aux c hFit))
    _ = q * ∑ aux, u aux * ∑ z, v z * ∑ b, w b * ∑ entry, ticket entry * score entry (x aux z b) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
        Finset.sum_congr rfl (fun _ _ => by ring))))
    _ = q * ∑ aux, u aux * ∑ z, v z * ∑ b, w b * ∑ fresh : Qubits A, draw fresh * ∑ entry, ticket entry *
        scoreAt entry (fresh ∘ coreWire (tagSampleBits bits) (19+1)) (x aux z b) := by
      apply congrArg (q * ·)
      exact sourceFailure_twoAuxiliaries u v w ticket draw (fun aux z b entry => score entry (x aux z b))
        (fun aux z b entry fresh => scoreAt entry (fresh ∘ coreWire (tagSampleBits bits) (19+1)) (x aux z b))
        (fun z b entry => sourceHistory_keepFailure_auxAverage S reference right P C₀ d κ L modes code clip anchor i b z c entry)
    _ = q * sourceHistoryProductAverage S κ L d J := by
      exact congrArg (q * ·) (Finset.sum_congr rfl (fun aux _ => congrArg (u aux * ·)
        (Finset.sum_congr rfl (fun z _ => congrArg (v z * ·)
          (Finset.sum_congr rfl (fun b _ => congrArg (w b * ·) (hChoices (x aux z b))))))))
    _ = _ := by
      unfold J
      rw [sourceHistoryProductAverage_sum]
      apply congrArg (q * ·)
      apply Finset.sum_congr rfl
      intro a _
      rw [sourceHistoryProductAverage_mul]
      apply congrArg (sourceFailureChoiceWeight bits a * ·)
      cases h : sourceFailureChoiceActive c a
      · simp [h,sourceHistoryProductAverage]
      · simp only [h,if_true]
        exact sourceHistoryProductAverage_mul S κ L d mark _

/-- The exact next failure rate of the native recorder is the finite
active mixture of physical effects on its original counter event. -/
theorem nativeSourceRecordedFailure_eq_effect {A : Type*} [Fintype A] {rounds bits width : ℕ} (S : QFHEScheme)
    (reference : Question 9) (right : Bool) (P : Prover) (C₀ d κ L : ℕ) (modes : List RSPComputationMode) (code : Str)
    (clip : ℕ) (hC : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ modes.length) (anchor : Fin rounds → Fin 9) (i : Fin rounds)
    (c : SourceCounters i.val modes.length d) (X : NativeMarkedCounterTrajectory width modes.length d)
    (core : Fin P.n ↪ Fin width) (seed : A → NativeSourceHistoryInputs rounds modes.length bits) (w : ℝ)
    (hFit : ∀ (coin : RSPAttemptCoins S κ L bits) (axes : Fin 9 → Axis),
      let msg := rspAttemptFirstPacket (.prepare axes) coin
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ clip) :
    let K := modes.length
    let original := rounds*rspAttemptCoinWidth S κ L bits
    let decode := sourceFirstDecoder code
    let F := NativeSourceHistoryInputs.tagWeight S reference right P C₀ d κ L modes decode code clip anchor c .keepFailure
    let G := NativeSourceHistoryInputs.counterValue S reference right P C₀ d κ L modes decode code clip anchor c
    let mark := FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false true
    (∀ H : NativeSourceHistoryInputs rounds K bits → ℝ,
      w * (∑ a, H (seed a)) = rspFairAverage fun s : Qubits (protectedWidth original rounds bits) =>
        ∑ z : Fin K → Bool × Option SourceDefectFamily, (∏ j, sourceTapeEntryWeight K bits d (z j)) *
          H (NativeSourceHistoryInputs.ofBlocks (List.ofFn (sourceProtectedCoinBlocks original rounds bits s).1)
            (sourceTapeOfEntries z) (sourceProtectedCoinBlocks original rounds bits s).2)) →
    X.tagMass i.val c .keepFailure = w * (∑ a, F (seed a)) →
    (∀ E, (X.counterEffect i.val c core E).re = w * (∑ a, G E (seed a))) →
    X.tagMass i.val c .keepFailure = ((rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits) *
      ∑ a : SourceFailureChoice bits, sourceFailureChoiceWeight bits a *
        (if sourceFailureChoiceActive c a then mark * (X.counterEffect i.val c core
          (sourceFailureChoiceEffect S P d κ L modes code anchor i c a)).re else 0) := by
  intro K original decode F G mark hSeed hTag hEffect
  have hAverage (H : NativeSourceHistoryInputs rounds K bits → ℝ) : w * (∑ a, H (seed a)) =
      sourceHistoryProductAverage S κ L d H := (hSeed H).trans (sourceHistoryInputs_productAverage S κ L d H)
  rw [hTag,hAverage F]
  refine (sourceHistoryProductAverage_failure S reference right P C₀ d κ L modes code clip hC hd hdK anchor i c hFit).trans ?_
  apply congrArg (((rspKeepThreshold C₀ K d bits : ℝ)/(2 : ℝ)^bits) * ·)
  apply Finset.sum_congr rfl
  intro a _
  have hEa := (hEffect (sourceFailureChoiceEffect S P d κ L modes code anchor i c a)).trans (hAverage _)
  rw [hEa]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
