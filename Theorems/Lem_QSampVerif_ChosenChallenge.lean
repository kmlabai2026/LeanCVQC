import Definitions.Def_QSampVerif_IsSubexpQFHE
import Theorems.Lem_QSampVerif_InteractionProbabilities

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- The decoded final bit probability of a response circuit on one message and an incoming
unnormalized state. The output measurement may also retain other classical bits. -/
noncomputable def finalResponseOne {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) : ℝ :=
  ∑ a : Qubits s.outW.length,
    (∑ y, ‖project s.outW a (runLayered s.circ (loadX s.inW (padEnc m) ψ)) y‖ ^ 2) *
      if (List.ofFn a).head?.getD false = true then 1 else 0

private theorem challenge_lengths (m₀ m₁ : Str) (h : m₀.length = m₁.length) :
    (m₀ ++ m₁).length / 2 = m₀.length ∧ (m₀ ++ m₁).length % 2 = 0 := by
  simp only [List.length_append, ← h]
  omega

private theorem cpaCoins_challenge (S : QFHEScheme) (κ : ℕ) (sent m₀ m₁ : Str)
    (h : m₀.length = m₁.length) :
    cpaCoins S κ [(sent, true :: (m₀ ++ m₁))] = S.encCoins κ m₀.length := by
  obtain ⟨hHalf, hEven⟩ := challenge_lengths m₀ m₁ h
  simp only [List.length_append] at hHalf hEven
  simp [cpaCoins, hHalf, hEven]

private theorem cpaMsg_challenge (S : QFHEScheme) (κ : ℕ) (sk ek : Str) (b : Bool) (sent m₀ m₁ e : Str)
    (h : m₀.length = m₁.length) :
    cpaMsg S κ sk ek b [(sent, true :: (m₀ ++ m₁))] e = S.enc κ sk (if b then m₁ else m₀) e := by
  obtain ⟨hHalf, hEven⟩ := challenge_lengths m₀ m₁ h
  simp only [List.length_append] at hHalf hEven
  cases b <;> simp [cpaMsg, hHalf, hEven]

private theorem sum_coin_words_eq {d e : ℕ} (h : d = e) (f : Str → ℝ) :
    (∑ c : Qubits d, f (List.ofFn c)) = ∑ c : Qubits e, f (List.ofFn c) := by
  subst e
  rfl

/-- One challenge round in the pinned IND-CPA experiment runs the final circuit on a fresh
encryption of the selected question, with its incoming quantum state unmodified. That state
may include the joint input and auxiliary workspace prepared with the first reply. -/
theorem runFrom_chosenChallenge {n : ℕ} (S : QFHEScheme) (κ : ℕ) (sk ek : Str) (b : Bool)
    (first final : RoundStep n) (sent m₀ m₁ : Str) (h : m₀.length = m₁.length) (ψ : QState n) :
    runFrom (cpaChallenger S κ sk ek b) ⟨n, [first, final]⟩ (some [true])
      1 1 [(sent, true :: (m₀ ++ m₁))] ψ =
      ((2 : ℝ) ^ S.encCoins κ m₀.length)⁻¹ *
        ∑ e : Qubits (S.encCoins κ m₀.length),
          finalResponseOne final (S.enc κ sk (if b then m₁ else m₀) (List.ofFn e)) ψ := by
  rw [runFrom]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, runFrom]
  simp only [cpaChallenger, cpaMsg_challenge S κ sk ek b sent m₀ m₁ _ h, List.singleton_append,
    List.getLast?_cons_cons, List.getLast?_singleton, Option.bind_some, Option.some.injEq, List.cons.injEq,
    and_true]
  let w (e : Str) := finalResponseOne final (S.enc κ sk (if b then m₁ else m₀) e) ψ
  change ((2 : ℝ) ^ cpaCoins S κ [(sent, true :: (m₀ ++ m₁))])⁻¹ *
    (∑ e : Qubits (cpaCoins S κ [(sent, true :: (m₀ ++ m₁))]), w (List.ofFn e)) = _
  rw [sum_coin_words_eq (cpaCoins_challenge S κ sent m₀ m₁ h) w, cpaCoins_challenge S κ sent m₀ m₁ h]

private theorem runFrom_zero_input (A : ClassicalParty) (P : Prover) (z : Option Str)
    (i k : ℕ) (tr : List (Str × Str)) : runFrom A P z i k tr 0 = 0 := by
  have hSum := runFrom_hasSum A P i k tr 0
  have hAll : HasSum (fun z => runFrom A P z i k tr 0) 0 := by simpa [bornWeight] using hSum
  have hNonneg z' := runFrom_nonneg A P z' i k tr 0
  have h := hAll.summable.sum_le_tsum {z} (fun z' _ => hNonneg z')
  simp only [Finset.sum_singleton, hAll.tsum_eq] at h
  exact le_antisymm h (hNonneg z)

private theorem finalResponseOne_zero_input {n : ℕ} (s : RoundStep n) (m : Str) :
    finalResponseOne s m 0 = 0 := by
  have hAll := bornWeight_sum_project s.outW (runLayered s.circ (loadX s.inW (padEnc m) 0))
  have hEval : bornWeight (runLayered s.circ (loadX s.inW (padEnc m) 0)) = bornWeight (loadX s.inW (padEnc m) 0) :=
    runLayered_preserves_born_weight _ _
  rw [hEval, bornWeight_loadX] at hAll
  have hZero : bornWeight (0 : QState n) = 0 := by simp [bornWeight]
  rw [hZero] at hAll
  have hEach := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hAll
  unfold finalResponseOne
  refine Finset.sum_eq_zero fun a ha => ?_
  exact mul_eq_zero.mpr (Or.inl (hEach a ha))

/-- Quantum branches with nonzero weight send a well-formed tagged pair of questions. -/
def SendsChosenQuestions {n : ℕ} (s : RoundStep n) (question : Qubits s.outW.length → Bool → Str) : Prop :=
  ∀ (ek : Str) (a : Qubits s.outW.length),
    project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState n))) ≠ 0 →
      List.ofFn a = true :: (question a false ++ question a true)

/-- Recover the two fixed-width questions from the prover's first report. -/
def questionsFromReport (ℓ : ℕ) (reply : Str) (b : Bool) : Str :=
  if b then reply.tail.drop ℓ else reply.tail.take ℓ

theorem questionsFromReport_length {n ℓ : ℕ} (a : Qubits n) (hn : n = 2 * ℓ + 1) (b : Bool) :
    (questionsFromReport ℓ (List.ofFn a) b).length = ℓ := by
  cases b <;> simp [questionsFromReport, hn] <;> omega

/-- A fixed first bit ensures that the first circuit issues a challenge carrying
the two questions recovered from its measurement report. -/
theorem sendsChosenQuestions_of_fixed_tag {n ℓ : ℕ} (s : RoundStep n)
    (hTag : ∀ ek a, project s.outW a (runLayered s.circ (loadX s.inW (padEnc ek) (zeroState n))) ≠ 0 →
      (List.ofFn a).head? = some true) :
    SendsChosenQuestions s (fun a => questionsFromReport ℓ (List.ofFn a)) := by
  intro ek a hLive
  have ht := hTag ek a hLive
  cases hReply : List.ofFn a with
  | nil => simp [hReply] at ht
  | cons b tail =>
    have hTrue : b = true := by simpa [hReply] using ht
    subst b
    simp [hReply, questionsFromReport]

/-- The probability of producing a final bit in the two-round chosen-question experiment,
including the physical key generation and every first-round measurement branch. -/
noncomputable def chosenQuestionAccept {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first final : RoundStep n) (question : Qubits first.outW.length → Bool → Str) (b : Bool) : ℝ :=
  ((2 : ℝ) ^ S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let (sk, ek) := S.gen κ L (List.ofFn g)
    let initial := runLayered first.circ (loadX first.inW (padEnc ek) (zeroState n))
    ∑ a : Qubits first.outW.length,
      ((2 : ℝ) ^ S.encCoins κ ℓ)⁻¹ * ∑ e : Qubits (S.encCoins κ ℓ),
        finalResponseOne final (S.enc κ sk (question a b) (List.ofFn e)) (project first.outW a initial)

/-- A circuit that first supplies its two questions and then finishes from the challenger’s
ciphertext realizes the same outcome-forgotten experiment as IND-CPA. The response register may
encode a random pair of questions and remain entangled with the continuation's memory. -/
theorem cpaAccept_eq_chosenQuestionAccept {n : ℕ} (S : QFHEScheme) (κ L ℓ : ℕ)
    (first final : RoundStep n) (question : Qubits first.outW.length → Bool → Str)
    (hFirst : SendsChosenQuestions first question)
    (hLen : ∀ a b, (question a b).length = ℓ) (b : Bool) :
    cpaAccept S κ L ⟨n, [first, final]⟩ b = chosenQuestionAccept S κ L ℓ first final question b := by
  unfold cpaAccept chosenQuestionAccept
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let keys := S.gen κ L (List.ofFn g)
  change runParty (cpaChallenger S κ keys.1 keys.2 b) ⟨n, [first, final]⟩
      2 (some [true]) = _
  unfold runParty
  rw [runFrom]
  simp only [cpaChallenger, cpaCoins, cpaMsg, List.getLast?_nil, List.getElem?_cons_zero, pow_zero, inv_one, one_mul]
  change (∑ _ : Qubits 0, ∑ a : Qubits first.outW.length,
    runFrom (cpaChallenger S κ keys.1 keys.2 b) ⟨n, [first, final]⟩ (some [true])
      1 1 [(keys.2, List.ofFn a)]
      (project first.outW a (runLayered first.circ (loadX first.inW (padEnc keys.2) (zeroState n))))) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_nsmul]
  apply Finset.sum_congr rfl
  intro a _
  let ψ := project first.outW a (runLayered first.circ (loadX first.inW (padEnc keys.2) (zeroState n)))
  change runFrom (cpaChallenger S κ keys.1 keys.2 b) ⟨n, [first, final]⟩ (some [true])
    1 1 [(keys.2, List.ofFn a)] ψ = (2 ^ S.encCoins κ ℓ : ℝ)⁻¹ *
      ∑ e : Qubits (S.encCoins κ ℓ), finalResponseOne final (S.enc κ keys.1 (question a b) (List.ofFn e)) ψ
  by_cases hψ : ψ = 0
  · simp only [hψ, runFrom_zero_input, finalResponseOne_zero_input, Finset.sum_const_zero, mul_zero]
  · rw [hFirst keys.2 a hψ]
    have hPair : (question a false).length = (question a true).length := (hLen a false).trans (hLen a true).symm
    rw [runFrom_chosenChallenge S κ keys.1 keys.2 b first final keys.2
      (question a false) (question a true) hPair ψ]
    let w (e : Str) := finalResponseOne final (S.enc κ keys.1 (if b then question a true else question a false) e) ψ
    change ((2 : ℝ) ^ S.encCoins κ (question a false).length)⁻¹ *
      (∑ e : Qubits (S.encCoins κ (question a false).length), w (List.ofFn e)) = _
    rw [sum_coin_words_eq (congrArg (S.encCoins κ) (hLen a false)) w, hLen]
    cases b <;> rfl

/-- The hiding bound for a two-round preparation and response circuit in the published
finite prover model. Only public ciphertexts enter the final circuit. -/
theorem chosenQuestion_hiding {S : QFHEScheme} {n : ℕ} (κ L ℓ : ℕ)
    (first final : RoundStep n) (question : Qubits first.outW.length → Bool → Str)
    (hFirst : SendsChosenQuestions first question)
    (hLen : ∀ a b, (question a b).length = ℓ)
    (hValid : (⟨n, [first, final]⟩ : Prover).Valid) (σ η : ℝ)
    (hSize : ((⟨n, [first, final]⟩ : Prover).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    |chosenQuestionAccept S κ L ℓ first final question false -
      chosenQuestionAccept S κ L ℓ first final question true| ≤ η := by
  rw [← cpaAccept_eq_chosenQuestionAccept S κ L ℓ first final question hFirst hLen false,
    ← cpaAccept_eq_chosenQuestionAccept S κ L ℓ first final question hFirst hLen true]
  exact hSecure _ hValid hSize

end QSampVerif
