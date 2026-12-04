import Theorems.Lem_QSampVerif_NativeSourceTapeComparison
import Theorems.Lem_QSampVerif_NativeSourceTapeAcceptanceFlag
import Theorems.Lem_QSampVerif_NativePublicRetainedResponse

set_option autoImplicit false
set_option maxHeartbeats 1750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- A ciphertext continuation preserves the original quantum stage and
computes the common acceptance bit on clean scratch after replay. -/
def nativeSourceFlaggedSuffix {m : ℕ} (G : Layered m) (tests : List (Fin m × Bool)) :
    Layered (m+(3+(tests.length+2))) :=
  Steane.embedCircuit (coreWire m (3+(tests.length+2))) G ++ NativeLiteralMatch.circuit (nativeSourceAcceptanceLayout tests)

theorem nativeSourceFlaggedSuffix_size {m : ℕ} (G : Layered m) (tests : List (Fin m × Bool)) :
    numInstr (nativeSourceFlaggedSuffix G tests) ≤ numInstr G+(2+35*(126*(tests.length+1)+92)) := by
  have hAppend {n : ℕ} (a b : Layered n) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
  rw [nativeSourceFlaggedSuffix,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_left (nativeSourceAcceptanceFlag_size tests) _

/-- The one-bit measurement in the placed IND-CPA prover gives the
full guarded acceptance of the physical source suffix on every
original encrypted reply, with every raw branch counted once. -/
theorem nativePlacedSourceBranchValue_eq_guarded {n m : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (K C : ℕ) (G : Layered m) (tests : List (Fin m × Bool)) (ek ct : Str) :
    let E := coreWire m (3+(tests.length+2))
    let sink := (nativeSourceAcceptanceLayout tests).target
    let e := nativePlacedSourceBodyCore first prep (core.trans E) sink K C
    let msg := padEnc (tup [ek,ct])
    let φ := Steane.onRegister core (runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n))))
    let out := first.outW.map core
    nativePublicSourceBranchValue first prep (core.trans E) sink K C
      (Steane.embedCircuit e (nativeSourceFlaggedSuffix G tests)) (e sink) ek ct =
      ∑ raw : Qubits out.length, ∑ x : Qubits m, if tests.all (fun p => x p.1 == p.2) then
        ‖runLayered G (project out raw φ) x‖^2 else 0 := by
  intro E sink e msg φ out
  let work := 3+(tests.length+2)
  let W := nativeSourceFlaggedSuffix G tests
  let φ₀ := runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n)))
  have hOut : first.outW.map (core.trans E) = out.map E := by
    simp only [out,List.map_map,Function.comp_def]
    rfl
  rw [nativePlacedSourceBranchValue_eq_body,← Steane.onRegister_comp core E φ₀,hOut]
  let value (r : Qubits (out.map E).length) := ∑ x : Qubits (m+work), if x sink then
    ‖runLayered W (project (out.map E) r (Steane.onRegister E φ)) x‖^2 else 0
  change (∑ r, value r) = _
  rw [← (placedFirstReplyEquiv out E).sum_comp value]
  apply Finset.sum_congr rfl
  intro raw _
  have hRun : runLayered W (project (out.map E) (placedFirstReplyEquiv out E raw) (Steane.onRegister E φ)) =
      runLayered (NativeLiteralMatch.circuit (nativeSourceAcceptanceLayout tests))
        (withPacket (runLayered G (project out raw φ)) (fun _ : Fin work => false)) := by
    rw [project_placedFirstReply]
    change runLayered (Steane.embedCircuit E G ++ NativeLiteralMatch.circuit (nativeSourceAcceptanceLayout tests))
      (Steane.onRegister E (project out raw φ)) = _
    rw [show ∀ U V : Layered (m+work), ∀ ψ : QState (m+work),
      runLayered (U++V) ψ = runLayered V (runLayered U ψ) from fun _ _ _ => List.foldl_append ..,
      Steane.run_onRegister]
    exact congrArg (runLayered (NativeLiteralMatch.circuit (nativeSourceAcceptanceLayout tests)))
      (Steane.withPacket_zero_onRegister (p := work) (runLayered G (project out raw φ))).symm
  unfold value
  rw [hRun]
  exact nativeSourceAcceptanceFlag_event tests (runLayered G (project out raw φ))

/-- The guarded physical ciphertext probability, with the original
first-response projections and a common continuation for both plaintexts. -/
noncomputable def nativeSourceGuardedWordValue {n m : ℕ} (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (G : PublicSourceResidualWord → Layered m) (tests : List (Fin m × Bool))
    (word : PublicSourceResidualWord) (q : Question 9) : ℝ :=
  ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
    let keys := S.gen κ L (List.ofFn g)
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
      let msg := padEnc (tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)])
      let φ := Steane.onRegister core (runLayered first.circ (loadX first.inW msg (runLayered prep (zeroState n))))
      ∑ raw : Qubits (first.outW.map core).length, ∑ x : Qubits m,
        if tests.all (fun p => x p.1 == p.2) then ‖runLayered (G word) (project (first.outW.map core) raw φ) x‖^2 else 0

/-- IND-CPA applies directly to the actual guarded physical Born sum.
The same ciphertext continuation contains all earlier raw histories,
all deferred phase predicates, and the original terminal readout. -/
theorem nativePlacedSourceGuardedResidual_abs_le {n m : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
    (G : PublicSourceResidualWord → Layered m) (tests : List (Fin m × Bool))
    (axes : SourceAxisRequest) (reference : Question 9) (hRef : reference.jointSize ≤ 3) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let E := coreWire m (3+(tests.length+2))
    let sink := (nativeSourceAcceptanceLayout tests).target
    let base := nativePublicSourceBase first prep (core.trans E) sink
    let value := nativeSourceGuardedWordValue S κ L first prep core G tests
    (∀ word, ((2*base.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
      numInstr (G word)+(2+35*(126*(tests.length+1)+92))+first.outW.length+numInstr (responseAny base.first K C)+1 : ℕ) : ℝ) ≤ σ) →
    |publicSourceResidualScore value axes reference| ≤ 20*η := by
  intro E sink base value hSize
  let W (word : PublicSourceResidualWord) := nativeSourceFlaggedSuffix (G word) tests
  let e := nativePlacedSourceBodyCore first prep (core.trans E) sink K C
  let actual := nativePlacedSourceWordValue S κ L K C first prep (core.trans E) sink (fun w => Steane.embedCircuit e (W w)) (e sink)
  have hExact : actual = value := by
    funext w q
    unfold actual nativePlacedSourceWordValue value nativeSourceGuardedWordValue
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    change ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * _ =
      ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * _
    apply congrArg (fun v : ℝ => ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * v)
    apply Finset.sum_congr rfl
    intro c _
    exact nativePlacedSourceBranchValue_eq_guarded first prep core K C (G w) tests (S.gen κ L (List.ofFn g)).2
      (S.enc κ (S.gen κ L (List.ofFn g)).1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c))
  rw [← hExact]
  apply nativePlacedSourceResidual_of_ambientCircuit_abs_le S κ L K C first prep (core.trans E) sink W axes reference hRef σ η hCap _ hSecure
  intro w
  refine le_trans ?_ (hSize w)
  have h := nativeSourceFlaggedSuffix_size (G w) tests
  change numInstr (W w) ≤ _ at h
  exact_mod_cast (show (2*base.dataSize K C+2*(K+C)+3*(1+2*Question.frameWidth 9)+numInstr prep+
    numInstr (W w)+first.outW.length+numInstr (responseAny base.first K C)+1 : ℕ) ≤ _ from by omega)

end QSampVerif.HNTest.NativeLabel
