import Theorems.Lem_QSampVerif_HNChshDetector
import Theorems.Lem_QSampVerif_NativeFixedReport

set_option autoImplicit false
set_option maxRecDepth 2048

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket

def chshChallengeReply : Str := true :: (chshFirstQuestion false ++ chshFirstQuestion true)

def chshChallengeWidth : ℕ := 1 + 2 * Question.frameWidth 9

private theorem chshChallengeReply_length : chshChallengeReply.length = chshChallengeWidth := by
  simp only [chshChallengeReply, chshChallengeWidth, List.length_cons, List.length_append, chshFirstQuestion_length]
  omega

attribute [irreducible] chshChallengeWidth

abbrev chshAdversaryWidth {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) :=
  chshDetectorWidth first keyCap cipherCap + chshChallengeWidth

private abbrev challengeBank (d : ℕ) : Fin chshChallengeWidth ↪ Fin (d + chshChallengeWidth) :=
  packetWire d chshChallengeWidth

private abbrev challengeWires (d : ℕ) : List (Fin (d + chshChallengeWidth)) := List.ofFn (challengeBank d)

private def challengeMask : Qubits chshChallengeWidth :=
  fun i => chshChallengeReply.getD i.val false

private theorem challengeMask_xmask : xmask (List.finRange chshChallengeWidth) chshChallengeReply = challengeMask := by
  rw [show List.finRange chshChallengeWidth = List.ofFn (Function.Embedding.refl _) from rfl,
    BoundedStackExecution.Padded.xmask_ofFn]
  funext j
  exact Steane.replaceBits_inside _ _ _ j

private def publicWires {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) (key : Bool) :
    List (Fin (chshAdversaryWidth first keyCap cipherCap)) :=
  let w := (chshLiftFirst first).inW.length
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshDetectorWidth first keyCap cipherCap
  let W := if key then keyWires keyCap cipherCap w else cipherWires keyCap cipherCap w
  (W.map (packetWire (chshAuxWidth first.outW) p)).map (coreWire d chshChallengeWidth)

private def challengePreparation {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) :
    Layered (chshAdversaryWidth first keyCap cipherCap) :=
  let d := chshDetectorWidth first keyCap cipherCap
  let data := coreWire (chshAuxWidth first.outW) (chshPacketWidth first keyCap cipherCap)
  Steane.embedCircuit (coreWire d chshChallengeWidth)
    (Steane.embedCircuit data (Steane.embedCircuit (chshOriginalWires first.outW) prep)) ++
    fixedReportCircuit (challengeWires d) chshChallengeReply

def chshChallengeStep {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) :
    RoundStep (chshAdversaryWidth first keyCap cipherCap) where
  inW := publicWires first keyCap cipherCap true
  circ := singletonLayers (challengePreparation first prep keyCap cipherCap)
  outW := challengeWires (chshDetectorWidth first keyCap cipherCap)

def chshDecisionStep {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n)
    (keyCap cipherCap : ℕ) : RoundStep (chshAdversaryWidth first keyCap cipherCap) where
  inW := publicWires first keyCap cipherCap false
  circ := singletonLayers (Steane.embedCircuit (coreWire (chshDetectorWidth first keyCap cipherCap) chshChallengeWidth)
    (chshDetector first second hIn wire keyCap cipherCap))
  outW := [coreWire (chshDetectorWidth first keyCap cipherCap) chshChallengeWidth
    (coreWire (chshAuxWidth first.outW) (chshPacketWidth first keyCap cipherCap) (chshControl first.outW))]

def chshAdversary {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n)
    (prep : Layered n) (keyCap cipherCap : ℕ) : Prover :=
  ⟨chshAdversaryWidth first keyCap cipherCap,
    [chshChallengeStep first prep keyCap cipherCap, chshDecisionStep first second hIn wire keyCap cipherCap]⟩

theorem chshAdversary_valid {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n)
    (prep : Layered n) (keyCap cipherCap : ℕ) : (chshAdversary first second hIn wire prep keyCap cipherCap).Valid := by
  intro s hs
  change s ∈ [chshChallengeStep first prep keyCap cipherCap, chshDecisionStep first second hIn wire keyCap cipherCap] at hs
  rcases List.mem_cons.mp hs with he | he
  · subst s
    let d := chshDetectorWidth first keyCap cipherCap
    have hOut : (challengeWires d).Nodup := List.nodup_ofFn_ofInjective (challengeBank d).injective
    exact ⟨((keyWires_nodup _ _ _).map (packetWire _ _).injective).map (coreWire _ _).injective,
      hOut, singletonLayers_layerOk _⟩
  · have he' := List.mem_singleton.mp he
    subst s
    refine ⟨?_, List.nodup_singleton _, singletonLayers_layerOk _⟩
    exact ((cipherWires_nodup _ _ _).map (packetWire _ _).injective).map (coreWire _ _).injective

theorem chshAdversary_size_le {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n)
    (prep : Layered n) (keyCap cipherCap : ℕ) :
    (chshAdversary first second hIn wire prep keyCap cipherCap).size ≤
      2 * chshAdversaryWidth first keyCap cipherCap + 2 * (keyCap + cipherCap) + chshChallengeWidth +
        numInstr prep + chshDetectorGateBound first second keyCap cipherCap + 1 := by
  let d := chshDetectorWidth first keyCap cipherCap
  have hReport : numInstr (fixedReportCircuit (challengeWires d) chshChallengeReply) ≤
      chshAdversaryWidth first keyCap cipherCap := fixedReportCircuit_numInstr_le (challengeWires d) chshChallengeReply
  have hDetector := chshDetector_numInstr_le first second hIn wire keyCap cipherCap
  have hAppend {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  simp only [chshAdversary, Prover.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chshChallengeStep, chshDecisionStep, publicWires, if_true, Bool.false_eq_true, if_false, challengePreparation,
    keyWires, cipherWires, List.length_map, List.length_ofFn, List.length_cons, List.length_nil,
    singletonLayers_numInstr, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  dsimp only [d] at hReport
  omega

private theorem run_append {m : ℕ} (u v : Layered m) (ψ : QState m) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

private theorem load_nil {n : ℕ} (ψ : QState n) : loadX [] [] ψ = ψ := by
  unfold loadX
  have hx (i : Fin n) : xmask [] [] i = false := rfl
  simp only [hx, Bool.xor_false]

private theorem prepare_run {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) (ek : Str) :
    let P := chshChallengeStep first prep keyCap cipherCap
    let ψ := chshFreshInput first.outW (runLayered prep (zeroState n))
    runLayered P.circ (loadX P.inW (padEnc ek) (zeroState (chshAdversaryWidth first keyCap cipherCap))) =
      withPacket (withPacket ψ (initial keyCap cipherCap (chshLiftFirst first).inW.length ek [])) challengeMask := by
  dsimp only [chshChallengeStep]
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshDetectorWidth first keyCap cipherCap
  let a := chshAuxWidth first.outW
  have hPrep := embed_chshFreshInput first.outW prep [] [] (zeroState n)
  simp only [List.map_nil, load_nil, chshFreshInput_zero] at hPrep
  simp only [publicWires, if_true, challengePreparation]
  rw [singletonLayers_run, ← withPacket_zero d chshChallengeWidth, withPacket_load_core,
    ← withPacket_zero a p, withPacket_load, initial_key]
  simp only [Bool.false_xor]
  rw [run_append, withPacket_embed, withPacket_embed, hPrep, fixedReportCircuit_run]
  rw [show challengeWires d = (List.finRange chshChallengeWidth).map (packetWire d chshChallengeWidth) from by
    change List.ofFn (packetWire d chshChallengeWidth) = _
    rw [show List.finRange chshChallengeWidth = List.ofFn id from rfl, List.map_ofFn]
    rfl, withPacket_load, challengeMask_xmask]
  simp only [Bool.false_xor]

private def fixedAnswer {d : ℕ} : Qubits (challengeWires d).length :=
  fun i => chshChallengeReply.getD i.val false

private theorem fixedAnswer_ofFn (d : ℕ) : List.ofFn (fixedAnswer (d := d)) = chshChallengeReply := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, chshChallengeReply_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp [fixedAnswer, List.getD_eq_getElem?_getD, hj]

theorem chshChallengeStep_sends {n : ℕ} (first : RoundStep n) (prep : Layered n) (keyCap cipherCap : ℕ) :
    SendsChosenQuestions (chshChallengeStep first prep keyCap cipherCap) (fun _ => chshFirstQuestion) := by
  classical
  intro ek a h
  let d := chshDetectorWidth first keyCap cipherCap
  let w := (chshLiftFirst first).inW.length
  let ψ := withPacket (chshFreshInput first.outW (runLayered prep (zeroState n)))
    (initial keyCap cipherCap w ek [])
  rw [prepare_run first prep keyCap cipherCap ek] at h
  have hl : project (challengeWires d) a (withPacket ψ challengeMask) ≠ 0 := h
  have hp := project_fixedPacket (p := chshChallengeWidth) ψ chshChallengeReply a
  have ha : a = fixedAnswer (d := d) := by
    by_contra hne
    exact hl (hp.trans (if_neg hne))
  rw [ha]
  exact fixedAnswer_ofFn d

private theorem chshDecisionStep_run {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n)
    (hHead : second.outW.head? = some wire) (ψ : QState n) {keyCap cipherCap : ℕ} (ek ct : Str)
    (hKey : ek.length ≤ keyCap) (hCT : ct.length ≤ cipherCap) :
    let w := (chshLiftFirst first).inW.length
    let ξ := withPacket (chshFreshInput first.outW ψ) (initial keyCap cipherCap w ek [])
    finalResponseOne (chshDecisionStep first second hIn wire keyCap cipherCap) ct
      (withPacket ξ challengeMask) = chshPacketValue first second ψ ek ct := by
  dsimp only [chshDecisionStep]
  rw [finalResponseOne_singleton]
  simp only [publicWires, Bool.false_eq_true, if_false]
  rw [singletonLayers_run, withPacket_load_core, withPacket_load, initial_add_cipher, withPacket_embed]
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshDetectorWidth first keyCap cipherCap
  let a := chshAuxWidth first.outW
  let D := chshDetector first second hIn wire keyCap cipherCap
  let φ := withPacket (chshFreshInput first.outW ψ) (initial keyCap cipherCap (chshLiftFirst first).inW.length ek ct)
  let i := coreWire a p (chshControl first.outW)
  change (∑ x : Qubits (d + chshChallengeWidth), if (x ∘ coreWire d chshChallengeWidth) i then
    ‖withPacket (runLayered D φ) challengeMask x‖ ^ 2 else 0) = _
  rw [withPacket_event _ _ (fun x : Qubits d => x i)]
  exact chshDetector_event first second hIn wire hHead ψ ek ct hKey hCT

theorem chshAdversary_packetValue {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n)
    (hHead : second.outW.head? = some wire) (prep : Layered n) {keyCap cipherCap : ℕ} (ek ct : Str)
    (hKey : ek.length ≤ keyCap) (hCT : ct.length ≤ cipherCap) :
    let p := chshChallengeStep first prep keyCap cipherCap
    let q := chshDecisionStep first second hIn wire keyCap cipherCap
    (∑ a : Qubits p.outW.length, finalResponseOne q ct
      (project p.outW a (runLayered p.circ (loadX p.inW (padEnc ek) (zeroState (chshAdversaryWidth first keyCap cipherCap)))))) =
      chshPacketValue first second (runLayered prep (zeroState n)) ek ct := by
  classical
  dsimp only
  let d := chshDetectorWidth first keyCap cipherCap
  let w := (chshLiftFirst first).inW.length
  let ψ := withPacket (chshFreshInput first.outW (runLayered prep (zeroState n))) (initial keyCap cipherCap w ek [])
  let q := chshDecisionStep first second hIn wire keyCap cipherCap
  rw [prepare_run first prep keyCap cipherCap ek]
  change (∑ a : Qubits (challengeWires d).length,
    finalResponseOne q ct (project (challengeWires d) a (withPacket ψ challengeMask))) = _
  rw [Finset.sum_eq_single (fixedAnswer (d := d))]
  · have hp := project_fixedPacket (p := chshChallengeWidth) ψ chshChallengeReply (fixedAnswer (d := d))
    rw [show project (challengeWires d) (fixedAnswer (d := d)) (withPacket ψ challengeMask) = _ from
      hp.trans (if_pos rfl)]
    exact chshDecisionStep_run first second hIn wire hHead _ ek ct hKey hCT
  · intro a _ ha
    have hp := project_fixedPacket (p := chshChallengeWidth) ψ chshChallengeReply a
    rw [show project (challengeWires d) a (withPacket ψ challengeMask) = 0 from hp.trans (if_neg ha)]
    exact finalResponseOne_zero_input q ct
  · simp

/-- Actual IND-CPA security controls the compiled CHSH effect for every input
that can be prepared by a bounded native circuit without quantum advice. -/
theorem cliffordChshHiding_native {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (hIn : first.inW.Nodup) (wire : Fin n) (hHead : second.outW.head? = some wire)
    (prep : Layered n) (keyCap cipherCap : ℕ)
    (hCaps : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (b : Bool),
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ keyCap ∧ (S.enc κ keys.1 (chshFirstQuestion b) (List.ofFn e)).length ≤ cipherCap)
    (σ η : ℝ) (hSize : ((chshAdversary first second hIn wire prep keyCap cipherCap).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    CliffordChshHiding S κ L first second (runLayered prep (zeroState n)) η := by
  refine cliffordChshHiding_of_challenge S κ L first second _ (chshChallengeStep first prep keyCap cipherCap)
    (chshDecisionStep first second hIn wire keyCap cipherCap) (chshChallengeStep_sends first prep keyCap cipherCap)
    ?_ (chshAdversary_valid first second hIn wire prep keyCap cipherCap) σ η hSize hSecure
  intro g e b
  obtain ⟨hk, hc⟩ := hCaps g e b
  exact chshAdversary_packetValue first second hIn wire hHead prep _ _ hk hc

end QSampVerif.HNTest
