import Theorems.Lem_QSampVerif_HonestSourceEvalResources
import Theorems.Lem_QSampVerif_HonestSourceEvalReadout

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeEvalProgram NativeProgramEncoding NativeRoundSerializer

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Evaluation is defined everywhere, including undersized results of the
scheme's classical evaluation algorithm. -/
def selectedEval (C : COCircuit) (E : EvalCircuit) : EvalCircuit :=
  if E.N < C.k then dummyEval else E

private theorem rawEvalProgram_congr (n gates reports : ℕ) {E E' : EvalCircuit} (h : E = E')
    (hWidth : E.N ≤ n) (hWidth' : E'.N ≤ n) :
    rawEvalProgram n gates reports E hWidth = rawEvalProgram n gates reports E' hWidth' := by
  subst E'
  rfl

set_option maxHeartbeats 3000000 in
set_option linter.style.haveILetI false in
/-- Fix a scheme and obtain a uniform first-round implementation indexed by
the public security, plaintext bound, and source circuit. It runs on every
generated literal ciphertext packet using the same fixed schedule. -/
theorem uniformFirstRound {S : QFHEScheme} (hS : S.Efficient) :
    ∃ (A : TM2ComputableAux Bool Bool) (alphabet : ∀ k, Fintype (A.tm.Γ k)) (bounds : Request → RoundBounds),
      letI := alphabet
      (∀ d, (bounds d).source = d.circuit) ∧
      (∃ encode : Str → Str, PolyTimeComputable encode ∧ ∀ d,
        encode d.serialInput = serializationInput (bounds d)) ∧
      ∀ d (g x e : Str), g.length = S.genCoins d.security d.level →
        x.length ≤ d.plaintextSize → e.length = S.encCoins d.security x.length →
        let keys := S.gen d.security d.level g
        let ct := S.enc d.security keys.1 x e
        let packet := tup [keys.2, ct]
        let E := selectedEval d.circuit (S.eval keys.2 d.circuit.code ct)
        let b := bounds d
        let P := b.firstStep A
        ∃ hFit : E.N ≤ b.pipeline.data, E.outW.length ≤ b.pipeline.reports ∧
          (∀ z : Qubits (b.width A),
            runLayered P.circ (loadX P.inW (padEnc packet) (zeroState (b.width A))) z ≠ 0 →
            P.outW.map z = List.ofFn (fun i : Fin b.pipeline.reports =>
              ((E.outW[i.val]?).map (z ∘ ((Fin.castLEEmb hFit).trans
                ((dataWire (b.pipeline.layout A)).trans (b.evalBank A))))).getD false)) := by
  obtain ⟨f, hF, hProgram⟩ := packetCompilerWithDummy_polytime hS
  obtain ⟨M⟩ := hF
  let B := FiniteStackAlphabet.normalize M
  letI alphabet : ∀ k, Fintype (B.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet M k
  obtain ⟨source, hC, ⟨publicCode, hPublic, hp⟩, hFit⟩ := schemeBounds_polytime hS
  let bounds (d : Request) := (source d).bounds B
  obtain ⟨encode, hEncode, he⟩ := PublicSource.bounds_polytime B
  refine ⟨B.toTM2ComputableAux, alphabet, bounds, hC,
    ⟨encode ∘ publicCode, hEncode.comp hPublic, fun d => ?_⟩, ?_⟩
  · change encode (publicCode d.serialInput) = _
    rw [hp, he]
  · intro d g x e hg hx he
    dsimp only
    let b := bounds d
    let keys := S.gen d.security d.level g
    let ct := S.enc d.security keys.1 x e
    let E := S.eval keys.2 d.circuit.code ct
    let E' := selectedEval d.circuit E
    let packet := tup [keys.2, ct]
    obtain ⟨hPacket, hWidth, hGates, hReports⟩ := hFit d g x e hg hx he
    change E.N ≤ b.pipeline.data at hWidth
    change E.circ.flatten.length ≤ b.pipeline.gates at hGates
    change E.outW.length ≤ b.pipeline.reports at hReports
    have hWidth' : E'.N ≤ b.pipeline.data := by
      by_cases h : E.N < d.circuit.k
      · rw [show E' = dummyEval from if_pos h]
        exact Nat.zero_le _
      · rw [show E' = E from if_neg h]
        exact hWidth
    have hGates' : E'.circ.flatten.length ≤ b.pipeline.gates := by
      by_cases h : E.N < d.circuit.k
      · rw [show E' = dummyEval from if_pos h]
        exact Nat.zero_le _
      · rw [show E' = E from if_neg h]
        exact hGates
    have hReports' : E'.outW.length ≤ b.pipeline.reports := by
      by_cases h : E.N < d.circuit.k
      · rw [show E' = dummyEval from if_pos h]
        exact Nat.zero_le _
      · rw [show E' = E from if_neg h]
        exact hReports
    refine ⟨hWidth', hReports', fun z hz => ?_⟩
    have hHeader : b.headerCode = header b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit :=
      congrArg (header b.pipeline.data b.pipeline.gates b.pipeline.reports) (hC d)
    have hRaw : f (b.headerCode ++ packet) =
      rawEvalProgram b.pipeline.data b.pipeline.gates b.pipeline.reports E' hWidth' := by
      rw [hHeader]
      change f (compilerInput b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit keys.2 ct) = _
      have he := hProgram b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit keys.2 ct hWidth hGates hReports
      change f (compilerInput b.pipeline.data b.pipeline.gates b.pipeline.reports d.circuit keys.2 ct) =
        if E.N < d.circuit.k then rawEvalProgram b.pipeline.data b.pipeline.gates b.pipeline.reports dummyEval (Nat.zero_le _)
        else rawEvalProgram b.pipeline.data b.pipeline.gates b.pipeline.reports E hWidth at he
      by_cases h : E.N < d.circuit.k
      · rw [if_pos h] at he
        exact he.trans (rawEvalProgram_congr _ _ _ (show E' = dummyEval from if_pos h).symm _ hWidth')
      · rw [if_neg h] at he
        exact he.trans (rawEvalProgram_congr _ _ _ (show E' = E from if_neg h).symm _ hWidth')
    obtain ⟨hTime, hSpace⟩ := (source d).compiler_fits B packet hPacket
    exact firstStep_report B b packet hPacket hTime hSpace E' hWidth' hGates' hRaw z hz

end

end QSampVerif.HonestSourceEval
