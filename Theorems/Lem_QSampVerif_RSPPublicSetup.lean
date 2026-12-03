import Theorems.Lem_QSampVerif_RSPNextRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Settings needed by the literal source and tag phase. The ordered modes
can include private trap choices. The outer verifier keeps those choices
in its view when constructing this internal encoding. -/
structure RSPPublicSetup where
  calibration : ℕ
  defect : ℕ
  security : ℕ
  depth : ℕ
  bits : ℕ
  side : ℕ
  modes : List RSPComputationMode
  evalCode : Str
  messageCap : ℕ

namespace RSPPublicSetup

def Valid (p : RSPPublicSetup) : Prop :=
  1 ≤ p.calibration ∧ 0 < p.defect ∧ p.defect ≤ p.modes.length ∧
    0 < p.side ∧ p.modes.length = p.side * p.side

def numerals (p : RSPPublicSetup) : Fin 6 → ℕ :=
  ![p.calibration,p.modes.length,p.defect,p.security,p.depth,p.bits]

def fields (p : RSPPublicSetup) : Fin 5 → Str :=
  ![input p.numerals,unary p.side,rspModeWord p.modes,p.evalCode,unary p.messageCap]

def encode (p : RSPPublicSetup) : Str := tup (List.ofFn p.fields)

private theorem numerals_with_tape (p : RSPPublicSetup) (tape : Str) :
    input p.numerals ++ selfDelim tape =
      rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape := by
  simp [input, numerals, rspReplayHeader, List.ofFn_succ, tup, List.append_assoc]

/-- A certified setup generator can use the private verifier view. The
source message program receives the generated setup inside that same view. -/
theorem runtimeInputFromSetup_polytime {setup : Str → Str} (hSetup : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (common tape : Str) (tr : List (Str × Str)),
      setup (V.view common tape tr) = p.encode →
      f (V.view common tape tr) =
        rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
          (V.view common tape tr) := by
  obtain ⟨coins,hCoins,hc⟩ := tupField_polytime (1 : Fin 3)
  choose setupField hPublic hp using (fun j : Fin 5 => tupField_polytime j)
  let field (j : Fin 5) := setupField j ∘ setup
  have hField (j : Fin 5) : PolyTimeComputable (field j) := (hPublic j).comp hSetup
  let header (w : Str) := field 0 w ++ selfDelim (coins w)
  have hHeader : PolyTimeComputable header := (hField 0).append (StringTransducers.selfDelim_polytime.comp hCoins)
  have hId : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits]
    rw [← h]
    exact StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [header w,field 1 w,field 2 w,field 3 w,w],
    tuple_polytime [header,field 1,field 2,field 3,id] ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hHeader
    · exact hField 1
    · exact hField 2
    · exact hField 3
    · exact hId
  · intro V p common tape tr hEncoded
    let w := V.view common tape tr
    let W := tup (tr.flatMap fun p' => [p'.1.take (V.msgBound common), p'.2.take (V.msgBound common)])
    have h₁ : coins w = tape := hc ![common,tape,W]
    have hGetSpec (j : Fin 5) : field j w = p.fields j := by
      change setupField j (setup w) = _
      rw [hEncoded]
      exact hp j p.fields
    have hHeaderSpec : header w = rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape := by
      rw [show header w = field 0 w ++ selfDelim (coins w) from rfl, hGetSpec,h₁]
      exact numerals_with_tape p tape
    change tup [header w,field 1 w,field 2 w,field 3 w,w] = _
    simp only [hHeaderSpec,hGetSpec]
    rfl

/-- Specialization to an already encoded source setup. -/
theorem runtimeInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (tape : Str) (tr : List (Str × Str)),
      f (V.view p.encode tape tr) =
        rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
          (V.view p.encode tape tr) := by
  obtain ⟨setup,hSetup,hs⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨f,hf,hSpec⟩ := runtimeInputFromSetup_polytime hSetup
  refine ⟨f,hf,?_⟩
  intro V p tape tr
  apply hSpec V p p.encode tape tr
  let W := tup (tr.flatMap fun p' => [p'.1.take (V.msgBound p.encode), p'.2.take (V.msgBound p.encode)])
  exact hs ![p.encode,tape,W]

end RSPPublicSetup

end QSampVerif.HNTest
