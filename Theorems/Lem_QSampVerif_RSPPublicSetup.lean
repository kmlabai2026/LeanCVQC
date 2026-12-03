import Theorems.Lem_QSampVerif_RSPNextRuntime

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Public data needed by the literal source and tag phase. The message cap
includes both the homomorphic first packet and the tag round. -/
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

/-- Add the private view fields to the compiled public source setup. The
whole operation only parses and repacks the ordinary verifier view. -/
theorem runtimeInput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (V : ClassicalVerifier) (p : RSPPublicSetup) (tape : Str) (tr : List (Str × Str)),
      f (V.view p.encode tape tr) =
        rspVerifierRuntimeInput p.calibration p.defect p.security p.depth p.bits p.side p.modes tape p.evalCode
          (V.view p.encode tape tr) := by
  choose get hGet hg using (fun j : Fin 3 => tupField_polytime j)
  choose setupField hPublic hp using (fun j : Fin 5 => tupField_polytime j)
  let field (j : Fin 5) := setupField j ∘ get 0
  have hField (j : Fin 5) : PolyTimeComputable (field j) := (hPublic j).comp (hGet 0)
  let header (w : Str) := field 0 w ++ selfDelim (get 1 w)
  have hHeader : PolyTimeComputable header := (hField 0).append (StringTransducers.selfDelim_polytime.comp (hGet 1))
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
  · intro V p tape tr
    let w := V.view p.encode tape tr
    let W := tup (tr.flatMap fun p' => [p'.1.take (V.msgBound p.encode), p'.2.take (V.msgBound p.encode)])
    have h₀ : get 0 w = p.encode := hg 0 ![p.encode,tape,W]
    have h₁ : get 1 w = tape := hg 1 ![p.encode,tape,W]
    have hGetSpec (j : Fin 5) : field j w = p.fields j := by
      change setupField j (get 0 w) = _
      rw [h₀]
      exact hp j p.fields
    have hHeaderSpec : header w = rspReplayHeader p.calibration p.modes.length p.defect p.security p.depth p.bits tape := by
      rw [show header w = field 0 w ++ selfDelim (get 1 w) from rfl, hGetSpec,h₁]
      exact numerals_with_tape p tape
    change tup [header w,field 1 w,field 2 w,field 3 w,w] = _
    simp only [hHeaderSpec,hGetSpec]
    rfl

end RSPPublicSetup

end QSampVerif.HNTest
