import Theorems.Lem_QSampVerif_ProtocolFourDistillationHorizon
import Theorems.Lem_QSampVerif_ProtocolPreparationRevealCap
import Theorems.Lem_QSampVerif_ProtocolPreparationReadout
import Theorems.Lem_QSampVerif_NativeSharedPipelineBounds

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif

open QAlgorithms.Complexity NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

def protocolFourGateSlots (lam : ℕ) (C : TargetCircuit) : ℕ :=
  195*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))

def protocolFourReportSlots (lam : ℕ) (C : TargetCircuit) : ℕ :=
  3*32*(3*7^Nat.clog 3 ((protocolScale lam C.encode.length)^3))

/-- The widest four-ary bundle is the 32-endpoint gadget. The shared
capacity also covers the 195 gate groups of the CCZ syndrome round. -/
theorem protocolFourSlots_fit (lam : ℕ) (C : TargetCircuit) (k : PreparationTreeKind) :
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    6*k.resourceRows v ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows v ≤ protocolFourReportSlots lam C := by
  intro v
  have h : k.logicalWires ≤ 32 := by cases k <;> decide
  have hw : k.resourceRows v ≤ 32*(3*7^v) := Nat.mul_le_mul_right _ h
  constructor
  · change 6*k.resourceRows v ≤ 195*(3*7^v)
    calc
      6*k.resourceRows v ≤ 6*(32*(3*7^v)) := Nat.mul_le_mul_left _ hw
      _ = (6*32)*(3*7^v) := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · change 3*k.resourceRows v ≤ 3*32*(3*7^v)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hw

attribute [local irreducible] protocolScale

/-- Serialize the public core, gate slots, report slots and number of
rounds in the input format of the shared Eval bounds compiler. -/
theorem protocolFourDistillationSizes_polytime (core : ℕ → TargetCircuit → ℕ)
    {width : Str → Str} (hWidth : PolyTimeComputable width)
    (hCore : ∀ lam C, width (commonInput lam C) = unary (core lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C, f (commonInput lam C) = input (![core lam C,protocolFourGateSlots lam C,
        protocolFourReportSlots lam C,protocolFourDistillationRounds lam C] : Fin 4 → ℕ) := by
  obtain ⟨header,hHeader,hb⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨block,hBlock,hc⟩ := tupField_polytime (0 : Fin 4)
  obtain ⟨rounds,hRounds,hr⟩ := protocolFourDistillationRounds_polytime
  obtain ⟨gates,hGates,hg⟩ := mul (constant 195) (mul (constant 3) (argument (0 : Fin 1)))
  obtain ⟨reports,hReports,hs⟩ := mul (constant (3*32)) (mul (constant 3) (argument (0 : Fin 1)))
  let b := selfDelim ∘ block ∘ header
  have hB : PolyTimeComputable b := StringTransducers.selfDelim_polytime.comp (hBlock.comp hHeader)
  let fs := [width,gates ∘ b,reports ∘ b,rounds]
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hWidth
    · exact hGates.comp hB
    · exact hReports.comp hB
    · exact hRounds
  intro lam C
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hBlock' : block (preparationTapeHeader μ) = unary (7^v) :=
    hc ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hIn : input (![7^v] : Fin 1 → ℕ) = selfDelim (unary (7^v)) := by simp [input,tup]
  have hB' : b x = input (![7^v] : Fin 1 → ℕ) := by
    change selfDelim (block (header x)) = _
    have he : header x = preparationTapeHeader μ := hb lam C
    rw [he,hBlock',hIn]
  change tup [width x,gates (b x),reports (b x),rounds x] = _
  rw [hCore,hB',hg,hs,hr]
  rfl

/-- The verifier's extra message capacity covers the real-copy reveal,
the literal framed Eval command and the full padded reply word. -/
theorem protocolFourDistillationSuffixCap_polytime (core : ℕ → TargetCircuit → ℕ)
    {width : Str → Str} (hWidth : PolyTimeComputable width)
    (hCore : ∀ lam C, width (commonInput lam C) = unary (core lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C, f (commonInput lam C) =
        unary (protocolPreparationRevealCap lam C+
          sharedEvalInputSize (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)+
          protocolFourReportSlots lam C) := by
  obtain ⟨sizes,hSizes,hs⟩ := protocolFourDistillationSizes_polytime core hWidth hCore
  obtain ⟨reveal,hReveal,hr⟩ := protocolPreparationRevealCap_polytime
  let n := argument (0 : Fin 4)
  let gates := argument (1 : Fin 4)
  let reports := argument (2 : Fin 4)
  let bank := add (mul gates (add (constant 5) (add n n))) (mul reports n)
  obtain ⟨suffix,hSuffix,hf⟩ := add (add (mul (constant 2) bank) (constant 2)) reports
  refine ⟨fun w => reveal w ++ suffix (sizes w),hReveal.append (hSuffix.comp hSizes),?_⟩
  intro lam C
  change reveal (commonInput lam C) ++ suffix (sizes (commonInput lam C)) = _
  rw [hr,hs,hf]
  change unary (protocolPreparationRevealCap lam C) ++
    unary (sharedEvalInputSize (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)+
      protocolFourReportSlots lam C) = _
  let a := protocolPreparationRevealCap lam C
  let b := sharedEvalInputSize (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
  let c := protocolFourReportSlots lam C
  have hSum : unary a ++ unary (b+c) = unary (a+(b+c)) := (List.replicate_add a (b+c) true).symm
  change unary a ++ unary (b+c) = unary (a+b+c)
  rw [hSum,Nat.add_assoc]

end QSampVerif
