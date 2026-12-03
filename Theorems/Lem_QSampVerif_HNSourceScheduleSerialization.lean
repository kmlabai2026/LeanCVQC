import Theorems.Lem_QSampVerif_HNSourceSchedule
import Theorems.Lem_QSampVerif_HonestSourceEvalSerialization

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution
open NativeRoundSerializer UnaryTupleArithmetic HonestSourceEval NativeEvalProgram

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

private theorem constantCode (code : Str) : PolyTimeComputable (fun _ : Str => code) := by
  convert StringTransducers.rewriteBits_polytime code [] (fun _ => []) using 1
  funext w
  simp [StringTransducers.rewriteBits]

private theorem attachedFirst_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds,
      f (serializationInput d) = roundCode (attachedFirst A d capacity) := by
  obtain ⟨build, hBuild, hb⟩ := firstStep_polytime A
  obtain ⟨move, hMove, hm⟩ := offsetRoundCode_polytime
  refine ⟨fun w => move (tup [unary 0, build w]), hMove.comp ((constantCode _).tup2 hBuild), ?_⟩
  intro d
  have hFit : 0 + d.width A ≤ scheduleWidth A d capacity := by
    rw [Nat.zero_add]
    exact Nat.le_add_right _ _
  have hE : wireOffset 0 hFit = firstBank A d capacity := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    exact Nat.zero_add i.val
  change move (tup [unary 0, build (serializationInput d)]) = _
  rw [hb, hm _ _ 0 hFit, relocateStep, hE]
  rfl

private theorem attachedSecondWires_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds, ∀ hK : 11 ≤ d.source.k,
      f (input (roundArgs d)) = wireList (List.ofFn (secondBank A d capacity hK)) := by
  let spec := {d : RoundBounds // 11 ≤ d.source.k}
  let c (a : Fin 9 → ℕ) := Padded.width A (a 0) (a 1)
  let q (a : Fin 9 → ℕ) := NativeEvalProgram.width (a 2) (a 3) (a 4)
  let p (a : Fin 9 → ℕ) := c a + q a
  let fresh (a : Fin 9 → ℕ) := p a + a 6 + a 8
  let retained (a : Fin 9 → ℕ) := p a + (a 8 - questionWires capacity)
  let value (a : Fin 9 → ℕ) := if a 8 < questionWires capacity then fresh a
    else if a 8 < questionWires capacity + 11 then retained a else fresh a
  have hP : HasProgram p := add (compilerWidth_hasProgram A (argument 0) (argument 1))
    (width_hasProgram (argument 2) (argument 3) (argument 4))
  have hFresh : HasProgram fresh := add (add hP (argument 6)) (argument 8)
  have hKeep : HasProgram retained := add hP (sub (argument 8) (constant (questionWires capacity)))
  have hVal : HasProgram value := ifLt (argument 8) (constant (questionWires capacity)) hFresh
    (ifLt (argument 8) (constant (questionWires capacity + 11)) hKeep hFresh)
  have hAddress (d : spec) (i : Fin (secondCoreWidth capacity)) :
      value (Fin.snoc (roundArgs d.1) i.val) = (secondBank A d.1 capacity d.2 i).val :=
    (secondBank_number A d.1 capacity d.2 i).symm
  obtain ⟨emit, hEmit, he⟩ := NativeDynamicWireList.wireList_polytime
    (fun d : spec => roundArgs d.1) (constant (secondCoreWidth capacity))
    (fun d => secondBank A d.1 capacity d.2) value hVal hAddress
  exact ⟨emit, hEmit, fun d hK => he ⟨d, hK⟩⟩

private theorem attachedSecond_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds, ∀ hK : 11 ≤ d.source.k,
      f (serializationInput d) = roundCode (attachedSecond A d capacity hK) := by
  obtain ⟨args, hArgs, ha⟩ := tupField_polytime (n := 2) 0
  obtain ⟨wires, hWires, hw⟩ := attachedSecondWires_polytime A capacity
  obtain ⟨remap, hRemap, hr⟩ := remapRoundCode_polytime
  let code := roundCode (honestSecondStep capacity)
  refine ⟨fun w => remap (tup [wires (args w), code]),
    hRemap.comp ((hWires.comp hArgs).tup2 (constantCode _)), ?_⟩
  intro d hK
  have ha' : args (serializationInput d) = input (roundArgs d) := by
    exact ha (![input (roundArgs d), d.headerCode] : Fin 2 → Str)
  change remap (tup [wires (args (serializationInput d)), code]) = _
  rw [ha', hw d hK]
  exact hr (secondBank A d capacity hK) (honestSecondStep capacity)

/-- The two physically attached responses have one exact polynomial-time
serialization from the public source family. The Bob circuit is fixed for
the chosen literal-question bound. -/
theorem twoStepProver_polytime (capacity : ℕ) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ d : RoundBounds, ∀ hK : 11 ≤ d.source.k,
      f (serializationInput d) = (twoStepProver A d capacity hK).encode := by
  obtain ⟨first, hFirst, hf⟩ := attachedFirst_polytime A capacity
  obtain ⟨second, hSecond, hs⟩ := attachedSecond_polytime A capacity
  obtain ⟨size, hSize, hn⟩ := coreWidth_polytime A
  let width := fun w => size w ++ unary (secondCoreWidth capacity)
  let steps := fun w => tup [first w, second w]
  have hWidth : PolyTimeComputable width := hSize.append (constantCode _)
  have hSteps : PolyTimeComputable steps := hFirst.tup2 hSecond
  refine ⟨fun w => tup [width w, steps w], hWidth.tup2 hSteps, ?_⟩
  intro d hK
  change tup [size (serializationInput d) ++ unary (secondCoreWidth capacity),
    tup [first (serializationInput d), second (serializationInput d)]] = _
  rw [hn, hf, hs d hK]
  change tup [unary (d.width A) ++ unary (secondCoreWidth capacity), _] =
    tup [unary (d.width A + secondCoreWidth capacity), _]
  have hUnary : unary (d.width A) ++ unary (secondCoreWidth capacity) =
      unary (d.width A + secondCoreWidth capacity) :=
    (List.replicate_add (d.width A) (secondCoreWidth capacity) true).symm
  rw [hUnary]
  rfl

theorem twoStepProver_qpt (capacity : ℕ) (family : ℕ → TargetCircuit → RoundBounds)
    (hK : ∀ lam C, 11 ≤ (family lam C).source.k)
    (hFamily : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = serializationInput (family lam C)) :
    IsQPTProver (fun lam C => twoStepProver A (family lam C) capacity (hK lam C)) := by
  obtain ⟨make, hMake, hm⟩ := twoStepProver_polytime A capacity
  obtain ⟨encode, hEncode, he⟩ := hFamily
  refine ⟨fun lam C => twoStepProver_valid A (family lam C) capacity (hK lam C),
    make ∘ encode, hMake.comp hEncode, fun lam C => ?_⟩
  change make (encode (commonInput lam C)) = _
  rw [he, hm (family lam C) (hK lam C)]

end

end QSampVerif.HNTest.NativeMeasurement
