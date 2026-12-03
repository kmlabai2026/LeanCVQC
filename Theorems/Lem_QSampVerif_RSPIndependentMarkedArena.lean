import Theorems.Lem_QSampVerif_RSPIndependentForcedTape
import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterPrograms

set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic
open NativeTapeTemplate Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private theorem independentAxisPad_length {n : ℕ} (w : Template n) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (pad w).length + 2 = 2 * (w.length + 1)
    omega

private theorem independentAxisTuple_length {n : ℕ} (w : List (Template n)) :
    (tuple w).length = 2 * (w.map List.length).sum + w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ((pad a ++ [Sum.inl false]) ++ tuple w).length = 2 * (a.length + (w.map List.length).sum) + (w.length + 1)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,independentAxisPad_length,ih]
    omega

/-- Adding the separate fair field increases the original framed machine
input by two delimiters and four times the width of that field. -/
theorem independentMarkedRuntimeTemplate_length {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) :
    (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length =
      (rspMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes).length + 4 * tagSampleBits bits + 2 := by
  simp only [independentMarkedRuntimeTemplate,rspMarkedRuntimeTemplate,independentAxisTuple_length,
    List.length_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    List.length_append,List.length_ofFn]
  omega

theorem independentMarkedRuntimeTemplate_length_le {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width) (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) :
    (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length ≤
      44 * (size + C₀ + d + κ + L + bits + round + modes.length) + 718 := by
  rw [independentMarkedRuntimeTemplate_length]
  have h := rspMarkedRuntimeTemplate_length_le tape budget mark family C₀ d κ L bits round modes
  change _ + 4 * (bits + 19) + 2 ≤ _
  omega

/-- A concrete bounded-stack machine writes the original outgoing
message bank from the independent-field template. The code and private
mode still enter through the existing protected source wires. -/
theorem independentMarkedRuntimeMessage_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (tape : Fin size ↪ Fin width) (budget mark : Fin width)
        (family : Fin 121 → Fin width) (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode)
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (selected : Option SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        x budget = decide (prior < d) → (∀ i, x (family i) = decide (sourceDefectFamilyIndex selected = i)) →
        f (instantiate x (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh)) =
          independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes (List.ofFn (x ∘ tape))
            reference (x mark) selected (x ∘ fresh) := by
  obtain ⟨f,⟨M⟩,h⟩ := independentMarkedRuntimeMessage_polytime hS reference
  refine ⟨f,M,?_⟩
  intro size width tape budget mark family C₀ d κ L bits round prior modes fresh x selected hC hd hK hBudget hFamily
  rw [independentMarkedRuntimeTemplate_instantiate tape budget mark family C₀ d κ L bits round prior modes fresh x
    selected hBudget hFamily]
  exact h C₀ d κ L bits round prior modes (List.ofFn (x ∘ tape)) (x mark) selected (x ∘ fresh) hC hd hK

/-- The physical padded program preserves every wire outside its own
work bank, including the private auxiliary axes, and emits the exact
public message used by the next prover response. -/
theorem independentMarkedRuntimeMessageCircuit_basis {f : Str → Str} {S : QFHEScheme} {size width m : ℕ}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (tape : Fin size ↪ Fin width) (budget mark : Fin width) (family : Fin 121 → Fin width)
    (cap t C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
    (P : ProgramLayout m width (Padded.width M.toTM2ComputableAux cap t))
    (reference : Question 9) (x : Qubits m) (selected : Option SourceDefectFamily)
    (hMessage : f (instantiate (x ∘ P.source)
        (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh)) =
      independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
        (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected (x ∘ P.source ∘ fresh))
    (hZero : ∀ j, x (P.work j) = false)
    (hTime : M.time.eval (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length ≤ t)
    (hCap : (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh).length +
      t * pushMax M.tm.m ≤ cap) :
    let template := independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh
    ∃ y, runLayered (programCircuit M cap t P template) (basisAmplitudes x) = basisAmplitudes y ∧
      (∀ j, j ∉ Set.range P.work → y j = x j) ∧
      y ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work = paddedBank cap
        (independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes
          (List.ofFn (x ∘ P.source ∘ tape)) reference (x (P.source mark)) selected (x ∘ P.source ∘ fresh)) := by
  obtain ⟨z,hz,hOut⟩ := programCircuit_basis M cap t P _ x hZero hTime hCap
  refine ⟨Steane.replaceBits P.work x z,hz,fun j hj => Steane.replaceBits_outside _ _ _ _ hj,?_⟩
  have hRead : Steane.replaceBits P.work x z ∘ (Padded.outputWire M.toTM2ComputableAux cap t).trans P.work =
      z ∘ Padded.outputWire M.toTM2ComputableAux cap t := by
    funext j
    exact Steane.replaceBits_inside P.work x z (Padded.outputWire M.toTM2ComputableAux cap t j)
  rw [hRead,hOut,hMessage]

/-- The formatter reuses the same protected first-message input and
adds the actual raw response and the verifier's decoding code. -/
def independentMarkedDiagnosisTemplate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width) (C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin width)
    (code : Str) (raw : Template width) : Template width :=
  tuple [independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits (2*i) modes fresh,literal code,raw]

/-- The bounded-stack formatter writes the exact thirty-six bits
consumed by the marked G/B dispatcher on a kept attempt. Its private
input contains the same auxiliary field as the first message. -/
theorem independentMarkedDiagnosis_machine {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ _ : TM2ComputableInPolyTime (id : Str → Str) id f,
      ∀ {size width : ℕ} (tape : Fin size ↪ Fin width) (budget mark : Fin width)
        (family : Fin 121 → Fin width) (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode)
        (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width) (selected : Option SourceDefectFamily)
        (code : Str) (raw : Template width) (W : SourceAxisRequest),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        x budget = decide (prior < d) → (∀ j, x (family j) = decide (sourceDefectFamilyIndex selected = j)) →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j (List.ofFn (x ∘ tape))
        let A := rspIndexedRequest C₀ d modes coins i
        A = .prepare W →
        let a := sampleRSPTagAxes bits (x ∘ fresh)
        let policy := sourceSubstitution prior d (x mark) selected
        let msg := independentMarkedFirstPacket A reference policy a (coins i)
        let lab := decodeFirstReply S (S.gen κ L (List.ofFn (coins i).keygen)).1 code msg (instantiate x raw)
        f (instantiate x (independentMarkedDiagnosisTemplate tape budget mark family C₀ d κ L bits i modes fresh code raw)) =
          markedDefectPayload (independentMarkedAxes (markedPreparationChoice policy) W a,markedDefectLabels lab) := by
  obtain ⟨compile,hCompile,h⟩ := independentMarkedRuntimeDiagnosis_payload hS reference
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨body,hBody,hB⟩ := tupField_polytime (1 : Fin 2)
  let args (w : Str) := tup [body (field 0 w),field 1 w,field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [body ∘ field 0,field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hBody.comp (hField 0)
    · exact hField 1
    · exact hField 2
  obtain ⟨M⟩ := hCompile.comp hArgs
  refine ⟨compile ∘ args,M,?_⟩
  intro size width tape budget mark family C₀ d κ L bits i prior modes fresh x selected code raw W hC hd hK hBudget hFamily coins A hA a policy msg lab
  let original := independentMarkedRuntimeInput C₀ d κ L bits i prior modes (List.ofFn (x ∘ tape))
    (x mark) selected (x ∘ fresh)
  let word := instantiate x (independentMarkedDiagnosisTemplate tape budget mark family C₀ d κ L bits i modes fresh code raw)
  have hRead : word = tup [tup [unary 0,original],code,instantiate x raw] := by
    dsimp only [word,independentMarkedDiagnosisTemplate]
    simp only [instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal]
    rw [independentMarkedRuntimeTemplate_instantiate tape budget mark family C₀ d κ L bits (2*i) prior modes fresh x selected
      hBudget hFamily]
    have hi : 2*i/2 = i := Nat.mul_div_cancel_left i (by decide)
    have hv : 2*i % 2 = 0 := by omega
    rw [hi,hv]
  have hFields (j : Fin 3) : field j word = (![tup [unary 0,original],code,instantiate x raw] : Fin 3 → Str) j := by
    rw [hRead]
    exact hF j ![tup [unary 0,original],code,instantiate x raw]
  have hBodyVal : body (tup [unary 0,original]) = original := hB ![unary 0,original]
  have hArgsVal : args word = tup [original,code,instantiate x raw] := by
    simp only [args,hFields]
    change tup [body (tup [unary 0,original]),code,instantiate x raw] = _
    rw [hBodyVal]
  change compile (args word) = _
  rw [hArgsVal]
  exact h C₀ d κ L bits i prior modes (List.ofFn (x ∘ tape)) code (instantiate x raw) (x mark)
    selected (x ∘ fresh) W hC hd hK hA

end QSampVerif.HNTest
