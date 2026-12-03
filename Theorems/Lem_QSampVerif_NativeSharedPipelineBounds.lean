import Theorems.Lem_QSampVerif_NativeSharedPipelineInput
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeProgramEncoding UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The fixed decoder can be compiled using finite stack alphabets and still
returns exactly the ordinary gate and readout records in order. -/
theorem evalProgramDecoder_normalized :
    ∃ (f : Str → Str) (M : TM2ComputableInPolyTime (id : Str → Str) id f),
      Nonempty (∀ k, Fintype (M.tm.Γ k)) ∧
      ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
        f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit := by
  obtain ⟨f,⟨M⟩,hDecode⟩ := evalProgramDecoder_exists
  exact ⟨f,FiniteStackAlphabet.normalize M,⟨FiniteStackAlphabet.normalizeAlphabet M⟩,hDecode⟩

/-- Both self-delimiting fields have public fixed length. -/
def sharedEvalInputSize (n gates reports : ℕ) : ℕ :=
  2*(gates*NativeProgramCode.recordWidth n+reports*n)+2

/-- Reserve the compiler's entire clock, enough stack for every instruction,
and enough output positions for both fixed record banks. -/
def sharedEvalBounds {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (n gates reports : ℕ) : PipelineBounds :=
  let size := sharedEvalInputSize n gates reports
  let time := M.time.eval size
  let cap := size+time*pushMax M.tm.m+(gates*NativeProgramCode.recordWidth n+reports*n)
  ⟨cap,time,n,gates,reports,Nat.le_add_left ..⟩

/-- No key-dependent width or clock is needed once the literal Eval record
banks have been padded to their public gate and report sizes. -/
theorem sharedEvalBounds_compiler_fits {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) :
    let d := sharedEvalBounds M n gates reports
    let msg := evalProgram n gates reports E hFit
    M.time.eval msg.length ≤ d.time ∧ msg.length+d.time*pushMax M.tm.m ≤ d.cap := by
  dsimp only
  rw [evalProgram_inputLength]
  exact ⟨le_rfl,Nat.le_add_right ..⟩

/-- The exact public clock, stack cap, and round arguments are computable
from the core width and the public record and round counts in unary. -/
theorem sharedEvalBounds_polytime {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) :
    ∃ encode : Str → Str, PolyTimeComputable encode ∧ ∀ n gates reports rounds : ℕ,
      encode (input ![n,gates,reports,rounds]) =
        input (appendPipelineArgs (sharedEvalBounds M n gates reports) rounds) := by
  let n (a : Fin 4 → ℕ) := a 0
  let gates (a : Fin 4 → ℕ) := a 1
  let reports (a : Fin 4 → ℕ) := a 2
  let bank (a : Fin 4 → ℕ) := gates a*NativeProgramCode.recordWidth (n a)+reports a*n a
  let size (a : Fin 4 → ℕ) := sharedEvalInputSize (n a) (gates a) (reports a)
  let time (a : Fin 4 → ℕ) := M.time.eval (size a)
  let cap (a : Fin 4 → ℕ) := size a+time a*pushMax M.tm.m+bank a
  have hN : HasProgram n := argument 0
  have hGates : HasProgram gates := argument 1
  have hReports : HasProgram reports := argument 2
  have hBank : HasProgram bank :=
    add (mul hGates (add (constant 5) (add hN hN))) (mul hReports hN)
  have hSize : HasProgram size := add (mul (constant 2) hBank) (constant 2)
  have hTime : HasProgram time := Padded.polynomial_hasProgram hSize M.time
  have hCap : HasProgram cap := add (add hSize (mul hTime (constant (pushMax M.tm.m)))) hBank
  let out (i : Fin 6) (a : Fin 4 → ℕ) : ℕ :=
    (![cap a,time a,n a,gates a,reports a,a 3] : Fin 6 → ℕ) i
  have hOut (i : Fin 6) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    · exact hN
    · exact hGates
    · exact hReports
    · exact argument 3
  obtain ⟨encode,hEncode,he⟩ := repack_polytime out hOut
  refine ⟨encode,hEncode,fun n gates reports rounds => ?_⟩
  rw [he]
  rfl

/-- Append the public number of Eval rounds to any QPT prefix whose core
width and public record counts have the given unary parameter compiler. -/
theorem appendSharedEvalPipeline_qpt {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)
    [∀ k, Fintype (M.tm.Γ k)] (P : ℕ → TargetCircuit → Prover) (hP : IsQPTProver P)
    (gates reports rounds : ℕ → TargetCircuit → ℕ)
    (hSizes : ∃ sizes : Str → Str, PolyTimeComputable sizes ∧ ∀ lam C,
      sizes (commonInput lam C) = input ![(P lam C).n,gates lam C,reports lam C,rounds lam C]) :
    IsQPTProver (fun lam C => appendSharedPipeline M.toTM2ComputableAux (P lam C)
      (sharedEvalBounds M (P lam C).n (gates lam C) (reports lam C)) rfl (rounds lam C)) := by
  obtain ⟨sizes,hSizes,hs⟩ := hSizes
  obtain ⟨bounds,hBounds,hb⟩ := sharedEvalBounds_polytime M
  refine appendSharedPipeline_qpt M.toTM2ComputableAux P hP
    (fun lam C => sharedEvalBounds M (P lam C).n (gates lam C) (reports lam C)) rounds
    (fun _ _ => rfl) ⟨bounds ∘ sizes,hBounds.comp hSizes,?_⟩
  intro lam C
  change bounds (sizes (commonInput lam C)) = _
  rw [hs,hb]

end

end QSampVerif.NativeEvalProgram
