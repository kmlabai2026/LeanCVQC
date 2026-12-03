import Theorems.Lem_QSampVerif_HonestSourceEvalSerialization
import Theorems.Lem_QSampVerif_BoundedStackUniformProver
import Theorems.Lem_QSampVerif_QFHEEncodingBounds

set_option autoImplicit false

namespace QSampVerif.HonestSourceEval

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution E261Clock
open NativeEvalProgram UnaryTupleArithmetic

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

theorem unaryLength_polytime : PolyTimeComputable (fun w : Str => unary w.length) := by
  let count := StringTransducers.rewriteBits [] [] (fun _ => [true])
  have hCount : PolyTimeComputable count := StringTransducers.rewriteBits_polytime ..
  have hSize (w : Str) : count w = unary w.length := by
    induction w with
    | nil => rfl
    | cons _ w ih =>
      change true :: count w = List.replicate (w.length + 1) true
      rw [ih, List.replicate_succ]
      rfl
  simpa only [show count = fun w => unary w.length from funext hSize] using hCount

/-- Source data shared by the schedule generator and the ciphertext round. -/
structure PublicSource where
  circuit : COCircuit
  packetSize : ℕ
  data : ℕ
  gates : ℕ
  reports : ℕ
  inputFits : circuit.k ≤ data

def PublicSource.header (d : PublicSource) : Str :=
  HonestSourceEval.header d.data d.gates d.reports d.circuit

def PublicSource.serialInput (d : PublicSource) : Str :=
  tup [unary d.data, unary d.gates, unary d.reports, unary d.packetSize, unary d.circuit.k, d.circuit.code]

def PublicSource.inputSize (d : PublicSource) : ℕ := d.header.length + d.packetSize

private def stackCapacity (n time push data gates reports : ℕ) : ℕ :=
  n + time * push + (gates * NativeProgramCode.recordWidth data + reports * data)

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)

/-- Choose the compiler's clock and stack capacity from the maximum incoming
packet and both interpreter record banks. -/
def PublicSource.bounds (d : PublicSource) : RoundBounds where
  pipeline := {
    cap := stackCapacity d.inputSize (M.time.eval d.inputSize) (pushMax M.tm.m) d.data d.gates d.reports
    time := M.time.eval d.inputSize
    data := d.data
    gates := d.gates
    reports := d.reports
    fits := Nat.le_add_left .. }
  source := d.circuit
  packetLength := d.packetSize
  packetFits := by
    change d.inputSize ≤ stackCapacity d.inputSize (M.time.eval d.inputSize)
      (pushMax M.tm.m) d.data d.gates d.reports
    unfold stackCapacity
    omega
  inputFits := d.inputFits

theorem PublicSource.compiler_fits (d : PublicSource) (packet : Str) (hPacket : packet.length ≤ d.packetSize) :
    let b := d.bounds M
    M.time.eval (b.headerCode ++ packet).length ≤ b.pipeline.time ∧
      (b.headerCode ++ packet).length + b.pipeline.time * pushMax M.tm.m ≤ b.pipeline.cap := by
  have ht : (d.header ++ packet).length ≤ d.inputSize := by
    rw [List.length_append]
    exact Nat.add_le_add_left hPacket _
  change M.time.eval (d.header ++ packet).length ≤ M.time.eval d.inputSize ∧
    (d.header ++ packet).length + M.time.eval d.inputSize * pushMax M.tm.m ≤
      stackCapacity d.inputSize (M.time.eval d.inputSize) (pushMax M.tm.m) d.data d.gates d.reports
  refine ⟨evalNat_monotone _ ht, ?_⟩
  unfold stackCapacity
  omega

set_option maxHeartbeats 2000000 in
/-- Compute all runtime bounds from the fixed public source description. -/
theorem PublicSource.bounds_polytime :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ d : PublicSource,
      g d.serialInput = serializationInput (d.bounds M) := by
  choose field hField hF using (fun i : Fin 6 => tupField_polytime i)
  let h := fun w => tup [field 0 w, field 1 w, field 2 w, field 5 w]
  have hh : PolyTimeComputable h := by
    apply tuple_polytime [field 0, field 1, field 2, field 5]
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl <;> apply hField
  let count := fun w : Str => unary w.length
  have hCount : PolyTimeComputable count := unaryLength_polytime
  let parameters := fun w => tup [field 0 w, field 1 w, field 2 w, field 3 w, field 4 w, count (h w)]
  have hParams : PolyTimeComputable parameters := by
    apply tuple_polytime [field 0, field 1, field 2, field 3, field 4, count ∘ h]
    intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | apply hField | exact hCount.comp hh
  let total (a : Fin 6 → ℕ) := a 5 + a 3
  let time (a : Fin 6 → ℕ) := M.time.eval (total a)
  let cap (a : Fin 6 → ℕ) := stackCapacity (total a) (time a) (pushMax M.tm.m) (a 0) (a 1) (a 2)
  have hTotal : HasProgram total := add (argument 5) (argument 3)
  have hTime : HasProgram time := Padded.polynomial_hasProgram hTotal M.time
  have hCap : HasProgram cap := add (add hTotal (mul hTime (constant (pushMax M.tm.m))))
    (add (mul (argument 1) (add (constant 5) (add (argument 0) (argument 0)))) (mul (argument 2) (argument 0)))
  let out (i : Fin 8) (a : Fin 6 → ℕ) : ℕ :=
    (![cap a, time a, a 0, a 1, a 2, a 3, a 4, a 5] : Fin 8 → ℕ) i
  have hOut (i : Fin 8) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    all_goals apply argument
  obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
  refine ⟨fun w => tup [emit (parameters w), h w], (hEmit.comp hParams).tup2 hh, ?_⟩
  intro d
  have hCode : d.serialInput = tup (List.ofFn
      (![unary d.data, unary d.gates, unary d.reports, unary d.packetSize, unary d.circuit.k, d.circuit.code] : Fin 6 → Str)) :=
    rfl
  have hPublic : h d.serialInput = d.header := by
    simp only [h, hCode, hF]
    rfl
  have hP : parameters d.serialInput =
      input (![d.data, d.gates, d.reports, d.packetSize, d.circuit.k, d.header.length] : Fin 6 → ℕ) := by
    have hLength : count (h d.serialInput) = unary d.header.length := congrArg count hPublic
    simp only [parameters]
    rw [hLength]
    simp only [hCode, hF]
    rfl
  change tup [emit (parameters d.serialInput), h d.serialInput] = _
  rw [hPublic, hP, he]
  rfl

end

end QSampVerif.HonestSourceEval
