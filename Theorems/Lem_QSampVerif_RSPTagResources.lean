import Theorems.Lem_QSampVerif_RSPTagRoundSerialization
import Theorems.Lem_QSampVerif_HonestSourceEvalBounds

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeProgramEncoding
open BoundedStackExecution UnaryTupleArithmetic Turing E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The number of Boolean bits needed for the final chronological tag packet.
Each attempt index has unary length at most the total attempt count. -/
def rspTagPacketBound (r attempts : ℕ) : ℕ := 2 * (r + attempts * (2 * attempts + 1)) + 2

/-- The verifier's original two-field tag packet fits the public bound on any
replayed transcript, irrespective of its encrypted or measured contents. -/
theorem rspVerifierTagMessage_length_le (r : ℕ) (log : RSPAttemptLog)
    (hBound : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hUnique : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    (rspVerifierTagMessage r log).length ≤ rspTagPacketBound r log.attempts := by
  let index (i : Fin log.retained.length) : Fin log.attempts :=
    ⟨(log.retained.get i).attempt, hBound _ (List.get_mem ..)⟩
  have hInj : Function.Injective index := by
    intro i j hij
    have he := congrArg Fin.val hij
    let hi : Fin (log.retained.map RSPRetainedPreparation.attempt).length := ⟨i.val, by simpa using i.isLt⟩
    let hj : Fin (log.retained.map RSPRetainedPreparation.attempt).length := ⟨j.val, by simpa using j.isLt⟩
    have hget : (log.retained.map RSPRetainedPreparation.attempt).get hi =
        (log.retained.map RSPRetainedPreparation.attempt).get hj := by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact he
    have hm := (List.nodup_iff_injective_get.mp hUnique) hget
    have hv := congrArg (fun q : Fin (log.retained.map RSPRetainedPreparation.attempt).length => q.val) hm
    exact Fin.ext hv
  have hLen : log.retained.length ≤ log.attempts := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective index hInj
  have hWords (xs : List RSPRetainedPreparation) (h : ∀ p ∈ xs, p.attempt ≤ log.attempts) :
      (tup (xs.map fun p => unary p.attempt)).length ≤ xs.length * (2 * log.attempts + 1) := by
    induction xs with
    | nil => simp [tup]
    | cons p xs ih =>
      have hp := h p List.mem_cons_self
      have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      change (selfDelim (unary p.attempt) ++ tup (xs.map fun q => unary q.attempt)).length ≤
        (xs.length + 1) * (2 * log.attempts + 1)
      rw [List.length_append, selfDelim_length, Nat.add_mul, Nat.one_mul]
      rw [show (unary p.attempt).length = p.attempt from List.length_replicate]
      omega
  have hIds := (hWords log.retained.reverse (fun p h => (hBound p (List.mem_reverse.mp h)).le)).trans
    (Nat.mul_le_mul_right _ (by simpa only [List.length_reverse] using hLen))
  unfold rspVerifierTagMessage
  rw [show ∀ a b, tup [a, b] = selfDelim a ++ selfDelim b from
    fun a b => by simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil]]
  simp only [List.length_append, selfDelim_length, show (unary r).length = r from List.length_replicate]
  unfold rspTagPacketBound
  omega

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f)

private def tagSize (r : ℕ) : ℕ := 8 * r ^ 2

private def tagHeader (r attempts stride base : ℕ) : Str :=
  tagProgramHeader r stride base (attempts * stride) (tagSize r) (tagSize r)

private def inputBound (r attempts stride base : ℕ) : ℕ :=
  (tagHeader r attempts stride base).length + rspTagPacketBound r attempts

/-- Public clock and storage for the exact checker. Its data are the contiguous
attempt banks, and it allocates exactly one gate and one report slot per tag bit. -/
def rspTagBounds (r attempts stride base : ℕ) : TagRoundBounds r :=
  let n := attempts * stride
  let k := tagSize r
  let size := inputBound r attempts stride base
  let time := M.time.eval size
  let cap := size + time * pushMax M.tm.m + (k * NativeProgramCode.recordWidth n + k * n)
  ⟨⟨cap, time, n, k, k, Nat.le_add_left ..⟩, rspTagPacketBound r attempts, stride, base,
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..), rfl⟩

theorem rspTagBounds_compiler_fits (r attempts stride base : ℕ) (packet : Str)
    (hPacket : packet.length ≤ rspTagPacketBound r attempts) :
    let d := rspTagBounds M r attempts stride base
    M.time.eval (d.header ++ packet).length ≤ d.pipeline.time ∧
      (d.header ++ packet).length + d.pipeline.time * pushMax M.tm.m ≤ d.pipeline.cap := by
  let d := rspTagBounds M r attempts stride base
  have hLen : (d.header ++ packet).length ≤ inputBound r attempts stride base := by
    rw [List.length_append]
    exact Nat.add_le_add_left hPacket _
  refine ⟨evalNat_monotone _ hLen, ?_⟩
  apply (Nat.add_le_add_right hLen _).trans
  exact Nat.le_add_right ..

/-- Compute the public padded Bell interpreter bounds directly from unary
side, attempt count, attempt stride and reference offset. -/
theorem rspTagBounds_polytime : ∃ gen : Str → Str, PolyTimeComputable gen ∧
    ∀ r attempts stride base : ℕ, gen (input ![r, attempts, stride, base]) =
      (rspTagBounds M r attempts stride base).serializationInput := by
  let a0 : Fin 4 := 0
  let r (a : Fin 4 → ℕ) := a a0
  let N (a : Fin 4 → ℕ) := a 1
  let stride (a : Fin 4 → ℕ) := a 2
  let base (a : Fin 4 → ℕ) := a 3
  let data (a : Fin 4 → ℕ) := N a * stride a
  let tags (a : Fin 4 → ℕ) := tagSize (r a)
  let packet (a : Fin 4 → ℕ) := rspTagPacketBound (r a) (N a)
  have hData : HasProgram data := mul (argument 1) (argument 2)
  have hTags : HasProgram tags := by simpa only [tags, tagSize, pow_two] using
    (mul (constant 8) (mul (argument a0) (argument a0)))
  have hPacket : HasProgram packet := add
    (mul (constant 2) (add (argument a0) (mul (argument 1) (add (mul (constant 2) (argument 1)) (constant 1)))))
    (constant 2)
  let fields (i : Fin 6) (a : Fin 4 → ℕ) := (![r a, stride a, base a, data a, tags a, tags a] : Fin 6 → ℕ) i
  have hFields (i : Fin 6) : HasProgram (fields i) := by
    fin_cases i
    · exact argument a0
    · exact argument 2
    · exact argument 3
    · exact hData
    · exact hTags
    · exact hTags
  obtain ⟨header, hHeader, hh⟩ := repack_polytime fields hFields
  let headerLen (a : Fin 4 → ℕ) := (tagHeader (r a) (N a) (stride a) (base a)).length
  have hHdrEq (a : Fin 4 → ℕ) : header (input a) = tagHeader (r a) (N a) (stride a) (base a) := by
    rw [hh]
    rfl
  have hHeaderLen : HasProgram headerLen :=
    ⟨(fun w => unary w.length) ∘ header, HonestSourceEval.unaryLength_polytime.comp hHeader, fun a => by
      change unary (header (input a)).length = _
      rw [hHdrEq]⟩
  let len (a : Fin 4 → ℕ) := inputBound (r a) (N a) (stride a) (base a)
  let time (a : Fin 4 → ℕ) := M.time.eval (len a)
  let cap (a : Fin 4 → ℕ) := len a + time a * pushMax M.tm.m +
    (tags a * NativeProgramCode.recordWidth (data a) + tags a * data a)
  have hLen : HasProgram len := add hHeaderLen hPacket
  have hTime : HasProgram time := Padded.polynomial_hasProgram hLen M.time
  have hCap : HasProgram cap := add (add hLen (mul hTime (constant (pushMax M.tm.m))))
    (add (mul hTags (add (constant 5) (add hData hData))) (mul hTags hData))
  let out (i : Fin 7) (a : Fin 4 → ℕ) :=
    (![cap a, time a, data a, tags a, tags a, packet a, headerLen a] : Fin 7 → ℕ) i
  have hOut (i : Fin 7) : HasProgram (out i) := by
    fin_cases i
    · exact hCap
    · exact hTime
    · exact hData
    · exact hTags
    · exact hTags
    · exact hPacket
    · exact hHeaderLen
  obtain ⟨emit, hEmit, he⟩ := repack_polytime out hOut
  refine ⟨fun w => tup [emit w, header w], hEmit.tup2 hHeader, ?_⟩
  intro r₀ N₀ stride₀ base₀
  dsimp only
  rw [he, hHdrEq]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement
