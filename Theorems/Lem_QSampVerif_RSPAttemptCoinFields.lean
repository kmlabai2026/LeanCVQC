import Theorems.Lem_QSampVerif_RSPTapeField
import Theorems.Lem_QSampVerif_RSPParameterComplexity

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Turn the six private tape regions into self-delimiting fields without
transmitting them. The order is keep/test, test, tags, equator, keygen, encryption. -/
def RSPAttemptCoins.fields {S : QFHEScheme} {κ L bits : ℕ} (r : RSPAttemptCoins S κ L bits) : Fin 6 → Str :=
  ![List.ofFn r.keep, List.ofFn r.test, List.ofFn r.tags, List.ofFn r.equatorial,
    List.ofFn r.keygen, List.ofFn r.encrypt]

def RSPAttemptCoins.encode {S : QFHEScheme} {κ L bits : ℕ} (r : RSPAttemptCoins S κ L bits) : Str :=
  tup [List.ofFn r.keep, List.ofFn r.test, List.ofFn r.tags, List.ofFn r.equatorial,
    List.ofFn r.keygen, List.ofFn r.encrypt]

set_option maxRecDepth 4096 in
theorem RSPAttemptCoins.encode_fields {S : QFHEScheme} {κ L bits : ℕ} (r : RSPAttemptCoins S κ L bits) :
    r.encode = tup (List.ofFn r.fields) := by
  simp only [RSPAttemptCoins.fields, List.ofFn_succ, List.ofFn_zero, RSPAttemptCoins.encode]
  rfl

private def widths (S : QFHEScheme) (a : Fin 4 → ℕ) : Fin 6 → ℕ :=
  ![a 2, a 2 + 120, tagSampleBits (a 2), 2, S.genCoins (a 0) (a 1), S.encCoins (a 0) (Question.frameWidth 9)]

private def starts (S : QFHEScheme) (a : Fin 4 → ℕ) : Fin 6 → ℕ :=
  let start := a 3 * rspAttemptCoinWidth S (a 0) (a 1) (a 2)
  let w := widths S a
  ![start, start+w 0, start+w 0+w 1, start+w 0+w 1+w 2, start+w 0+w 1+w 2+w 3,
    start+w 0+w 1+w 2+w 3+w 4]

private theorem widths_program {S : QFHEScheme} (hS : S.Efficient) (j : Fin 6) :
    HasProgram (fun a => widths S a j) := by
  fin_cases j
  · exact argument 2
  · exact add (argument 2) (constant 120)
  · exact add (argument 2) (constant 19)
  · exact constant 2
  · exact rspGenCoinWidth_program hS (argument 0) (argument 1)
  · exact rspEncCoinWidth_program hS (argument 0)

private theorem starts_program {S : QFHEScheme} (hS : S.Efficient) (j : Fin 6) :
    HasProgram (fun a => starts S a j) := by
  let fields : Fin 3 → (Fin 4 → ℕ) → ℕ := ![fun a => a 0, fun a => a 1, fun a => a 2]
  have hFields (i : Fin 3) : HasProgram (fields i) := by
    fin_cases i
    · exact argument 0
    · exact argument 1
    · exact argument 2
  have hSize : HasProgram (fun a : Fin 4 → ℕ => rspAttemptCoinWidth S (a 0) (a 1) (a 2)) :=
    reindex (rspAttemptCoinWidth_program hS) fields hFields
  have hStart := mul (argument 3) hSize
  have hTest := add hStart (widths_program hS 0)
  have hTag := add hTest (widths_program hS 1)
  have hEquator := add hTag (widths_program hS 2)
  have hKeygen := add hEquator (widths_program hS 3)
  have hEncrypt := add hKeygen (widths_program hS 4)
  fin_cases j
  · exact hStart
  · exact hTest
  · exact hTag
  · exact hEquator
  · exact hKeygen
  · exact hEncrypt

/-- One polynomial-time program extracts the full original padded tape
block for any indexed attempt, using the scheme's actual coin lengths. -/
theorem rspAttemptCoinFields_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (κ L bits attempt : ℕ) (raw : Str),
      f (tup [unary κ, unary L, unary bits, unary attempt, raw]) =
        (rspAttemptCoinsAt S κ L bits attempt raw).encode := by
  obtain ⟨read, hRead, hR⟩ := RSPTapeField.read_polytime
  choose extract hExtract hX using (fun i : Fin 5 => tupField_polytime i)
  choose count hCount hC using widths_program hS
  choose seek hSeek hS' using starts_program hS
  let pack (w : Str) := tup [extract 0 w, extract 1 w, extract 2 w, extract 3 w]
  have hPack : PolyTimeComputable pack := by
    apply tuple_polytime [extract 0, extract 1, extract 2, extract 3]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals apply hExtract
  let frame := TicketWordAssembly.affineField 1 0
  have hFrame (a : ℕ) : frame (unary a) = encNat a := by
    unfold frame
    rw [TicketWordAssembly.affineField_spec, Nat.one_mul, Nat.add_zero]
  let readField (i : Fin 6) (w : Str) :=
    read (frame (seek i (pack w)) ++ (frame (count i (pack w)) ++ extract 4 w))
  have hField (i : Fin 6) : PolyTimeComputable (readField i) := by
    apply hRead.comp
    exact ((TicketWordAssembly.affineField_polytime _ _).comp ((hSeek i).comp hPack)).append
      (((TicketWordAssembly.affineField_polytime _ _).comp ((hCount i).comp hPack)).append (hExtract 4))
  let fs := List.ofFn readField
  refine ⟨fun w => tup (fs.map fun f => f w), tuple_polytime fs ?_, ?_⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact hField i
  · intro κ L bits attempt raw
    let a : Fin 4 → ℕ := ![κ, L, bits, attempt]
    let w := tup [unary κ, unary L, unary bits, unary attempt, raw]
    have hw : w = tup (List.ofFn (![unary κ, unary L, unary bits, unary attempt, raw] : Fin 5 → Str)) := rfl
    have hTuple : pack w = input a := by
      simp only [pack, hw, hX]
      rfl
    have hRaw : extract 4 w = raw := hX 4 ![unary κ, unary L, unary bits, unary attempt, raw]
    have hEach (i : Fin 6) : readField i w =
        List.ofFn (fun j : Fin (widths S a i) => raw.getD (starts S a i + j.val) false) := by
      dsimp only [readField]
      rw [hTuple, hS', hC, hFrame, hFrame, hRaw]
      exact hR _ _ _
    change tup (fs.map (fun f => f w)) = _
    simp only [fs, List.map_ofFn]
    change tup (List.ofFn (fun i => readField i w)) = _
    simp_rw [hEach]
    rfl

end QSampVerif.HNTest
