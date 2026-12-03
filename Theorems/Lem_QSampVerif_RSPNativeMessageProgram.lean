import Theorems.Lem_QSampVerif_RSPRequestRuntime
import Theorems.Lem_QSampVerif_RSPPhysicalPrefixReplay
import Theorems.Lem_QSampVerif_NativeTapeProgram
import Theorems.Lem_QSampVerif_FiniteProgramChoice

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Symbolic verifier machine input for one attempt. The same raw random
tape is read by each fixed-index machine invocation. -/
def rspIndexedRequestTemplate (size C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) : NativeTapeTemplate.Template size :=
  let header := NativeTapeTemplate.tuple
    [NativeTapeTemplate.literal (unary C₀), NativeTapeTemplate.literal (unary modes.length),
      NativeTapeTemplate.literal (unary d), NativeTapeTemplate.literal (unary κ),
      NativeTapeTemplate.literal (unary L), NativeTapeTemplate.literal (unary bits),
      NativeTapeTemplate.tapeBits size]
  NativeTapeTemplate.tuple
    [NativeTapeTemplate.tuple [header, NativeTapeTemplate.literal (unary i)],
      NativeTapeTemplate.literal (rspModeWord modes)]

theorem rspIndexedRequestTemplate_instantiate {size : ℕ} (C₀ d κ L bits i : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits size) :
    NativeTapeTemplate.instantiate tape (rspIndexedRequestTemplate size C₀ d κ L bits i modes) =
      rspIndexedRequestInput C₀ d κ L bits i modes (List.ofFn tape) := by
  simp [rspIndexedRequestTemplate, rspIndexedRequestInput, rspReplayHeader]

/-- Project the two literal public messages out of the already-derived
encrypted-packet program. The secret key remains internal to the simulation. -/
theorem rspIndexedMessages_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ first second : Str → Str, PolyTimeComputable first ∧ PolyTimeComputable second ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        first (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          rspIndexedMessage S κ L bits C₀ d modes tape (2 * i) ∧
        second (rspIndexedRequestInput C₀ d κ L bits i modes tape) =
          rspIndexedMessage S κ L bits C₀ d modes tape (2 * i + 1) := by
  obtain ⟨pack, hPack, hPacked⟩ := rspIndexedRequestPacket_polytime hS
  obtain ⟨get0, hGet0, hZero⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨get1, hGet1, hOne⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨get1 ∘ get0 ∘ pack, get1 ∘ pack, hGet1.comp (hGet0.comp hPack), hGet1.comp hPack, ?_⟩
  intro C₀ d κ L bits i modes tape hC hd hK
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := rspAttemptFirstPacket A r
  have hRun := hPacked C₀ d κ L bits i modes tape hC hd hK
  change pack _ = tup [tup [sk, msg], A.secondMessage] at hRun
  simp only [Function.comp_apply, hRun]
  have hGetFirst : get0 (tup [tup [sk, msg], A.secondMessage]) = tup [sk, msg] :=
    hZero (![tup [sk, msg], A.secondMessage] : Fin 2 → Str)
  have hGetFirstMessage : get1 (tup [sk, msg]) = msg := hOne (![sk, msg] : Fin 2 → Str)
  have hGetSecond : get1 (tup [tup [sk, msg], A.secondMessage]) = A.secondMessage :=
    hOne (![tup [sk, msg], A.secondMessage] : Fin 2 → Str)
  rw [hGetFirst, hGetFirstMessage, hGetSecond]
  have hEven : (2 * i) % 2 = 0 := by omega
  have hDivEven : (2 * i) / 2 = i := by omega
  have hOdd : (2 * i + 1) % 2 ≠ 0 := by omega
  have hDivOdd : (2 * i + 1) / 2 = i := by omega
  constructor
  · simp only [rspIndexedMessage, hEven, hDivEven, if_true]
    rfl
  · simp only [rspIndexedMessage, hOdd, hDivOdd, if_false]
    rfl

/-- The tagged program input selects the first or second packet by the
physical round number, while both use the original attempt-local coins. -/
def rspIndexedMessageTemplate (size C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) : NativeTapeTemplate.Template size :=
  NativeTapeTemplate.tuple [NativeTapeTemplate.literal (unary (round % 2)),
    rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes]

theorem rspIndexedMessageTemplate_instantiate {size : ℕ} (C₀ d κ L bits round : ℕ)
    (modes : List RSPComputationMode) (tape : Qubits size) :
    NativeTapeTemplate.instantiate tape (rspIndexedMessageTemplate size C₀ d κ L bits round modes) =
      tup [unary (round % 2), rspIndexedRequestInput C₀ d κ L bits (round / 2) modes (List.ofFn tape)] := by
  simp [rspIndexedMessageTemplate, rspIndexedRequestTemplate_instantiate]

/-- One polynomial-time machine computes the runtime template's exact
message for every literal pre-tag source round. -/
theorem rspIndexedMessage_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode) (tape : Str),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary (round % 2),
          rspIndexedRequestInput C₀ d κ L bits (round / 2) modes tape]) =
          rspIndexedMessage S κ L bits C₀ d modes tape round := by
  obtain ⟨first, second, hFirst, hSecond, hMessages⟩ := rspIndexedMessages_polytime hS
  let choose : Fin 2 → Str → Str := ![first, second]
  have hChoose (i : Fin 2) : PolyTimeComputable (choose i) := by
    fin_cases i
    · exact hFirst
    · exact hSecond
  obtain ⟨f, hf, hOut⟩ := finiteProgramChoice_polytime choose hChoose
  refine ⟨f, hf, ?_⟩
  intro C₀ d κ L bits round modes tape hC hd hK
  let j : Fin 2 := ⟨round % 2, Nat.mod_lt _ (by decide)⟩
  have hv : j.val = round % 2 := rfl
  rw [← hv, hOut]
  obtain ⟨h₀, h₁⟩ := hMessages C₀ d κ L bits (round / 2) modes tape hC hd hK
  have hRound : 2 * (round / 2) + round % 2 = round := by omega
  by_cases hEven : round % 2 = 0
  · have he : j = 0 := Fin.ext hEven
    rw [he]
    change first _ = _
    exact h₀.trans (congrArg (rspIndexedMessage S κ L bits C₀ d modes tape) (by omega))
  · have hOdd : round % 2 = 1 := by omega
    have ho : j = 1 := Fin.ext hOdd
    rw [ho]
    change second _ = _
    exact h₁.trans (congrArg (rspIndexedMessage S κ L bits C₀ d modes tape) (by omega))

end QSampVerif.HNTest
