import Theorems.Lem_QSampVerif_NativeSourceFixedCutOrderedEvent
import Theorems.Lem_QSampVerif_NativeSourceLoggedCall

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Changing a selected native call leaves the compiled terminal
tests and the physical live chart fixed. The guarded test includes
every raw branch inside the genuine selected key and ciphertext draw. -/
theorem nativeSourceLoggedComparator_average {N m : ℕ} (S : QFHEScheme) (κ L : ℕ) (q : Question 9)
    (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (cut : Fin N) (U : Str → NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (width cut))
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).call.input.trans (chart (i.val+1)) = chart i.val)
    (hInput : ∀ msg, (U msg).call.input = (T cut).call.input)
    (hPorts : ∀ msg, (U msg).ports = (T cut).ports) (hTests : ∀ msg, (U msg).tests = (T cut).tests) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let V (msg : Str) := Function.update T cut (U msg)
    let steps (msg : Str) := List.ofFn fun i => ((V msg i).call.placed (chart (i.val+1)) (slot i))
    let seed (msg : Str) := nativeSourceTapeSeed width (fun i => (V msg i).call.seed)
    let checks := (List.ofFn fun i => (T i).placedTests m (slot i)).flatten
    ∀ (W : Layered (m+tape)) (terminal : List (Fin (m+tape) × Bool)),
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire m tape j)) →
      let accept (x : Qubits (m+tape)) := terminal.all (fun t => x t.1 == t.2)
      let C (msg : Str) := nativeSourceTapeInitialize (seed msg) ++ ((steps msg).flatMap NativeSourceRecordedStage.circuit ++ W)
      let value (msg : Str) := NativeSourceRecordedStage.terminalEvent (steps msg) (seed msg) (zeroState m) W accept
      nativeSourceFixedCutValue S κ L q C (checks++terminal) =
        ∑ a : RSPAttemptCipherCoins S κ L, nativeSourceCipherWeight S κ L *
          value (let keys := S.gen κ L (List.ofFn a.1)
            tup [keys.2,S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn a.2)]) := by
  intro tape slot V steps seed checks W terminal hW accept C value
  apply nativeSourceFixedCutValue_average
  intro msg
  let F (i : Fin N) := (V msg i).call
  have hAt (i : Fin N) : (F i).input.trans (chart (i.val+1)) = chart i.val := by
    by_cases hi : i = cut
    · subst i
      simpa only [F,V,Function.update_self,hInput] using hChart cut
    · simpa only [F,V,Function.update_of_ne hi] using hChart i
  have hStable := (NativeSourceLoggedCall.update_preserves_terminal (m := m) live width T cut (U msg) slot
    (hPorts msg) (hTests msg)).2
  have hCheck (x : Qubits (m+tape)) : (checks++terminal).all (fun t => x t.1 == t.2) =
      ((steps msg).all (fun s => s.guard x) && accept x) := by
    have h := NativeSourceLoggedCall.tests_placed live width (V msg) chart slot terminal x
    change ((List.ofFn (fun i => (V msg i).placedTests m (slot i))).flatten++terminal).all _ = _ at h
    rw [hStable] at h
    exact h
  simp only [hCheck]
  exact nativeSourceOrderedCalls_initialized_event N m (fun i => live i.val) width F (fun i => chart i.val) hAt W accept hW

end QSampVerif.HNTest.NativeLabel
