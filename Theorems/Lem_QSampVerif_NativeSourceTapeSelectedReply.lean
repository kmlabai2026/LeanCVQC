import Theorems.Lem_QSampVerif_NativeSourceTapeGuardedComparison
import Theorems.Lem_QSampVerif_NativeProtectedHistory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Copy the challenge reply into its assigned fresh attempt row. The
copy preserves all coordinates of the earlier live chart, including
the previous raw replies and phase flags. -/
def nativeSourceSelectedReplyLayout {n m : ℕ} (core : Fin n ↪ Fin m) (out : List (Fin n))
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j) :
    NativeWireGather.Layout m n out.length where
  input := core
  output := dst
  disjoint := hOff
  route j := some (out.get j)

/-- On an arbitrary coherent source input with a clean selected row,
conditioning on the copied reply gives exactly the actual measured
prover response, transported through the copy circuit. -/
theorem nativeSourceSelectedReply_fiber {n m : ℕ} (core : Fin n ↪ Fin m) (out : List (Fin n))
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j) (ψ : QState m)
    (hZero : ∀ x, ψ x ≠ 0 → ∀ j, x (dst j) = false) (raw : Qubits out.length) :
    let L := nativeSourceSelectedReplyLayout core out dst hOff
    markedHistoryFiber (fun x => x ∘ dst) raw (runLayered (NativeWireGather.circuit L) ψ) =
      runLayered (NativeWireGather.circuit L) (project (out.map core) (placedFirstReplyEquiv out core raw) ψ) := by
  intro L
  funext x
  rw [show markedHistoryFiber (fun y => y ∘ dst) raw (runLayered (NativeWireGather.circuit L) ψ) x =
    (if x ∘ dst = raw then runLayered (NativeWireGather.circuit L) ψ x else 0) from rfl,
    NativeWireGather.run_circuit,NativeWireGather.run_circuit]
  set y := NativeWireGather.gatherBasis L x
  by_cases hz : ψ y = 0
  · simp [project,hz]
  have hSource (j : Fin out.length) : y (core (out.get j)) = x (core (out.get j)) :=
    NativeWireGather.gatherBasis_input L x _
  have hDestination (j : Fin out.length) : x (dst j) = y (core (out.get j)) := by
    have h := NativeWireGather.gatherBasis_output L x j
    change y (dst j) = xor (x (dst j)) (x (core (out.get j))) at h
    rw [hZero y hz j,← hSource j] at h
    exact (show ∀ a b : Bool, false = xor a b → a = b from by decide) _ _ h
  let cast : Fin (out.map core).length ≃ Fin out.length := finCongr (List.length_map (as := out) core)
  have hRead (j : Fin (out.map core).length) :
      y ((out.map core).get j) = x (dst (cast j)) := by
    have hc : (out.map core).get j = core (out.get (cast j)) := by
      simp [cast,List.get_eq_getElem,finCongr,Fin.cast]
    rw [hc,hDestination]
  have hMatch : x ∘ dst = raw ↔
      ∀ j : Fin (out.map core).length, y ((out.map core).get j) = placedFirstReplyEquiv out core raw j := by
    constructor
    · intro h j
      change y ((out.map core).get j) = raw (cast j)
      exact (hRead j).trans (congrFun h (cast j))
    · intro h
      funext j
      have hj := h (cast.symm j)
      change y ((out.map core).get (cast.symm j)) = raw (cast (cast.symm j)) at hj
      rw [hRead,Equiv.apply_symm_apply] at hj
      exact hj
  simp only [project,hMatch]

/-- The original selected ciphertext circuit may keep a coherent
duplicate of its measured reply in protected tape. Each projected
continuation contributes exactly its own tape fiber to the Born sum. -/
theorem nativeSourceSelectedReply_event {n m : ℕ} (core : Fin n ↪ Fin m) (out : List (Fin n))
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j) (ψ : QState m)
    (hZero : ∀ x, ψ x ≠ 0 → ∀ j, x (dst j) = false) (W : Layered m)
    (hKeep : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (accept : Qubits m → Bool) :
    let C := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core out dst hOff) ++ W
    (∑ raw : Qubits (out.map core).length, ∑ x : Qubits m, if accept x then
      ‖runLayered C (project (out.map core) raw ψ) x‖^2 else 0) =
      ∑ x : Qubits m, if accept x then ‖runLayered C ψ x‖^2 else 0 := by
  intro C
  let L := nativeSourceSelectedReplyLayout core out dst hOff
  let copy := NativeWireGather.circuit L
  let read (x : Qubits m) := x ∘ dst
  have hRead (l : List (Instr m)) (hl : l ∈ W) (g : Instr m) (hg : g ∈ l)
      (j : Fin m) (hj : historyMixingWire g = some j) (x : Qubits m) (b : Bool) :
      read (Function.update x j b) = read x := by
    funext i
    exact Function.update_of_ne (hKeep l hl g hg j hj i) b x
  have hRun (raw : Qubits out.length) :
      runLayered C (project (out.map core) (placedFirstReplyEquiv out core raw) ψ) =
        markedHistoryFiber read raw (runLayered C ψ) := by
    change runLayered (copy++W) _ = markedHistoryFiber read raw (runLayered (copy++W) ψ)
    simp only [show ∀ φ, runLayered (copy++W) φ = runLayered W (runLayered copy φ) from fun _ => List.foldl_append ..]
    rw [runLayered_historyFiber read raw W hRead,nativeSourceSelectedReply_fiber core out dst hOff ψ hZero raw]
  let f (raw : Qubits (out.map core).length) := ∑ x : Qubits m,
    if accept x then ‖runLayered C (project (out.map core) raw ψ) x‖^2 else 0
  change (∑ raw, f raw) = _
  rw [← (placedFirstReplyEquiv out core).sum_comp f]
  simp only [f,hRun]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  cases accept x
  · simp only [Bool.false_eq_true,if_false,Finset.sum_const_zero]
  · simp only [if_true,markedHistoryFiber]
    rw [Finset.sum_eq_single (read x)]
    · simp
    · intro raw _ hr
      simp [Ne.symm hr]
    · simp

/-- If no prefix instruction mixes a reserved report coordinate,
then the actual prechallenge state still has that coordinate blank.
This includes the case where its tape was allocated at the start. -/
theorem nativeSourceFreshReply_of_mixOff {n m raw : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (dst : Fin raw ↪ Fin m)
    (hOff : ∀ msg, ∀ l ∈ Steane.embedCircuit core (prep++first.nativeResponse msg),
      ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (msg : Str) (x : Qubits m)
    (hx : Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) x ≠ 0)
    (i : Fin raw) : x (dst i) = false := by
  let C := Steane.embedCircuit core (prep++first.nativeResponse msg)
  let read (y : Qubits m) := y (dst i)
  have hRead (l : List (Instr m)) (hl : l ∈ C) (g : Instr m) (hg : g ∈ l)
      (j : Fin m) (hj : historyMixingWire g = some j) (y : Qubits m) (b : Bool) :
      read (Function.update y j b) = read y := Function.update_of_ne (hOff msg l hl g hg j hj i) b y
  have hInitial : markedHistoryFiber read false (zeroState m) = zeroState m := by
    funext y
    by_cases hy : y = fun _ => false
    · subst y
      rfl
    · simp only [markedHistoryFiber,zeroState,hy,if_false,ite_self]
  have hRun : runLayered C (zeroState m) =
      Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) := by
    unfold C
    rw [← Steane.onRegister_zero core,Steane.run_onRegister]
    exact congrArg (Steane.onRegister core) (List.foldl_append ..)
  have h := congrFun (runLayered_historyFiber read false C hRead (zeroState m)) x
  rw [hInitial] at h
  change (if read x = false then runLayered C (zeroState m) x else 0) = _ at h
  rw [hRun] at h
  by_contra hFalse
  have hFalse' : ¬ read x = false := hFalse
  rw [if_neg hFalse'] at h
  exact hx h.symm

/-- Run the entire comparator with its internal protected challenge
reply. Only the original QFHE key and encryption coins remain outside
the guarded native Born probability. -/
theorem nativeSourceGuardedWordValue_recorded_on {n m live : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
    (source : Fin live ↪ Fin m) (out : List (Fin live)) (hOut : first.outW.map core = out.map source)
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, source i ≠ dst j)
    (hFresh : ∀ (msg : Str) (x : Qubits m),
      Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) x ≠ 0 →
      ∀ j, x (dst j) = false)
    (W : PublicSourceResidualWord → Layered m) (tests : List (Fin m × Bool))
    (hKeep : ∀ word, ∀ l ∈ W word, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (word : PublicSourceResidualWord) (q : Question 9) :
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout source out dst hOff)
    nativeSourceGuardedWordValue S κ L first prep core (fun w => copy ++ W w) tests word q =
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
          let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
          let full := Steane.embedCircuit core (prep ++ first.nativeResponse msg) ++ copy ++ W word
          ∑ x : Qubits m, if tests.all (fun p => x p.1 == p.2) then ‖runLayered full (zeroState m) x‖^2 else 0 := by
  intro copy
  unfold nativeSourceGuardedWordValue
  refine congrArg (fun r : ℝ => ((2 : ℝ)^S.genCoins κ L)⁻¹ * r) (Finset.sum_congr rfl fun g _ => ?_)
  refine congrArg (fun r : ℝ => ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * r) (Finset.sum_congr rfl fun c _ => ?_)
  let keys := S.gen κ L (List.ofFn g)
  let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
  let φ := Steane.onRegister core (runLayered first.circ (loadX first.inW (padEnc msg) (runLayered prep (zeroState n))))
  have hFirst : Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) = φ := by
    rw [first.nativeResponse_run,first.responseMatrix_mulVec]
  have hZero (x : Qubits m) (hx : φ x ≠ 0) (j : Fin out.length) : x (dst j) = false :=
    hFresh msg x (hFirst ▸ hx) j
  let accept (x : Qubits m) := tests.all (fun p => x p.1 == p.2)
  have hResponse : runLayered (Steane.embedCircuit core (prep++first.nativeResponse msg)) (zeroState m) = φ := by
    rw [← Steane.onRegister_zero core,Steane.run_onRegister,
      show runLayered (prep++first.nativeResponse msg) (zeroState n) =
        runLayered (first.nativeResponse msg) (runLayered prep (zeroState n)) from List.foldl_append ..,
      hFirst]
  change (∑ raw : Qubits (first.outW.map core).length, ∑ x : Qubits m, if accept x then
      ‖runLayered (copy++W word) (project (first.outW.map core) raw φ) x‖^2 else 0) =
    ∑ x : Qubits m, if accept x then
      ‖runLayered (Steane.embedCircuit core (prep++first.nativeResponse msg) ++ copy ++ W word) (zeroState m) x‖^2 else 0
  rw [hOut,nativeSourceSelectedReply_event source out dst hOff φ hZero (W word) (hKeep word) accept]
  rw [List.append_assoc,show runLayered (_++(copy++W word)) (zeroState m) =
    runLayered (copy++W word) (runLayered (Steane.embedCircuit core (prep++first.nativeResponse msg)) (zeroState m)) from List.foldl_append ..,
    hResponse]

/-- An attempt row outside the entire prechallenge arena begins blank. -/
theorem nativeSourceGuardedWordValue_recorded {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
    (dst : Fin first.outW.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j)
    (W : PublicSourceResidualWord → Layered m) (tests : List (Fin m × Bool))
    (hKeep : ∀ word, ∀ l ∈ W word, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (word : PublicSourceResidualWord) (q : Question 9) :
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hOff)
    nativeSourceGuardedWordValue S κ L first prep core (fun w => copy ++ W w) tests word q =
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
          let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
          let full := Steane.embedCircuit core (prep ++ first.nativeResponse msg) ++ copy ++ W word
          ∑ x : Qubits m, if tests.all (fun p => x p.1 == p.2) then ‖runLayered full (zeroState m) x‖^2 else 0 := by
  have hFresh (msg : Str) (x : Qubits m)
      (hx : Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) x ≠ 0)
      (j : Fin first.outW.length) : x (dst j) = false := by
    have hOutside : Steane.outsideZero core x := by
      by_contra h
      exact hx (if_neg h)
    exact hOutside (dst j) (fun ⟨i,hi⟩ => hOff i j hi)
  exact nativeSourceGuardedWordValue_recorded_on S κ L first prep core core first.outW rfl dst hOff hFresh W tests hKeep word q

end QSampVerif.HNTest.NativeLabel
