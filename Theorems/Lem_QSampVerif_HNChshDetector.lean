import Theorems.Lem_QSampVerif_HNChshCircuitInput
import Theorems.Lem_QSampVerif_NativePacketBanks

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeForgottenReport NativePacket

def chshLiftFirst {n : ℕ} (first : RoundStep n) : RoundStep (chshAuxWidth first.outW) where
  inW := first.inW.map (chshOriginalWires first.outW)
  circ := Steane.embedCircuit (chshOriginalWires first.outW) first.circ
  outW := []

theorem chshLiftFirst_nodup {n : ℕ} (first : RoundStep n) (h : first.inW.Nodup) :
    (chshLiftFirst first).inW.Nodup := h.map (chshOriginalWires first.outW).injective

abbrev chshPacketWidth {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) :=
  width keyCap cipherCap (chshLiftFirst first).inW.length

abbrev chshDetectorWidth {n : ℕ} (first : RoundStep n) (keyCap cipherCap : ℕ) :=
  chshAuxWidth first.outW + chshPacketWidth first keyCap cipherCap

def chshControl {n : ℕ} (out : List (Fin n)) : Fin (chshAuxWidth out) :=
  dataWire (n + 1) (out.map Fin.succ).length 0

private theorem flip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Qubits n => Function.update x i (!x i)) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

private def flipped {n : ℕ} (i : Fin n) : Qubits n ≃ Qubits n where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv := flip_involutive i
  right_inv := flip_involutive i

private theorem flip_event {n : ℕ} (i : Fin n) (φ : QState n) :
    (∑ x : Qubits n, if x i then ‖runLayered [[Instr.x i]] φ x‖ ^ 2 else 0) =
      ∑ x : Qubits n, if !(x i) then ‖φ x‖ ^ 2 else 0 := by
  have h (x : Qubits n) : runLayered [[Instr.x i]] φ x = φ (flipped i x) := x_apply_update i φ x
  simp only [h]
  apply Fintype.sum_equiv (flipped i)
  intro x
  have hi : (flipped i x) i = !(x i) := Function.update_self _ _ _
  simp [hi]

/-- Reconstruct the public packet, use the physical first response, forget its
report coherently, and compute the one-bit anticommutator test. -/
def chshDetector {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup)
    (wire : Fin n) (keyCap cipherCap : ℕ) : Layered (chshDetectorWidth first keyCap cipherCap) :=
  let core := coreWire (chshAuxWidth first.outW) (chshPacketWidth first keyCap cipherCap)
  let W := forgottenCHSHCircuit first.outW second (chshSecondQuestion false) (chshSecondQuestion true) wire
  response (chshLiftFirst first) (chshLiftFirst_nodup first hIn) keyCap cipherCap ++
    Steane.embedCircuit core (W ++ [[.x (chshControl first.outW)]])

def chshDetectorGateBound {n : ℕ} (first second : RoundStep n) (keyCap cipherCap : ℕ) : ℕ :=
  (keyCap + 1) * (cipherCap + 1) * (first.inW.length * 1902058) + first.inW.length +
    numInstr first.circ + first.outW.length + 16 * (n + numInstr second.circ) + 9

theorem chshDetector_numInstr_le {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup)
    (wire : Fin n) (keyCap cipherCap : ℕ) :
    numInstr (chshDetector first second hIn wire keyCap cipherCap) ≤
      chshDetectorGateBound first second keyCap cipherCap := by
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u ++ v) = numInstr u + numInstr v := by simp [numInstr]
  have hFirst := response_numInstr_le (chshLiftFirst first) (chshLiftFirst_nodup first hIn) keyCap cipherCap
  have hw : (chshLiftFirst first).inW.length = first.inW.length := List.length_map _
  have hLift : numInstr (chshLiftFirst first).circ = numInstr first.circ :=
    NativeRoutedLookup.embedCircuit_numInstr _ _
  have hBound := hFirst.trans_eq (by
    rw [hw, hLift] :
    _ = (keyCap + 1) * (cipherCap + 1) * (first.inW.length * 1902058) + first.inW.length + numInstr first.circ)
  have hCopy : numInstr (copyReport (shiftedReportWires first.outW)) ≤ first.outW.length :=
    (copyReport_gate_count (shiftedReportWires first.outW)).trans_eq (List.length_map _)
  have hW := second.nativeCHSHInterference_numInstr_le (chshSecondQuestion false) (chshSecondQuestion true) wire
  have oneGate {m : ℕ} (i : Fin m) : numInstr [[Instr.x i]] = 1 := rfl
  simp only [chshDetector, hApp, forgottenCHSHCircuit, NativeForgottenReport.runWithForgottenReport,
    NativeRoutedLookup.embedCircuit_numInstr, oneGate, chshDetectorGateBound]
  omega

set_option maxHeartbeats 700000 in
theorem chshDetector_event {n : ℕ} (first second : RoundStep n) (hIn : first.inW.Nodup)
    (wire : Fin n) (hHead : second.outW.head? = some wire) {keyCap cipherCap : ℕ}
    (ψ : QState n) (ek ct : Str) (hKey : ek.length ≤ keyCap) (hCT : ct.length ≤ cipherCap) :
    let w := (chshLiftFirst first).inW.length
    let p := chshPacketWidth first keyCap cipherCap
    let D := chshDetector first second hIn wire keyCap cipherCap
    let i := coreWire (chshAuxWidth first.outW) p (chshControl first.outW)
    (∑ x : Qubits (chshDetectorWidth first keyCap cipherCap), if x i then
      ‖runLayered D (withPacket (chshFreshInput first.outW ψ) (initial keyCap cipherCap w ek ct)) x‖ ^ 2 else 0) =
      chshPacketValue first second ψ ek ct := by
  let w := (chshLiftFirst first).inW.length
  let p := chshPacketWidth first keyCap cipherCap
  let d := chshAuxWidth first.outW
  let R := response (chshLiftFirst first) (chshLiftFirst_nodup first hIn) keyCap cipherCap
  let W : Layered d := forgottenCHSHCircuit first.outW second (chshSecondQuestion false) (chshSecondQuestion true) wire
  let j := chshControl first.outW
  let gate : Layered d := [[.x j]]
  let bank := initial keyCap cipherCap w ek ct
  let bank' := Steane.replaceBits (outputWire keyCap cipherCap w) bank
    (fun i => (padEnc (tup [ek, ct])).getD i.val false)
  let input := withPacket (chshFreshInput first.outW ψ) bank
  let φ := chshFreshInput first.outW (runLayered first.circ (loadX first.inW (padEnc (tup [ek, ct])) ψ))
  have hStep := response_run (chshLiftFirst first) (chshLiftFirst_nodup first hIn)
    (chshFreshInput first.outW ψ) ek ct hKey hCT bank (initial_input ek ct) (initial_records ek ct)
    (initial_clean ek ct) (initial_result ek ct)
  change runLayered R input = withPacket
    (runLayered (chshLiftFirst first).circ (loadX (chshLiftFirst first).inW (padEnc (tup [ek, ct]))
      (chshFreshInput first.outW ψ))) bank' at hStep
  have hRun : runLayered (chshLiftFirst first).circ (loadX (chshLiftFirst first).inW (padEnc (tup [ek, ct]))
      (chshFreshInput first.outW ψ)) = φ :=
    embed_chshFreshInput first.outW first.circ first.inW (padEnc (tup [ek, ct])) ψ
  have hDetector : runLayered (chshDetector first second hIn wire keyCap cipherCap) input =
      withPacket (runLayered (W ++ gate) φ) bank' := by
    let E := Steane.embedCircuit (coreWire d p) (W ++ gate)
    change runLayered (R ++ E) input = _
    calc
      _ = runLayered E (runLayered R input) := List.foldl_append
      _ = runLayered E (withPacket φ bank') := congrArg (runLayered E)
        (hStep.trans (congrArg (fun v => withPacket v bank') hRun))
      _ = _ := withPacket_embed _ _ _
  let measure (ζ : QState (d + p)) : ℝ :=
    ∑ x : Qubits (d + p), if (x ∘ coreWire d p) j then ‖ζ x‖ ^ 2 else 0
  have hFlip : runLayered (W ++ gate) φ = runLayered gate (runLayered W φ) := List.foldl_append
  change measure (runLayered (chshDetector first second hIn wire keyCap cipherCap) input) = _
  calc
    _ = measure (withPacket (runLayered (W ++ gate) φ) bank') := congrArg measure hDetector
    _ = ∑ y : Qubits d, if y j then ‖runLayered (W ++ gate) φ y‖ ^ 2 else 0 :=
      withPacket_event (runLayered (W ++ gate) φ) bank' (fun y => y j)
    _ = ∑ y : Qubits d, if !(y j) then ‖runLayered W φ y‖ ^ 2 else 0 := by
      rw [hFlip]
      exact flip_event j _
    _ = _ := (chshPacketValue_eq_native first second ψ ek ct wire hHead).symm

end QSampVerif.HNTest
