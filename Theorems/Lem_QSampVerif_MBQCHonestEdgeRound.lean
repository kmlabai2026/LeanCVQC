import Theorems.Lem_QSampVerif_MBQCNativelyControlledAngle
import Theorems.Lem_QSampVerif_BoundedStackPaddedRound
import Theorems.Lem_QSampVerif_NativeRoundSerializer

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeControlledGates MBQCPadWord
open BoundedStackExecution NativeRoundSerializer
open scoped Matrix

private theorem command_mask_ofFn {n k : ℕ} (wire : Fin (2*k) ↪ Fin n) (b : Qubits k) (j : Fin k) :
    xmask (List.ofFn wire) (padEnc (List.ofFn b)) (wire (payloadWire k j)) = b j := by
  rw [Padded.xmask_ofFn,Steane.replaceBits_inside]
  change paddedBank k (List.ofFn b) (payloadWire k j) = _
  rw [paddedBank_payload]
  have hj : j.val < (List.ofFn b).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_ofFn]

private theorem singletonWord_run {n : ℕ} (w : List (Instr n)) (ψ : QState n) :
    runLayered (singletonLayers [w]) ψ = runLayer w ψ := by
  rw [singletonLayers_run]
  rfl

/-- Honest horizontal round ports with their native presence/value encoding.
The input bank and the phase scratch wire are allocated separately from the
two data qubits. -/
structure MBQCHorizontalPorts (n : ℕ) where
  message : Fin 6 ↪ Fin n
  left : Fin n
  right : Fin n
  scratch : Fin n
  messageLeft : ∀ j, message j ≠ left
  messageRight : ∀ j, message j ≠ right
  messageScratch : ∀ j, message j ≠ scratch
  leftRight : left ≠ right
  leftScratch : left ≠ scratch
  rightScratch : right ≠ scratch

namespace MBQCHorizontalPorts

def angle {n : ℕ} (P : MBQCHorizontalPorts n) : AngleLayout n where
  command := (payloadWire 3).trans P.message
  target := P.left
  scratch := P.scratch
  commandTarget := fun j => P.messageLeft (payloadWire 3 j)
  commandScratch := fun j => P.messageScratch (payloadWire 3 j)
  targetScratch := P.leftScratch

def step {n : ℕ} (P : MBQCHorizontalPorts n) : RoundStep n where
  inW := List.ofFn P.message
  circ := singletonLayers [P.angle.horizontal P.right P.leftRight]
  outW := [P.left]

theorem step_valid {n : ℕ} (P : MBQCHorizontalPorts n) :
    P.step.inW.Nodup ∧ P.step.outW.Nodup ∧ ∀ l ∈ P.step.circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective P.message.injective,by simp [step],singletonLayers_layerOk _⟩

/-- The ordinary message loader writes the three prescribed exponent bits
to exactly the three controls of the physical edge. -/
theorem command_mask {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8) (j : Fin 3) :
    xmask P.step.inW (padEnc (List.ofFn (phaseBits δ))) (P.angle.command j) = phaseBits δ j := by
  change xmask (List.ofFn P.message) (padEnc (List.ofFn (phaseBits δ))) (P.message (payloadWire 3 j)) = _
  exact @command_mask_ofFn n 3 P.message (phaseBits δ) j

/-- Actual round semantics on the command fiber. The only measured data
wire is the consumed first endpoint. -/
theorem step_run {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8) (ψ : QState n) (x : Qubits n)
    (hCommand : ∀ j, x (P.angle.command j) = phaseBits δ j) (hScratch : x P.scratch = false) :
    let loaded := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    runLayered P.step.circ loaded x =
      apply1 (hadamard * gateT ^ δ.val) P.left (runLayer (controlledZ P.left P.right P.leftRight) loaded) x := by
  intro loaded
  let word := P.angle.horizontal P.right P.leftRight
  have hCirc : P.step.circ = singletonLayers [word] := rfl
  have hNorm := (congrArg (fun c => runLayered c loaded) hCirc).trans (singletonWord_run word loaded)
  have hδ : readPhase (fun j => x (P.angle.command j)) = δ :=
    (congrArg readPhase (funext hCommand)).trans (readPhase_bits δ)
  have hPhase := congrArg (fun a : ZMod 8 => apply1 (hadamard * gateT ^ a.val) P.left
    (runLayer (controlledZ P.left P.right P.leftRight) loaded) x) hδ
  exact (congrFun hNorm x).trans ((P.angle.run_horizontal P.right P.leftRight loaded x hScratch).trans hPhase)

end MBQCHorizontalPorts

/-- A public vertical edge requires no instruction or reply. -/
def mbqcVerticalRound {n : ℕ} (a b : Fin n) (h : a ≠ b) : RoundStep n where
  inW := []
  circ := singletonLayers [controlledZ a b h]
  outW := []

theorem mbqcVerticalRound_valid {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    (mbqcVerticalRound a b h).inW.Nodup ∧ (mbqcVerticalRound a b h).outW.Nodup ∧
      ∀ l ∈ (mbqcVerticalRound a b h).circ, LayerOk l :=
  ⟨List.nodup_nil,List.nodup_nil,singletonLayers_layerOk _⟩

theorem mbqcVerticalRound_run {n : ℕ} (a b : Fin n) (h : a ≠ b) (ψ : QState n) (x : Qubits n) :
    runLayered (mbqcVerticalRound a b h).circ ψ x = if x a && x b then -ψ x else ψ x := by
  rw [mbqcVerticalRound,singletonLayers_run]
  exact run_controlledZ a b h ψ x

/-- Physical two-bit downgrade message. The high phase control is kept at
zero and consumes no verifier coin or message. -/
structure MBQCDowngradePorts (n : ℕ) where
  angle : AngleLayout n
  message : Fin 4 ↪ Fin n
  fits : ∀ j : Fin 2, angle.command j.succ = message (payloadWire 2 j)

namespace MBQCDowngradePorts

def correctionBits (τ : ZMod 4) : Qubits 2 := (bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm τ)

private theorem decode_correctionBits (τ : ZMod 4) :
    (readPhase (Fin.cons false (correctionBits τ))).val = τ.val := by
  revert τ
  decide

def step {n : ℕ} (P : MBQCDowngradePorts n) : RoundStep n where
  inW := List.ofFn P.message
  circ := singletonLayers [P.angle.turn]
  outW := []

theorem step_valid {n : ℕ} (P : MBQCDowngradePorts n) :
    P.step.inW.Nodup ∧ P.step.outW.Nodup ∧ ∀ l ∈ P.step.circ, LayerOk l :=
  ⟨List.nodup_ofFn_ofInjective P.message.injective,List.nodup_nil,singletonLayers_layerOk _⟩

theorem command_mask {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (j : Fin 2) :
    xmask P.step.inW (padEnc (List.ofFn (correctionBits τ))) (P.angle.command j.succ) = correctionBits τ j := by
  rw [P.fits]
  exact command_mask_ofFn P.message (correctionBits τ) j

theorem step_run {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (ψ : QState n) (x : Qubits n)
    (hZero : x (P.angle.command 0) = false) (hCommand : ∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits τ j)
    (hScratch : x P.angle.scratch = false) :
    let loaded := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    runLayered P.step.circ loaded x = apply1 (gateT ^ τ.val) P.angle.target loaded x := by
  intro loaded
  have hCmd : (fun j => x (P.angle.command j)) = Fin.cons false (correctionBits τ) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hZero
    · exact hCommand i
  have hCirc : P.step.circ = singletonLayers [P.angle.turn] := rfl
  have hNorm := (congrArg (fun c => runLayered c loaded) hCirc).trans (singletonWord_run P.angle.turn loaded)
  have hVal : (readPhase (fun j => x (P.angle.command j))).val = τ.val :=
    (congrArg (fun b => (readPhase b).val) hCmd).trans (decode_correctionBits τ)
  have hPhase := congrArg (fun k : ℕ => apply1 (gateT ^ k) P.angle.target loaded x) hVal
  exact (congrFun hNorm x).trans ((P.angle.run_turn loaded x hScratch).trans hPhase)

end MBQCDowngradePorts

end QSampVerif
