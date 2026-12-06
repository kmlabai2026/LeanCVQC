import Theorems.Lem_QSampVerif_ProtocolTargetActualNativeGuard
import Theorems.Lem_QSampVerif_ProtocolTargetCounterfactualPath
import Theorems.Lem_QSampVerif_NativeAdaptivePairedCommands

set_option autoImplicit false
set_option maxHeartbeats 2550000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev Samples (C : TargetCircuit) := Qubits C.outW.length

/-- Pair the literal original target output using its actual physical input and native pad guards.
The complete arbitrary raw reply path and all of its ciphertext operations remain in the comparison. -/
theorem targetNativeAcceptedOutput_of_pairedPhysicalInput {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (order : Orders lam C) (keys : TargetPhysicalPadInput v lam C)
    (P : Prover) (start : ℕ) (next other : Transcript → Str) (out out' : Transcript → Option Str)
    (past prior : Transcript) (z : Samples C) (send : Orders lam C → ℕ → Str) :
    let count := (targetReadRounds lam C).length
    let width := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
    let guard (cb : Transcript → Str) (history : Transcript) (a : Path P start count) (d : TargetStrictGateTape lam C) :=
      let b := (d.withOutput z).padRefinement order
      let p := keys.tape π split tracks b
      (targetNativePauliPath_adaptive π cap b z P cb start a history).passes 0 count
        (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b p).1
    let select (d : TargetStrictGateTape lam C) := targetCCZOrderSelectorsEquiv lam C
      ((d.withOutput z).padRefinement (fun _ => false)).ccz order
    let spec (cb : Transcript → Str) (output : Transcript → Option Str) (history : Transcript) :=
      ∀ a : Path P start count,
        let full := adaptiveResourceHistory P cb start count a history
        (output full = some (List.ofFn z) → width ∧ ∃ d, guard cb history a d) ∧
        (width → ∀ d, guard cb history a d → output full = some (List.ofFn z) ∧
          ∀ j < count, cb (full.take (history.length+j)) = send (select d) j)
    spec next out past → spec other out' prior →
    ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      nativeAcceptedOutput P next out start count past ρ (List.ofFn z) =
        nativeAcceptedOutput P other out' start count prior ρ (List.ofFn z) := by
  intro count width guard select spec hLeft hRight ρ
  rw [nativeAcceptedOutput_pathTrace,nativeAcceptedOutput_pathTrace]
  apply Finset.sum_congr rfl
  intro a _
  let L := adaptiveResourceHistory P next start count a past
  let R := adaptiveResourceHistory P other start count a prior
  have hGuard (d : TargetStrictGateTape lam C) : guard next past a d ↔ guard other prior a d :=
    targetNativePauliPath_adaptive_passes_prefix_congr π cap ((d.withOutput z).padRefinement order) z
      P next other start a past prior _
  have hL := hLeft a
  have hR := hRight a
  change (if out L = some (List.ofFn z) then _ else _) = (if out' R = some (List.ofFn z) then _ else _)
  by_cases hAccepted : out L = some (List.ofFn z)
  · obtain ⟨hFit,d,hd⟩ := hL.1 hAccepted
    obtain ⟨_,hCommandL⟩ := hL.2 hFit d hd
    obtain ⟨hSample,hCommandR⟩ := hR.2 hFit d ((hGuard d).1 hd)
    rw [if_pos hAccepted,if_pos hSample]
    rw [adaptivePathKraus_eq_of_pairedCommands P next other start count a past prior
      (fun j hj => (hCommandL j hj).trans (hCommandR j hj).symm)]
  · have hFail : out' R ≠ some (List.ofFn z) := by
      intro hPass
      obtain ⟨hFit,d,hd⟩ := hR.1 hPass
      exact hAccepted (hL.2 hFit d ((hGuard d).2 hd)).1
    rw [if_neg hAccepted,if_neg hFail]

end
end QSampVerif
