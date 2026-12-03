import Theorems.Lem_QSampVerif_ProtocolPreparedBinaryResource
import Theorems.Lem_QSampVerif_ProtocolFourGadgetCSS
import Theorems.Lem_QSampVerif_ProtocolGadgetTerminalHonest

set_option autoImplicit false
set_option maxRecDepth 8600
set_option maxHeartbeats 4100000

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation PauliBinary GardenHose TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

private abbrev Word (n : ℕ) := Fin n → ZMod 2

theorem flattenGadgetPacketKeys_binaryResourcePads {v : ℕ}
    (p : Word (PreparationTreeKind.cnotPair.resourceRows v) × Word (PreparationTreeKind.cnotPair.resourceRows v)) :
    flattenGadgetPacketKeys (PreparationTreeKind.cnotPair.binaryResourcePads v p) = p := by
  let E : Fin 32 × Fin (3*7^v) ≃ Fin (PreparationTreeKind.cnotPair.resourceRows v) := finProdFinEquiv
  have h (g : Word (PreparationTreeKind.cnotPair.resourceRows v)) (i : Fin (PreparationTreeKind.cnotPair.resourceRows v)) :
      g (PreparationTreeKind.cnotPair.flattenedResource v ((E.symm i).1,(finProdFinEquiv : Positions v ≃ _).symm (E.symm i).2)) = g i := by
    change g (E ((E.symm i).1,(finProdFinEquiv : Positions v ≃ _)
      ((finProdFinEquiv : Positions v ≃ _).symm (E.symm i).2))) = _
    rw [Equiv.apply_symm_apply,Prod.eta,Equiv.apply_symm_apply]
  exact Prod.ext (funext (h p.1)) (funext (h p.2))

/-- The binary root from the Four ledger, after the literal terminal
CNOT, is precisely the two ordered Section 10/11 member columns with
the native verifier's routed output pad table. -/
theorem wordPad_plainResourceColumn_decoratedPair (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v)))
    (p : Word (PreparationTreeKind.cnotPair.resourceRows v) × Word (PreparationTreeKind.cnotPair.resourceRows v))
    (x : Word (PreparationTreeKind.cnotPair.resourceRows v)) :
    let final := gadgetTerminalPacketKeys (PreparationTreeKind.cnotPair.binaryResourcePads v p)
    (wordPadMatrix p *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π) ((gadgetTerminalLayer v).pullback x) =
      ∏ m : Bool, indexedCipherColumn (reportPerm v π)
        (fun e : GadgetMemberEndpoint 2 => final (cnotGadgetEndpoints ((m,e.1),e.2)))
        (decoratedRoutedMember (m ^^ order) 0 1)
        (fun e q => packetBit ((bitsEquiv _ x) (gadgetTerminalLayout v (((m,e.1),e.2),finProdFinEquiv q)))) := by
  intro final
  let n := PreparationTreeKind.cnotPair.resourceRows v
  let e : Fin n ↪ Fin n := Function.Embedding.refl _
  let input : Qubits n := bitsEquiv _ x
  have h := congrFun (gadgetTerminalEval_honestIndexedPair e π order
    (PreparationTreeKind.cnotPair.binaryResourcePads v p) (fun _ => 1) (fun _ _ _ => rfl)) input
  rw [flattenGadgetPacketKeys_binaryResourcePads,← plainResourceColumn_cnotPair] at h
  let ψ (a : Qubits n) := (wordPadMatrix p *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π)
    ((bitsEquiv _).symm (a ∘ e))
  change runLayered (gadgetTerminalCircuit v e) (fun y => ψ y * 1) input = _ at h
  simp only [mul_one] at h
  rw [gadgetTerminalCircuit_run] at h
  have hX : (bitsEquiv n).symm (input ∘ e) = x := (bitsEquiv n).symm_apply_apply _
  let write := bitsEquiv n ((gadgetTerminalLayer v).pullback x)
  have hRead : Steane.replaceBits e input write ∘ e = write := by
    funext q
    exact Steane.replaceBits_inside e input write q
  rw [hX] at h
  change (wordPadMatrix p *ᵥ PreparationTreeKind.cnotPair.plainResourceColumn v order π)
    ((bitsEquiv n).symm (Steane.replaceBits e input write ∘ e)) = _ at h
  rw [hRead,show (bitsEquiv n).symm write = (gadgetTerminalLayer v).pullback x from (bitsEquiv n).symm_apply_apply _] at h
  exact h

end

end QSampVerif.PreparationTreeKind
