import Theorems.Lem_QSampVerif_CCZNativeUseMemberOrder
import Theorems.Lem_QSampVerif_CCZNativeHonestLocalCCZ

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1850000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

/-- The literal original target invocation implements its logical CCZ
even under independent private reorderings of the three controlled pairs.
The input and retained output share the same reordered physical chart. -/
theorem nativeLocalUsePrefix_honestOrderedCCZ {v ambient : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (order : Fin 3 → Bool) (place : Fin (Fintype.card UseBankPacket) × Fin (3*7^v) ↪ Fin ambient)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)
    (ψ : Qubits 3 → AmbientPacketReference (orderedNativeUsePlace order place) → ℂ)
    (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → AmbientPacketReference (orderedNativeUsePlace order place) → ℂ)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b) :
    let chosen := useDecodedBit b.2.2
    let q := orderedNativeUsePlace order place
    let initial := literalLocalCCZInput split tr chosen i π p raw b ψ extra
    let result : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference q → ℂ := fun a r =>
      let keys : RegisterKeys v 3 := nativeUseBoundaryWorkingKeys split tr π p b 10
      let work : RegisterBasis v 3 := fun j => a (useBankPacketIndex (useBankWorkingRole chosen 10 j))
      let coeff := nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw)
        (useBankLowerReport chosen a)
      if literalLocalUseReports split tr chosen i a = raw then
        coeff * encodeRegister v 3 π keys (logicalInstruction (.ccz 0 1 2) ψ) work r *
          extra (literalUseInactiveBankBasis chosen a) r
      else 0
    nativeLocalUsePrefix split tr (orderedNativeUseMembers chosen order) i raw place (ambientPacketState q initial) 10 =
      ambientPacketState q result := by
  intro chosen q initial result
  rw [nativeLocalUsePrefix_ordered split tr chosen order i raw place (ambientPacketState q initial) 10,
    nativeLocalUsePrefix_run split tr chosen i raw q initial 10]
  apply congrArg (ambientPacketState q)
  funext a r
  exact nativeLocalBankPrefix_honestCCZ split tr chosen i π p raw b ψ extra hDecode (fun _ => rfl) a r

end QSampVerif.TriorthogonalCCZ
