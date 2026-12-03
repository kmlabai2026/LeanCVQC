import Theorems.Lem_QSampVerif_CCZNativeHonestSyndromeDecoder
import Theorems.Lem_QSampVerif_ProtocolCCZTypedStaticSteps
import Theorems.Lem_QSampVerif_TriorthogonalHonestNode

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private theorem getD_originalReport {n : ℕ} (raw : Qubits n) (padding : Str) :
    (fun i : Fin n => (List.ofFn raw ++ padding).getD i.val false) = raw := by
  funext i
  have hi : i.val < (List.ofFn raw).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem_ofFn]
  rfl

/-- The runtime's strict syndrome guard reads the original native report and
returns precisely the surviving authenticated pad table. -/
theorem nativeCCZAuthenticatedSyndromeKeys_original {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (raw : Qubits (36*(3*7^v))) (padding : Str) :
    let next := runSyndromeKeys keys
    nativeCCZAuthenticatedSyndromeKeys π keys (List.ofFn raw ++ padding) =
      if zeroSyndromeAccepted v π (syndromeReportKeys next) (syndromeRawPackets raw) then some (syndromeDataKeys next) else none := by
  intro next
  unfold nativeCCZAuthenticatedSyndromeKeys
  have hLen : 36*(3*7^v) ≤ (List.ofFn raw ++ padding).length := by simp
  rw [getD_originalReport]
  simp only [hLen,true_and]
  rfl

/-- The actual strict H guard updates the supplied recipient using the same
original raw Bell label used by the honest amplitude factor. -/
theorem nativeCCZAuthenticatedHKeys_original {v reads : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v reads)
    (a b : Fin reads) (output : Pad (Positions v)) (raw : Qubits (2*(3*7^v))) (padding : Str) :
    nativeCCZAuthenticatedHKeys π keys a b output (List.ofFn raw ++ padding) =
      (decodeBell v π (keys a) (keys b) (nativeBellRawPair (pairs := 1) raw 0)).map
        (fun bits _ => absorbLogicalFrame π output bits.1 bits.2) := by
  unfold nativeCCZAuthenticatedHKeys
  have hLen : 2*(3*7^v) ≤ (List.ofFn raw ++ padding).length := by simp
  have hData : (fun i : Fin ((1*2)*(3*7^v)) => (List.ofFn raw ++ padding).getD i.val false) = raw :=
    getD_originalReport raw padding
  rw [if_pos hLen,hData]

namespace CCZGlobalPreparationLayout

/-- The literal round-zero encoder prepares the three joint outer
codespaces from the original authenticated plus and zero packets. -/
theorem outerEncoderEval_honest {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (η : AmbientPacketReference (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let φ := fun a r => initializeThreeOuterBlocks η (transversalBasis a) r
    let ψ := fun a r => encodeThree (fun _ r => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r) (transversalBasis a) r
    P.roundEval split tracks node member ⟨0,by decide⟩ = nativeOuterEncoderEval place ∧
      runLayered (nativeOuterEncoderEval place).circ (ambientPacketState place (encodeRegister v 42 π keys φ)) =
        ambientPacketState place (encodeRegister v 42 π (runThreeBlockCnotKeys outerEncoderGates keys) ψ) := by
  intro place φ ψ
  refine ⟨rfl,?_⟩
  exact (nativeOuterEncoderEval_run place _).trans (congrArg (ambientPacketState place) (prepareThreeOuterCipher π keys η))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
