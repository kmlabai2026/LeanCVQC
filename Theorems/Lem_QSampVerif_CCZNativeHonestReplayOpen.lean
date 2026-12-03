import Theorems.Lem_QSampVerif_CCZNativeHonestReplayPost
import Theorems.Lem_QSampVerif_CCZNativeHonestOpeningBoundary
import Theorems.Lem_QSampVerif_CCZNativeGroupedLogical

set_option autoImplicit false
set_option maxRecDepth 5300
set_option maxHeartbeats 2050000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity CCZInjection TrapCode

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

noncomputable def literalReplayOpeningGain (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : UseBankReports v) (b : UseDecodedRecord) : ℂ :=
  let key := originalNativeUseKeys p
  let aux := literalUseReplayAux split tr π p b
  let z := useBankRawRecord raw
  let preH := nativeUsePreGroupKeys split tr π b key (.hadamard 0)
  let preX := nativeUsePreGroupKeys split tr π b key (.direct 0)
  authenticatedHadamardCoeff v π (preH (useWire 5)) (aux.hadamard 0 0) (aux.hadamard 0 1) (z.1 0) (b.1 0) *
    xBranchScale v (preX (useWire 5)) (z.2.2 0)

/-- The first two literal groups, with all physical resource factors, have
exactly the original verifier's pad trajectory and ideal logical state. -/
theorem honestLiteralUseReplay_opening (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : UseBankReports v) (b : UseDecodedRecord) (ψ : Qubits 6 → Unit → ℂ) (η : QState ambient)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (hη : ∀ s : Fin 10, s.val < 2 → P.PreservesUseMultiplier node member split tr i s η) :
    let aux := literalUseReplayAux split tr π p b
    let k := nativeUseBoundaryWorkingKeys split tr π p b
    let gain := literalControlledUseGain node member split tr i π aux raw b.2.1
    let F := P.honestLiteralUseBoundary node member split tr i π aux
    P.useProjectedPrefix node member split tr i raw (F 0 (k 0) ψ (fun _ => ()) gain η) 2 =
      P.useHistoryPrefix node member split tr i raw 2 ((literalReplayOpeningGain split tr π p raw b) •
        F 2 (k 2) (nativeUseGroupedLogicalTrajectory b ψ 2) (fun _ => ()) gain η) := by
  intro aux k gain F
  let key := originalNativeUseKeys p
  let k1 := useCNOTKeys 0 3 (by decide) key
  let preH := nativeUsePreGroupKeys split tr π b key (.hadamard 0)
  let postH := useHKeys π 5 0 (b.1 0) preH
  let preX := nativeUsePreGroupKeys split tr π b key (.direct 0)
  let g₀ := useAddressPair (0 : Fin 6) 3 (by decide)
  let g₁ := useAddressPair (1 : Fin 6) 4 (by decide)
  let g₂ := useAddressPair (5 : Fin 6) 2 (by decide)
  have h0 : registerCNOTKeys g₀ (k 0) = k1 ∘ useWire := by
    have hh := registerCNOTKeys_useWire (Function.Embedding.refl (Fin 6)) g₀ key
    change registerCNOTKeys g₀ (key ∘ useWire) = k1 ∘ useWire at hh
    have he : k 0 = key ∘ useWire := by
      funext j
      change key (useWire (Fin.ofNat 6 j.val)) = key (useWire j)
      rw [show Fin.ofNat 6 j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
    exact (congrArg (registerCNOTKeys g₀) he).trans hh
  have h1 : registerCNOTKeys g₁ (registerCNOTKeys g₀ (k 0)) = preH ∘ useWire := by
    rw [h0]
    have hh := registerCNOTKeys_useWire (Function.Embedding.refl (Fin 6)) g₁ k1
    exact hh
  have hH : Function.update (registerCNOTKeys g₁ (registerCNOTKeys g₀ (k 0))) 5
      (absorbLogicalFrame π (aux.hadamard 0 1) (b.1 0).1 (b.1 0).2) = postH ∘ useWire := by
    rw [h1]
    have hFresh : aux.hadamard 0 1 = preH (useHadamardEndpoint 0) :=
      (nativeUseFreshHadamard_key split tr π key b 0).symm
    rw [hFresh]
    exact registerHadamardKeys_useWire (Function.Embedding.refl (Fin 6)) 5 π 0 (b.1 0) preH
  have hX : registerCNOTKeys g₂ (Function.update (registerCNOTKeys g₁ (registerCNOTKeys g₀ (k 0))) 5
      (absorbLogicalFrame π (aux.hadamard 0 1) (b.1 0).1 (b.1 0).2)) = preX ∘ useWire := by
    rw [hH]
    exact registerCNOTKeys_useWire (Function.Embedding.refl (Fin 6)) g₂ postH
  have hNext : (fun j : Fin 5 => preX (useWire j.castSucc)) = k 2 := by
    funext j
    change preX (useWire j.castSucc) = preX (useWire (Fin.ofNat 6 j.val))
    rw [show Fin.ofNat 6 j.val = j.castSucc from Fin.ext (Nat.mod_eq_of_lt (lt_trans j.isLt (by decide)))]
  have allAccept := (decodeNativeUse_eq_some_iff_groups split tr π (originalNativeUseAux p) key (useBankRawRecord raw) b).mp hDecode
  have hAcceptH := allAccept (.hadamard 0)
  have hAcceptX := allAccept (.direct 0)
  have result := P.honestLiteralUseBoundary_opening node member split tr i π aux raw η gain (k 0) ψ
    (b.1 0) (useDecodedBit b.2.2 0) hη
  dsimp only at result
  change
    (decodeBell v π ((registerCNOTKeys g₁ (registerCNOTKeys g₀ (k 0))) 5) (aux.hadamard 0 0)
      (raw 0 (0 : Fin 2),raw 0 (1 : Fin 2)) = some (b.1 0)) →
    (decodeRawX (strictDecX (Steane.checks v)) π
      ((registerCNOTKeys g₂ (Function.update (registerCNOTKeys g₁ (registerCNOTKeys g₀ (k 0))) 5
        (absorbLogicalFrame π (aux.hadamard 0 1) (b.1 0).1 (b.1 0).2))) 5) (raw 1 (0 : Fin 1)) =
      some (useDecodedBit b.2.2 0)) → _ at result
  rw [hX,h1] at result
  exact (result hAcceptH hAcceptX).trans (congrArg (fun next : RegisterKeys v 5 =>
    P.useHistoryPrefix node member split tr i raw 2
      (literalReplayOpeningGain split tr π p raw b •
        F 2 next (nativeUseGroupedLogicalTrajectory b ψ 2) (fun _ => ()) gain η)) hNext)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
