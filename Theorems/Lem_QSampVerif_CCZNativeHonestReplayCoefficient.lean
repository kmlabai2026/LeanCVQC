import Theorems.Lem_QSampVerif_CCZNativeHonestReplayFull

set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 2800000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection GardenHose
open scoped Matrix BigOperators

variable {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
variable (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
variable (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)

/-- The exact lower-track amplitudes on the sharp original record,
before merging them with the other literal branch gains. -/
noncomputable def literalReplayRawLowerGain (down : Fin 3 → Fin 2 → Report v) : ℂ :=
  let aux := literalUseReplayAux split tr π p b
  ∏ g : Fin 3, controlledCNOTRawScalar split tr π (aux.left g) (aux.right g) (aux.output g) (useDecodedBit b.2.2 g)
    ((useBankRawRecord raw).2.1 g) (b.2.1 g) (down g)

private theorem logicalPhysicalMask_false (π : Equiv.Perm (Positions v)) : logicalPhysicalMask π false = 0 := by
  funext j
  simp [logicalPhysicalMask,dataMask,Function.comp_apply]

/-- The literal physical coefficient equals the independently normalized
chronological coefficient on the original raw and lower packet words. -/
theorem nativeAcceptedCoeff_eq_literalReplay (down : Fin 3 → Fin 2 → Report v)
    (hDecode : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b) :
    nativeAcceptedCoeff split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) down =
      (branchScale : ℂ) * CCZGlobalPreparationLayout.literalReplayEndGain split tr π p raw b *
        literalReplayRawLowerGain split tr π p raw b down := by
  let z := useBankRawRecord raw
  let original := originalNativeUseKeys p
  let auxiliary := originalNativeUseAux p
  let aux := literalUseReplayAux split tr π p b
  let key := nativeUsePreGroupKeys split tr π b original
  have allAccept := (decodeNativeUse_eq_some_iff_groups split tr π auxiliary original z b).mp hDecode
  have hH₀ : decodeBell v π (key (.hadamard 0) (useWire 5)) (auxiliary.1 0) (z.1 0) = some (b.1 0) :=
    allAccept (.hadamard 0)
  have hH₁ : decodeBell v π (key (.hadamard 1) (useWire 1)) (auxiliary.1 1) (z.1 1) = some (b.1 1) :=
    allAccept (.hadamard 1)
  have hH₂ : decodeBell v π (key (.hadamard 2) (useWire 1)) (auxiliary.1 2) (z.1 2) = some (b.1 2) :=
    allAccept (.hadamard 2)
  have hH₃ : decodeBell v π (key (.hadamard 3) (useWire 2)) (auxiliary.1 3) (z.1 3) = some (b.1 3) :=
    allAccept (.hadamard 3)
  have hX : decodeRawX (strictDecX (Steane.checks v)) π (key (.direct 0) (useWire 5)) (z.2.2 0) =
      some (useDecodedBit b.2.2 0) := allAccept (.direct 0)
  have hZ₁ : decodeRawZ (strictDecZ (Steane.checks v)) π (key (.direct 1) (useWire 4)) (z.2.2 1) =
      some (useDecodedBit b.2.2 1) := allAccept (.direct 1)
  have hZ₂ : decodeRawZ (strictDecZ (Steane.checks v)) π (key (.direct 2) (useWire 3)) (z.2.2 2) =
      some (useDecodedBit b.2.2 2) := allAccept (.direct 2)
  have hC (g : Fin 3) : decodeBellPairs v 8 π (aux.left g) (aux.right g) (z.2.1 g) = some (b.2.1 g) :=
    literalUseReplayAux_acceptControl split tr π p raw b hDecode g
  have hHKey (g : Fin 4) :
      key (.hadamard g) (useHadamardEndpoint g) = aux.hadamard g 1 :=
    nativeUseFreshHadamard_key split tr π original b g
  have hOutput (g : Fin 3) : (fun j => key (.controlled g) (useControlledEndpoint g j)) = aux.output g :=
    funext fun j => nativeUseFreshControlled_keys split tr π original b g j
  let k₂ := useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) (originalNativeUseKeys p))
  let k₃ := useHKeys π 5 0 (b.1 0) k₂
  let k₄ := useCNOTKeys 5 2 (by decide) k₃
  let k₅ := useHKeys π 1 1 (b.1 1) k₄
  let k₆ := useControlledCNOTKeys split tr π 0 0 1 (useDecodedBit b.2.2 0) (b.2.1 0) k₅
  let k₇ := useHKeys π 1 2 (b.1 2) k₆
  let k₈ := usePauliKeys π 2 false (useDecodedBit b.2.2 0) k₇
  let k₉ := useControlledCNOTKeys split tr π 1 0 2 (useDecodedBit b.2.2 1) (b.2.1 1) k₈
  let k₁₀ := usePauliKeys π 1 (useDecodedBit b.2.2 1) false k₉
  let k₁₁ := useControlledCNOTKeys split tr π 2 1 2 (useDecodedBit b.2.2 2) (b.2.1 2) k₁₀
  let k₁₂ := usePauliKeys π 0 (useDecodedBit b.2.2 2) false k₁₁
  change decodeBell v π (k₂ (useWire 5)) ((originalNativeUseAux p).1 0) (z.1 0) = some (b.1 0) at hH₀
  change decodeBell v π (k₄ (useWire 1)) ((originalNativeUseAux p).1 1) (z.1 1) = some (b.1 1) at hH₁
  change decodeBell v π (k₆ (useWire 1)) ((originalNativeUseAux p).1 2) (z.1 2) = some (b.1 2) at hH₂
  change decodeBell v π (k₁₂ (useWire 2)) ((originalNativeUseAux p).1 3) (z.1 3) = some (b.1 3) at hH₃
  change decodeRawX (strictDecX (Steane.checks v)) π (k₄ (useWire 5)) (z.2.2 0) = some (useDecodedBit b.2.2 0) at hX
  change decodeRawZ (strictDecZ (Steane.checks v)) π (k₈ (useWire 4)) (z.2.2 1) = some (useDecodedBit b.2.2 1) at hZ₁
  change decodeRawZ (strictDecZ (Steane.checks v)) π (k₁₀ (useWire 3)) (z.2.2 2) = some (useDecodedBit b.2.2 2) at hZ₂
  have hC₀ := hC 0
  change decodeBellPairs v 8 π (nativeControlledReadKeys split tr ((originalNativeUseAux p).2 0) k₅ 0 1).1
    (nativeControlledReadKeys split tr ((originalNativeUseAux p).2 0) k₅ 0 1).2 (z.2.1 0) = some (b.2.1 0) at hC₀
  have hC₁ := hC 1
  change decodeBellPairs v 8 π (nativeControlledReadKeys split tr ((originalNativeUseAux p).2 1) k₈ 0 2).1
    (nativeControlledReadKeys split tr ((originalNativeUseAux p).2 1) k₈ 0 2).2 (z.2.1 1) = some (b.2.1 1) at hC₁
  have hC₂ := hC 2
  change decodeBellPairs v 8 π (nativeControlledReadKeys split tr ((originalNativeUseAux p).2 2) k₁₀ 1 2).1
    (nativeControlledReadKeys split tr ((originalNativeUseAux p).2 2) k₁₀ 1 2).2 (z.2.1 2) = some (b.2.1 2) at hC₂
  let rawStages : UseInstructionBranches v nativeUseInstructions :=
    ((),(),z.1 0,(),z.2.2 0,z.1 1,(z.2.1 0,down 0),z.1 2,(),z.2.2 1,
      (z.2.1 1,down 1),(),z.2.2 2,(z.2.1 2,down 2),(),z.1 3,())
  unfold nativeAcceptedCoeff
  rw [hDecode,show nativeUseBranchEquiv v (useBankRawRecord raw,down) = rawStages from rfl]
  simp only [Option.elim_some,nativeUseInstructions,rawStages,nativeUseFactors,
    NativeUseInstruction.branchFactor,Option.bind_some,Option.map_some,Bool.true_and,Bool.false_and]
  rw [hH₀]
  simp only [Option.bind_some,Option.map_some]
  rw [if_pos hX]
  simp only [Option.bind_some]
  rw [hH₁]
  simp only [Option.bind_some,Option.map_some]
  rw [hC₀]
  simp only [Option.bind_some,Option.map_some]
  rw [hH₂]
  simp only [Option.bind_some,Option.map_some]
  rw [if_pos hZ₁]
  simp only [Option.bind_some]
  rw [hC₁]
  simp only [Option.bind_some,Option.map_some]
  rw [if_pos hZ₂]
  simp only [Option.bind_some]
  rw [hC₂]
  simp only [Option.bind_some,Option.map_some]
  rw [hH₃]
  simp only [Option.bind_some,Option.map_some,Option.elim_some]
  have hHKey₀ := hHKey 0
  change k₂ (useHadamardEndpoint 0) = aux.hadamard 0 1 at hHKey₀
  have hHKey₁ := hHKey 1
  change k₄ (useHadamardEndpoint 1) = aux.hadamard 1 1 at hHKey₁
  have hHKey₂ := hHKey 2
  change k₆ (useHadamardEndpoint 2) = aux.hadamard 2 1 at hHKey₂
  have hHKey₃ := hHKey 3
  change k₁₂ (useHadamardEndpoint 3) = aux.hadamard 3 1 at hHKey₃
  have hO₀ := hOutput 0
  change (fun j => k₅ (useControlledEndpoint 0 j)) = aux.output 0 at hO₀
  have hO₁ := hOutput 1
  change (fun j => k₈ (useControlledEndpoint 1 j)) = aux.output 1 at hO₁
  have hO₂ := hOutput 2
  change (fun j => k₁₀ (useControlledEndpoint 2 j)) = aux.output 2 at hO₂
  dsimp only [k₂,k₃,k₄,k₅,k₆,k₇,k₈,k₉,k₁₀,k₁₁,k₁₂] at hHKey₀ hHKey₁ hHKey₂ hHKey₃ hO₀ hO₁ hO₂
  rw [hHKey₀,hHKey₁,hHKey₂,hHKey₃,hO₀,hO₁,hO₂]
  unfold CCZGlobalPreparationLayout.literalReplayEndGain literalReplayRawLowerGain
    CCZGlobalPreparationLayout.literalReplayOpeningGain CCZGlobalPreparationLayout.literalReplayLaterHGain
    CCZGlobalPreparationLayout.literalReplayDirectZGain CCZGlobalPreparationLayout.literalReplayControlPhase
  simp only [Fin.prod_univ_three,logicalPhysicalMask_false,dotProduct_zero,PauliBinary.sign_zero,one_mul,mul_one,
    if_neg (by decide : (0 : Fin 3) ≠ 1),if_neg (by decide : (0 : Fin 3) ≠ 2),
    if_neg (by decide : (2 : Fin 3) ≠ 1),if_true]
  let H₀ := authenticatedHadamardCoeff v π (k₂ (useWire 5)) (aux.hadamard 0 0) (aux.hadamard 0 1) (z.1 0) (b.1 0)
  let H₁ := authenticatedHadamardCoeff v π (k₄ (useWire 1)) (aux.hadamard 1 0) (aux.hadamard 1 1) (z.1 1) (b.1 1)
  let H₂ := authenticatedHadamardCoeff v π (k₆ (useWire 1)) (aux.hadamard 2 0) (aux.hadamard 2 1) (z.1 2) (b.1 2)
  let H₃ := authenticatedHadamardCoeff v π (k₁₂ (useWire 2)) (aux.hadamard 3 0) (aux.hadamard 3 1) (z.1 3) (b.1 3)
  let D₀ := xBranchScale v (k₄ (useWire 5)) (z.2.2 0)
  let D₁ := zBranchScale v (k₈ (useWire 4)) (z.2.2 1)
  let D₂ := zBranchScale v (k₁₀ (useWire 3)) (z.2.2 2)
  let C₀ := controlledCNOTRawScalar split tr π (aux.left 0) (aux.right 0) (aux.output 0)
    (useDecodedBit b.2.2 0) (z.2.1 0) (b.2.1 0) (down 0)
  let C₁ := controlledCNOTRawScalar split tr π (aux.left 1) (aux.right 1) (aux.output 1)
    (useDecodedBit b.2.2 1) (z.2.1 1) (b.2.1 1) (down 1)
  let C₂ := controlledCNOTRawScalar split tr π (aux.left 2) (aux.right 2) (aux.output 2)
    (useDecodedBit b.2.2 2) (z.2.1 2) (b.2.1 2) (down 2)

  let F₁ := PauliBinary.sign ((k₉ (useWire 1)).z ⬝ᵥ logicalPhysicalMask π (useDecodedBit b.2.2 1))
  let F₂ := PauliBinary.sign ((k₁₁ (useWire 0)).z ⬝ᵥ logicalPhysicalMask π (useDecodedBit b.2.2 2))
  change (branchScale : ℂ) * (H₀ * (D₀ * (H₁ * (C₀ * (H₂ * (D₁ * (C₁ * (F₁ * (D₂ * (C₂ * (F₂ * H₃))))))))))) =
    (branchScale : ℂ) * (H₀ * D₀ * H₁ * H₂ * D₁ * F₁ * D₂ * F₂ * H₃) * (C₀ * C₁ * C₂)
  ring


end QSampVerif.TriorthogonalCCZ
