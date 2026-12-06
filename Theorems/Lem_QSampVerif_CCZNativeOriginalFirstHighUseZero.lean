import Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadUseInputMass

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- The first original high use location kills each compatible clear
row at a trap hit. The arbitrary child and the complete coherent
reference are present in the very same physical clear row. -/
theorem originalNodeOneBadUseClearRow_firstHigh_zero {v : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : Mask v) (y : Outcomes v split tr π raw b)
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn d = some (.inl j))
    (hTrap : ¬ (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn d (.inl j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked) :
    nativeUseLayerPhysicalClearRead v split tr π raw b q y
      (originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η)) = 0 := by
  let I := CoordinateTriple v × NativeUseOtherData bad
  let coeff (a : CoordinateTriple v) (o : NativeUseOtherData bad) (r : R) :=
    η r * originalNodeOneBadUseCoefficient v bad a o ()
  let z (a : I) := nativeUseOneBadInputColumns v split tr b bad
    (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2
  let ext (a : I) := coeff a.1 a.2
  have hg (i : Fin 14) (hi : i ≠ bad) (a : I) :
      NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage 0 i) (z a i) :=
    nativeUseOneBadInputColumns_good v split tr b bad magic a i hi
  unfold nativeUseLayerPhysicalClearRead
  rw [originalNodeOneBadUseCoefficient_input,nativeUseOneBadBareInput_loads]
  exact nativeUseLayerPlain_oneBad_firstHighInjection_zero (Ref := R) (I := I)
    v split tr π raw b bad q syn d j hFirst hTrap y z ext hg

end QSampVerif.TriorthogonalCCZ
