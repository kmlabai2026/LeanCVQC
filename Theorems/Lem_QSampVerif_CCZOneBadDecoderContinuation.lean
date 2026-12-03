import Theorems.Lem_QSampVerif_CCZOneBadDecoderWeight

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ PauliBinary
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Tape (v : ℕ) := ∀ k : Fin (14*10), W v k × W v k
private abbrev B (v : ℕ) := BinaryWord (DecoderPositions (Positions v))

abbrev NativeOneBadDecoderRefinement (v : ℕ) (π : Equiv.Perm (Positions v)) :=
  (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)

/-- The original Bell input and records of one retained decoder
continuation. The reference contains every fresh unmeasured endpoint. -/
structure NativeDecoderContinuation (v : ℕ) (π : Equiv.Perm (Positions v)) (Ref : Type*) [Fintype Ref] where
  dataPad : Fin 11 → Pad (Positions v)
  freshPad : Fin 11 → Pad (Positions v)
  preBell : (Fin 11 → BellLabel) → Ref → ℂ
  raw : Fin 11 → BellRecord v
  decoded : Fin 11 → BellLabel
  normalized : (∑ a : Fin 11 → BellRecord v, nativePlainMass (encodeBellPairs v 11 π dataPad freshPad preBell a)) ≤ 1

noncomputable def nativeOneBadDecoderReference {S : Type*} (v : ℕ) (Ω : Matrix S S ℂ) (s : ℝ) :
    Matrix (B v × S) (B v × S) ℂ :=
  (s : ℂ) • ((1 : Matrix (B v) (B v) ℂ) ⊗ₖ Ω)

/-- The native reduced accepted decoder mass. The complete exact
flagged Kraus refinement retains its original local raw words and
retired packet outcomes. -/
noncomputable def nativeUseOneBadDecoderAcceptedTrace {Ref S Out : Type*}
    [Fintype Ref] [Fintype S] [Fintype Out] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, W v k)
    (syn : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (carry : NativeOneBadDecoderRefinement v π → NativeDecoderContinuation v π Ref)
    (G : Matrix Out (B v × S) ℂ) (Ω : Matrix S S ℂ) (s : ℝ) : ℝ :=
  ∑ j : NativeOneBadDecoderRefinement v π,
    let C := carry j
    let w := reconstructedDecoderBellWeight v bad π syn decoder C.dataPad C.freshPad C.preBell C.raw C.decoded
    let K := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2 * nativeUseBadIdealCCZ v
    w * ‖oneBadCoefficient v bad K (unpermuteSyndromeFlips π syn)‖^2 *
      refMass (nativeOneBadDecoderReference v Ω s) (G * (decoderTerminalPauli bad syn ⊗ₖ (1 : Matrix S S ℂ)))

/-- Per-history domination at each of the 22 effective decoder cuts.
The exact accepted reconstructed instrument contributes zero on checked
trap hits and stays under the same permutation-independent reference
bound elsewhere. -/
theorem nativeUseOneBadDecoder_checkedRef_le {Ref S Out : Type*}
    [Fintype Ref] [Fintype S] [Fintype Out] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (magic : CoordinateTriple v → ℂ) (mask : ∀ k, W v k)
    (hMagic : nativePlainMass magic ≤ 1) (q : Tape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (carry : NativeOneBadDecoderRefinement v π → NativeDecoderContinuation v π Ref)
    (G : Matrix Out (B v × S) ℂ) (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (s : ℝ) (hs : 0 ≤ s) (j : Fin 11 × Fin 2) :
    nativeUseOneBadDecoderAcceptedTrace v split tr π bad magic mask syn decoder carry G Ω s ≤
      if (oneBadReadSupport v split bad q syn decoder (.inr j)).map π.symm.toEmbedding ⊆
        (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked then
        refMass (nativeOneBadDecoderReference v Ω s) G else 0 := by
  let w (h : NativeOneBadDecoderRefinement v π) := let C := carry h
    reconstructedDecoderBellWeight v bad π syn decoder C.dataPad C.freshPad C.preBell C.raw C.decoded
  split
  · have hWeight (h : NativeOneBadDecoderRefinement v π) : w h ≤ 1 := by
      let C := carry h
      exact reconstructedDecoderBellWeight_le_one v bad π syn decoder C.dataPad C.freshPad C.preBell
        C.raw C.decoded C.normalized
    exact nativeUseBadPostCCZ_decoderWeightedReference_le v split tr π bad magic mask hMagic G Ω hΩ s hs
      (fun _ => syn) w hWeight
  next hTrap =>
    have hWeight (h : NativeOneBadDecoderRefinement v π) : w h = 0 := by
      let C := carry h
      exact reconstructedDecoderBellWeight_trap_zero v split bad π q syn decoder C.dataPad C.freshPad C.preBell
        C.raw C.decoded j hTrap
    have hZero : nativeUseOneBadDecoderAcceptedTrace v split tr π bad magic mask syn decoder carry G Ω s = 0 := by
      unfold nativeUseOneBadDecoderAcceptedTrace
      apply Finset.sum_eq_zero
      intro h _
      change w h * _ * _ = 0
      rw [hWeight h,zero_mul,zero_mul]
    exact hZero.le

end QSampVerif.CCZInjection
