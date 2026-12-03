import Theorems.Lem_QSampVerif_CCZOneBadInjectionReference
import Theorems.Lem_QSampVerif_CCZNativeLayerInteractiveHigh

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1450000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical ComplexOrder

private abbrev N := 14*10
private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev Permutations (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Unflagged (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad}

private theorem card_unflagged (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    Fintype.card (Unflagged split bad) = 767 := by
  have h := card_oneBadRelevantRead split bad
  change Fintype.card (Unflagged split bad ⊕ (Fin 11 × Fin 2)) = 789 at h
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  omega

/-- The original adaptive fourteen-use chronology supplies its own
ciphertext reference budget on every first-high unflagged injection
location. The actual attacker may depend on all earlier raw reports. -/
theorem nativeUseLayerInteractive_oneBad_firstHighInjection_le {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (magic : Permutations v → CoordinateTriple v → ℂ)
    (φ : Permutations v → CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ) (aux : Ref → ℂ)
    (hInput : ∀ π, nativePlainMass (nativeUseOneBadBareInput v bad (magic π) (φ π)) ≤ 1)
    (M : ∀ k, (∀ i : Fin k, W v i) → Matrix
      (W v k × NativeUseLayerRegister v split tr (k+1) Ref) (W v k × NativeUseLayerRegister v split tr (k+1) Ref) ℂ)
    (hM : ∀ k, k < N → ∀ r, IsKrausContraction (M k r))
    (initial : Matrix (NativeUseLayerRegister v split tr 0 Ref) (NativeUseLayerRegister v split tr 0 Ref) ℂ)
    (syn : NativeUseLayerCompleteOuter v → SyndromeRegisters (Pad (Positions v)))
    (decoder : NativeUseLayerCompleteOuter v → Fin 11 → Pad (Positions v) × Pad (Positions v)) :
    let G := physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerPrepareAt (Ref := Ref) v split tr) M initial N
    let q := nativeUseLayerCompleteOuterMasks v
    let raw := nativeUseLayerCompleteOuterRaw v
    let bucket h := firstOneBadHighRead v split bad (nativeUseLayerTapeTable v (q h)) (syn h) (decoder h)
    (∑ j : Unflagged split bad, ∑ h : NativeUseLayerCompleteOuter v, (Fintype.card (Permutations v) : ℝ)⁻¹ *
      ∑ π : Permutations v, if bucket h = some (.inl j) then
        nativeUseOneBadInjectionAcceptedTrace v split tr π (raw h) bad (q h) (magic π) (φ π) aux (G h) else 0) ≤
      767 * (2 / 3 : ℝ) ^ (3 ^ v) * refMass (nativeUseLayerLiveReference v split tr 0 aux) initial := by
  dsimp only
  let G := physicalRawOuterOperator (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
    (nativeUseLayerPrepareAt (Ref := Ref) v split tr) M initial N
  let q := nativeUseLayerCompleteOuterMasks v
  let raw := nativeUseLayerCompleteOuterRaw v
  let T := nativeUseLayerTerminalReference v split tr aux
  let budget (h : NativeUseLayerCompleteOuter v) := refMass T (G h)
  let μ := refMass (nativeUseLayerLiveReference v split tr 0 aux) initial
  let mass (h : NativeUseLayerCompleteOuter v) (π : Permutations v) (_ : Unit) :=
    nativeUseOneBadInjectionAcceptedTrace v split tr π (raw h) bad (q h) (magic π) (φ π) aux (G h)
  have hBudget : (∑ h, budget h) ≤ μ := nativeUseLayerOuter_collectiveReferenceBudget v split tr aux M hM initial
  have hPos (h : NativeUseLayerCompleteOuter v) : 0 ≤ budget h :=
    (RCLike.nonneg_iff.mp ((nativeUseLayerTerminalReference_posSemidef v split tr aux).mul_mul_conjTranspose_same (G h)).trace_nonneg).1
  have hh := oneBad_firstHigh_reference_mass_le_reindex v split bad (fun h => nativeUseLayerTapeTable v (q h))
    syn decoder (fun j : Unflagged split bad => .inl j) μ (fun _ h => budget h) (fun _ h => hPos h)
    (fun _ => hBudget) mass (fun j h π hj => by
      simp only [Fintype.sum_unique,mass]
      exact nativeUseOneBadInjection_firstHigh_ref_le v split tr π (raw h) bad (q h) (magic π) (φ π) aux (G h)
        (syn h) (decoder h) j hj (hInput π))
  simpa only [Fintype.sum_unique,mass,card_unflagged,Nat.cast_ofNat] using hh

end QSampVerif.CCZInjection
