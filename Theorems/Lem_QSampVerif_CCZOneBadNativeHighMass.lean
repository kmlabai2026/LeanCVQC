import Theorems.Lem_QSampVerif_CCZOneBadInjectionReference
import Theorems.Lem_QSampVerif_CCZOneBadDecoderContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ PauliBinary
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev T := 14*10
private abbrev Permutations (v : ℕ) := Equiv.Perm (Positions v)
private abbrev B (v : ℕ) := BinaryWord (DecoderPositions (Positions v))

/-- An outer history ending at the exposed physical cut. Its ciphertext
maps, Pauli histories and reference are independent of the secret trap
permutation. Only the prepared under-pad amplitudes and exact inner
decoder refinements vary with that permutation. -/
structure NativeOneBadOuterHistory (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14) (Ref S UseOut DecOut : Type*) [Fintype Ref] where
  q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 T
  raw : Fin 14 → UseRawRecord v
  syn : SyndromeRegisters (Pad (Positions v))
  decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)
  magic : Permutations v → CoordinateTriple v → ℂ
  input : Permutations v → CoordinateTriple v → NativeUseOtherData bad → Unit → ℂ
  aux : Ref → ℂ
  useMap : Matrix UseOut (NativeUseLayerRegister v split tr T Ref) ℂ
  decoderMap : Matrix DecOut (B v × S) ℂ
  decoderAux : Matrix S S ℂ
  decoderScale : ℝ
  carry : ∀ π : Permutations v, NativeOneBadDecoderRefinement v π → NativeDecoderContinuation v π Ref
  magic_normalized : ∀ π, nativePlainMass (magic π) ≤ 1
  input_normalized : ∀ π, nativePlainMass (nativeUseOneBadBareInput v bad (magic π) (input π)) ≤ 1
  aux_positive : decoderAux.PosSemidef
  scale_nonneg : 0 ≤ decoderScale

namespace NativeOneBadOuterHistory

variable {v : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tr : Fin 4 ≃ Bool × Fin 2} {bad : Fin 14}
variable {Ref S UseOut DecOut : Type*} [Fintype Ref] [Fintype S] [Fintype UseOut] [Fintype DecOut]

/-- The source's original first-relevant-high classification, at the
actual chronological packet addresses. -/
noncomputable def firstHigh
    (h : NativeOneBadOuterHistory v split tr bad Ref S UseOut DecOut) : Option (OneBadRelevantRead split bad) :=
  firstOneBadHighRead v split bad (nativeUseLayerTapeTable v h.q) h.syn h.decoder

/-- The original permutation-independent reference mass at the cut. -/
noncomputable def referenceBudget [DecidableEq S]
    (h : NativeOneBadOuterHistory v split tr bad Ref S UseOut DecOut) (j : OneBadRelevantRead split bad) : ℝ :=
  match j with
  | .inl _ => refMass (nativeUseLayerTerminalReference v split tr h.aux) h.useMap
  | .inr _ => refMass (nativeOneBadDecoderReference v h.decoderAux h.decoderScale) h.decoderMap

theorem referenceBudget_nonneg [DecidableEq S]
    (h : NativeOneBadOuterHistory v split tr bad Ref S UseOut DecOut) (j : OneBadRelevantRead split bad) :
    0 ≤ h.referenceBudget j := by
  cases j with
  | inl j =>
    exact (RCLike.nonneg_iff.mp
      ((nativeUseLayerTerminalReference_posSemidef v split tr h.aux).mul_mul_conjTranspose_same h.useMap).trace_nonneg).1
  | inr j =>
    have hp : (nativeOneBadDecoderReference v h.decoderAux h.decoderScale).PosSemidef :=
      (Matrix.PosSemidef.one.kronecker h.aux_positive).smul (by exact_mod_cast h.scale_nonneg)
    exact (RCLike.nonneg_iff.mp (hp.mul_mul_conjTranspose_same h.decoderMap).trace_nonneg).1

/-- The native mass at the first high cut. An early injection cut uses
the full accepted injection trace, so later trace-nonincreasing suffixes
can be bounded by it. A decoder cut uses the actual reconstructed Bell
weight and flagged reduction coefficients. -/
noncomputable def firstHighMass [DecidableEq Ref] [DecidableEq S]
    (h : NativeOneBadOuterHistory v split tr bad Ref S UseOut DecOut) (π : Permutations v) : ℝ :=
  match h.firstHigh with
  | none => 0
  | some (.inl _) => nativeUseOneBadInjectionAcceptedTrace v split tr π h.raw bad h.q
      (h.magic π) (h.input π) h.aux h.useMap
  | some (.inr _) => nativeUseOneBadDecoderAcceptedTrace v split tr π bad (h.magic π)
      (nativeUseOneBadLocalMask v bad h.q) h.syn h.decoder (h.carry π) h.decoderMap h.decoderAux h.decoderScale

/-- The checked physical one-bad injection and decoder continuations
discharge the pointwise requirement of the source's 789-cut count. -/
theorem firstHighMass_ref_le [DecidableEq Ref] [DecidableEq S]
    (h : NativeOneBadOuterHistory v split tr bad Ref S UseOut DecOut) (π : Permutations v)
    (j : OneBadRelevantRead split bad) (hj : h.firstHigh = some j) :
    h.firstHighMass π ≤
      if (oneBadReadSupport v split bad (nativeUseLayerTapeTable v h.q) h.syn h.decoder j).map π.symm.toEmbedding ⊆
        (oneBadReadBasis j).unchecked then h.referenceBudget j else 0 := by
  unfold firstHighMass
  rw [hj]
  cases j with
  | inl j =>
    exact nativeUseOneBadInjection_firstHigh_ref_le (Ref := Ref) (Out := UseOut) v split tr π h.raw bad h.q
      (h.magic π) (h.input π) h.aux h.useMap h.syn h.decoder j hj (h.input_normalized π)
  | inr j =>
    exact nativeUseOneBadDecoder_checkedRef_le (Ref := Ref) (S := S) (Out := DecOut) v split tr π bad (h.magic π)
      (nativeUseOneBadLocalMask v bad h.q) (h.magic_normalized π) (nativeUseLayerTapeTable v h.q)
      h.syn h.decoder (h.carry π) h.decoderMap h.decoderAux h.aux_positive h.decoderScale h.scale_nonneg j

end NativeOneBadOuterHistory

/-- The native one-flagged-bad injection and decoder continuations cost
exactly at most 789 trap locations under the paper's per-cut joint
ciphertext reference bound. -/
theorem nativeOneBad_firstHigh_referenceMass_le {H Ref S UseOut DecOut : Type*}
    [Fintype H] [Fintype Ref] [Fintype S] [Fintype UseOut] [Fintype DecOut] [DecidableEq Ref] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (bad : Fin 14)
    (history : H → NativeOneBadOuterHistory v split tr bad Ref S UseOut DecOut)
    (μ : ℝ) (hBudget : ∀ j, ∑ r, (history r).referenceBudget j ≤ μ) :
    (∑ j : OneBadRelevantRead split bad, ∑ r : H, (Fintype.card (Permutations v) : ℝ)⁻¹ *
      ∑ π : Permutations v, if (history r).firstHigh = some j then (history r).firstHighMass π else 0) ≤
      789 * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  let table r := nativeUseLayerTapeTable v (history r).q
  let mass (r : H) (π : Permutations v) (_ : Unit) := (history r).firstHighMass π
  have h := oneBad_firstHigh_reference_mass_le v split bad table (fun r => (history r).syn)
    (fun r => (history r).decoder) μ (fun j r => (history r).referenceBudget j)
    (fun j r => (history r).referenceBudget_nonneg j) hBudget mass (fun j r π hj => by
      simp only [Fintype.sum_unique,mass]
      exact (history r).firstHighMass_ref_le π j hj)
  simpa only [Fintype.sum_unique,mass,NativeOneBadOuterHistory.firstHigh] using h

end QSampVerif.CCZInjection
