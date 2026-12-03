import Theorems.Lem_QSampVerif_CCZNativeHonestControlledBoundary
import Theorems.Lem_QSampVerif_CCZNativeHonestLaterBoundary
import Theorems.Lem_QSampVerif_CCZNativeBoundaryPadMatrices

set_option autoImplicit false
set_option maxRecDepth 4900
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection GardenHose
open scoped Matrix

/-- Exact original keys for the newly opened H/controlled banks, together
with the current live pads at the data-input sites of each Bell layer. -/
def literalUseReplayAux {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) : LiteralUseResourceKeys v where
  hadamard h j := if j = 0 then (originalNativeUseAux p).1 h else originalNativeUseKeys p (useHadamardEndpoint h)
  left g := (nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) (.controlled g)).1
  right g := (nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) (.controlled g)).2
  output g j := originalNativeUseKeys p (useControlledEndpoint g j)

theorem nativeUseLayerGroup_controlled (g : Fin 3) :
    nativeUseLayerGroup (cczUseControlCut g) = .controlled g := by
  fin_cases g <;> rfl

theorem nativeUseLayerGroup_laterHadamard (g : Fin 3) :
    nativeUseLayerGroup (nativeUseLaterHCut g) = .hadamard g.succ := by
  fin_cases g <;> rfl

theorem nativeUseLayerGroup_directZ (d : Fin 2) :
    nativeUseLayerGroup (nativeUseZCut d) = .direct d.succ := by
  fin_cases d <;> rfl

private theorem nativeUsePreludeKeys_afterOpening {v : ℕ} (s : Fin 10)
    (h : 2 ≤ s.val) (p : NativeUseKeys v) : nativeUsePreludeKeys s p = p := by
  have h₀ : s ≠ 0 := fun he => by subst s; contradiction
  have h₁ : s ≠ 1 := fun he => by subst s; contradiction
  simp only [nativeUsePreludeKeys,h₀,h₁,if_false]

/-- The keys consumed by the physical controlled banks agree with the
verifier's current working-pad restriction on the two live data sites. -/
theorem literalUseReplayAux_data {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (g : Fin 3) :
    let aux := literalUseReplayAux split tr π p b
    packetData (aux.left g) (aux.right g) ∘ controlledInputSites split tr =
      nativeUseBoundaryWorkingKeys split tr π p b (cczUseControlCut g).castSucc ∘ nativeUseControlledWorkingSite g := by
  intro aux
  let key := originalNativeUseKeys p
  let s := cczUseControlCut g
  let pre := nativeUseBoundaryKeys split tr π b key s.castSucc
  have hGroup := nativeUsePreGroupKeys_eq_prelude split tr π b key s
  rw [nativeUseLayerGroup_controlled g,nativeUsePreludeKeys_afterOpening s (by fin_cases g <;> decide)] at hGroup
  funext j
  change (match split (split.symm (.inl (tr.symm (false,j)))) with
    | .inl m => if (tr m).1 then (originalNativeUseAux p).2 g |>.lowerInput (tr m).2
        else nativeUsePreGroupKeys split tr π b key (.controlled g) (useWire (![![0,0,1] g,![1,2,2] g] (tr m).2))
    | .inr m => (originalNativeUseAux p).2 g |>.firstRight m) =
      pre (useWire (Fin.ofNat 6 (nativeUseControlledWorkingSite g j).val))
  rw [split.apply_symm_apply]
  dsimp only
  rw [tr.apply_symm_apply,hGroup]
  fin_cases g <;> fin_cases j <;> rfl

/-- A strict acceptance of the whole raw word supplies all three exact
controlled Bell labels at their literal physical input keys. -/
theorem literalUseReplayAux_acceptControl {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (b : UseDecodedRecord)
    (h : decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord raw) = some b)
    (g : Fin 3) :
    let aux := literalUseReplayAux split tr π p b
    decodeBellPairs v 8 π (aux.left g) (aux.right g) ((useBankRawRecord raw).2.1 g) = some (b.2.1 g) :=
  (decodeNativeUse_eq_some_iff_groups split tr π (originalNativeUseAux p) (originalNativeUseKeys p)
    (useBankRawRecord raw) b).mp h (.controlled g)

/-- The untouched components of the selected controlled resource depend
only on the original bank, even though incoming working keys depend on the
earlier accepted report history. -/
theorem literalUseReplayAux_resource {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b b' : UseDecodedRecord) (g : Fin 3) (a : BellResourceSite (controlledInputSites split tr)) :
    let q := literalUseReplayAux split tr π p b
    let q' := literalUseReplayAux split tr π p b'
    packetData (q.left g) (q.right g) a.val = packetData (q'.left g) (q'.right g) a.val :=
  nativeControlledReadKeys_resource_independent split tr ((originalNativeUseAux p).2 g)
    (nativeUsePreGroupKeys split tr π b (originalNativeUseKeys p) (.controlled g))
    (nativeUsePreGroupKeys split tr π b' (originalNativeUseKeys p) (.controlled g))
    (![0,0,1] g) (![1,2,2] g) a


/-- A later H uses its designated fresh recipient pad from the original
bank. The previous key stages have no write to that particular endpoint. -/
theorem nativeUseFreshHadamard_key {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : NativeUseKeys v)
    (b : UseDecodedRecord) (h : Fin 4) :
    nativeUsePreGroupKeys split tr π b p (.hadamard h) (useHadamardEndpoint h) = p (useHadamardEndpoint h) := by
  fin_cases h <;> rfl

/-- A fresh controlled resource's four recipient pads have not been
modified before its own two-layer Bell command. -/
theorem nativeUseFreshControlled_keys {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : NativeUseKeys v)
    (b : UseDecodedRecord) (g : Fin 3) (j : Fin 4) :
    nativeUsePreGroupKeys split tr π b p (.controlled g) (useControlledEndpoint g j) = p (useControlledEndpoint g j) := by
  fin_cases g <;> rfl

end QSampVerif.TriorthogonalCCZ
