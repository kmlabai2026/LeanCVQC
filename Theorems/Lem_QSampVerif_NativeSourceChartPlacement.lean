import Theorems.Lem_QSampVerif_NativeSourceChartSpectators
import Theorems.Lem_QSampVerif_SourceChartWirePlacement

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli
open scoped Matrix Classical

/-- Read the untouched quantum memory in the original body coordinate
ordering, independent of the selector and reconstructed answer. -/
noncomputable def retainedChartSpectator {k d : ℕ} (e : Fin k ↪ Fin d) (x : Qubits (regularTagWidth d)) : PayloadSpectators e :=
  (wireSubsetBasisEquiv e (x ∘ regularTagInputWire d)).2

/-- The kernel chart of a source response on the enlarged chronology
equals its native local chart on the concrete coordinate placement.
This permits each native call to carry all earlier quantum memory. -/
theorem retainedRawChart_place {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L ℓ : ℕ)
    (first next : RoundStep k) (anchor : Fin 9) (q : Str) (r : CompiledCHSHRecord S κ L ℓ first.outW.length)
    (ψ : QState d) (x : Qubits (regularTagWidth d)) :
    let tag := retainedChartSpectator e x
    let input : QState k := fun z => ψ ((wireSubsetBasisEquiv e).symm (z,tag))
    let ϕ := compiledCHSHFirstState S κ L ℓ (placeSourceRound e first) q ψ (placeFirstRecord e S κ L ℓ first r)
    let ϕ₀ := compiledCHSHFirstState S κ L ℓ first q input r
    retainedSignedDataChart d (sourceSignedDilation (placeSourceRound e next) anchor *ᵥ ϕ) x =
      retainedSignedDataChart k (sourceSignedDilation next anchor *ᵥ ϕ₀) (x ∘ retainedChartPlacement e) := by
  intro tag input ϕ ϕ₀
  let y := x ∘ retainedChartPlacement e
  have hBody : x ∘ regularTagInputWire d =
      (wireSubsetBasisEquiv e).symm (y ∘ regularTagInputWire k,tag) := by
    have hFirst : (wireSubsetBasisEquiv e (x ∘ regularTagInputWire d)).1 = y ∘ regularTagInputWire k := by
      funext j
      exact (congrArg x (retainedChartPlacement_originalData e j)).symm
    apply (wireSubsetBasisEquiv e).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext hFirst rfl
  have hSelector : x ∘ selectorWire (d+1) regularTagCount = y ∘ selectorWire (k+1) regularTagCount :=
    funext (fun j => (congrArg x (retainedChartPlacement_selector e j)).symm)
  have hClean : x ∘ cleanWire (d+1) regularTagCount = y ∘ cleanWire (k+1) regularTagCount :=
    funext (fun j => (congrArg x (retainedChartPlacement_clean e j)).symm)
  have hAnchor : x (retainedPhaseAnchor d) = y (retainedPhaseAnchor k) :=
    (congrArg x (retainedChartPlacement_anchor e)).symm
  exact retainedRawChart_place_body e S κ L ℓ first next anchor q r ψ tag x y hBody hSelector hClean hAnchor

/-- Replacing the placed local chart while tracing a fiber keeps all
prior source memory at the same spectator assignment. -/
theorem retainedChartSpectator_replace {k d : ℕ} (e : Fin k ↪ Fin d)
    (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    retainedChartSpectator e (Steane.replaceBits (retainedChartPlacement e) x y) = retainedChartSpectator e x := by
  funext j
  exact Steane.replaceBits_outside _ _ _ _ (retainedChartPlacement_off_originalData e j.val j.property)

/-- The large chronological chart, restricted to one exact local
payload fiber, is the small native source chart on that same
uncollapsed quantum history amplitude. -/
theorem retainedRawChart_replaceFiber {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L ℓ : ℕ)
    (first next : RoundStep k) (anchor : Fin 9) (q : Str) (r : CompiledCHSHRecord S κ L ℓ first.outW.length)
    (ψ : QState d) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k)) :
    let input : QState k := fun z => ψ ((wireSubsetBasisEquiv e).symm (z,retainedChartSpectator e x))
    let ϕ := compiledCHSHFirstState S κ L ℓ (placeSourceRound e first) q ψ (placeFirstRecord e S κ L ℓ first r)
    let ϕ₀ := compiledCHSHFirstState S κ L ℓ first q input r
    retainedSignedDataChart d (sourceSignedDilation (placeSourceRound e next) anchor *ᵥ ϕ)
      (Steane.replaceBits (retainedChartPlacement e) x y) =
      retainedSignedDataChart k (sourceSignedDilation next anchor *ᵥ ϕ₀) y := by
  intro input ϕ ϕ₀
  have h := retainedRawChart_place e S κ L ℓ first next anchor q r ψ (Steane.replaceBits (retainedChartPlacement e) x y)
  have hRead : Steane.replaceBits (retainedChartPlacement e) x y ∘ retainedChartPlacement e = y :=
    funext (Steane.replaceBits_inside _ _ _)
  simp only [retainedChartSpectator_replace,hRead] at h
  exact h


end QSampVerif.HNTest.NativeLabel
