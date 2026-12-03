import Theorems.Lem_QSampVerif_HNNativeFailurePlacement
import Theorems.Lem_QSampVerif_HNNativeTwirlChart

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket ExtendedPauli
open scoped Matrix Classical

private theorem minusBasisEmbedding_body_map {n : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) (ψ : MinusBasis n B → ℂ) (label : ExtendedPauli n × ExtendedPauli n) (x : A) :
    (minusBasisEmbedding *ᵥ ψ) (label,f x) =
      (minusBasisEmbedding *ᵥ (fun a : MinusBasis n A => ψ (a.1,f a.2))) (label,x) := by
  simp only [Matrix.mulVec,dotProduct,minusBasisEmbedding,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

attribute [local irreducible] minusBasisEmbedding

/-- The phase anchor at the end of the original live body is carried
separately from its data and earlier history wires. -/
def retainedPhaseAnchor (n : ℕ) : Fin (regularTagWidth n) :=
  bodyWire (n+1) regularTagCount (packetWire n 1 0)

private theorem phaseAnchor_bank_iff {n : ℕ} (x : Qubits (regularTagWidth n)) :
    ((x ∘ bodyWire (n+1) regularTagCount) ∘ packetWire n 1 = (fun _ => true)) ↔
      x (retainedPhaseAnchor n) = true := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact h

/-- Signed extraction's physical chart acts on corresponding body
fibers, preserving arbitrary entanglement with every earlier record.
Only the selector and the fresh chart workspace enter its native
coordinate preparation. -/
theorem retainedSignedDataChart_body_map {k d : ℕ} (f : Qubits k → Qubits d)
    (ψ : MinusBasis 9 (Qubits d) → ℂ) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k))
    (hBody : x ∘ regularTagInputWire d = f (y ∘ regularTagInputWire k))
    (hSelect : x ∘ selectorWire (d+1) regularTagCount = y ∘ selectorWire (k+1) regularTagCount)
    (hClean : x ∘ cleanWire (d+1) regularTagCount = y ∘ cleanWire (k+1) regularTagCount)
    (hAnchor : x (retainedPhaseAnchor d) = y (retainedPhaseAnchor k)) :
    retainedSignedDataChart d ψ x =
      retainedSignedDataChart k (fun p => ψ (p.1,f p.2)) y := by
  let φ : MinusBasis 9 (Qubits k) → ℂ := fun p => ψ (p.1,f p.2)
  have hX : (x ∘ bodyWire (d+1) regularTagCount) ∘ coreWire d 1 = x ∘ regularTagInputWire d := rfl
  have hY : (y ∘ bodyWire (k+1) regularTagCount) ∘ coreWire k 1 = y ∘ regularTagInputWire k := rfl
  have hPhase (s : Qubits regularTagCount) :
      regularTagAmplitudes (minusBasisEmbedding *ᵥ ψ) s (x ∘ bodyWire (d+1) regularTagCount) =
      regularTagAmplitudes (minusBasisEmbedding *ᵥ φ) s (y ∘ bodyWire (k+1) regularTagCount) := by
    simp only [regularTagAmplitudes,phaseAnchorInput,withPacket,phaseAnchor_bank_iff,hAnchor,hX,hY,hBody]
    split
    · exact @minusBasisEmbedding_body_map 9 (Qubits k) (Qubits d) _ _ _ _ f ψ (headedPauliLabels 9 s) (y ∘ regularTagInputWire k)
    · rfl
  have hAgree : (fun s => regularTagAmplitudes (minusBasisEmbedding *ᵥ ψ) s (x ∘ bodyWire (d+1) regularTagCount)) =
      fun s => regularTagAmplitudes (minusBasisEmbedding *ᵥ φ) s (y ∘ bodyWire (k+1) regularTagCount) :=
    funext hPhase
  have hCleanAt (i : Fin regularTagCount) : x (cleanWire (d+1) regularTagCount i) =
      y (cleanWire (k+1) regularTagCount i) := congrFun hClean i
  change retainedSignedDataChart d ψ x = retainedSignedDataChart k φ y
  simp only [retainedSignedDataChart_apply,retainedDataBasis_apply,state_apply,hCleanAt,hSelect,hAgree]

/-- For a physical encrypted first reply on a larger core, the entire
signed retained chart is the original local reply followed by
extraction on its own body, fiber by fiber through the quantum
spectator. -/
theorem retainedRawChart_place_body {k d : ℕ} (e : Fin k ↪ Fin d) (S : QFHEScheme) (κ L ℓ : ℕ)
    (first next : RoundStep k) (anchor : Fin 9) (q : Str) (r : CompiledCHSHRecord S κ L ℓ first.outW.length)
    (ψ : QState d) (spectator : PayloadSpectators e) (x : Qubits (regularTagWidth d)) (y : Qubits (regularTagWidth k))
    (hBody : x ∘ regularTagInputWire d =
      (wireSubsetBasisEquiv e).symm (y ∘ regularTagInputWire k,spectator))
    (hSelect : x ∘ selectorWire (d+1) regularTagCount = y ∘ selectorWire (k+1) regularTagCount)
    (hClean : x ∘ cleanWire (d+1) regularTagCount = y ∘ cleanWire (k+1) regularTagCount)
    (hAnchor : x (retainedPhaseAnchor d) = y (retainedPhaseAnchor k)) :
    let input : QState k := fun z => ψ ((wireSubsetBasisEquiv e).symm (z,spectator))
    let ϕ := compiledCHSHFirstState S κ L ℓ (placeSourceRound e first) q ψ (placeFirstRecord e S κ L ℓ first r)
    let ϕ₀ := compiledCHSHFirstState S κ L ℓ first q input r
    retainedSignedDataChart d (sourceSignedDilation (placeSourceRound e next) anchor *ᵥ ϕ) x =
      retainedSignedDataChart k (sourceSignedDilation next anchor *ᵥ ϕ₀) y := by
  intro input ϕ ϕ₀
  let f (z : Qubits k) := (wireSubsetBasisEquiv e).symm (z,spectator)
  rw [retainedSignedDataChart_body_map f _ x y hBody hSelect hClean hAnchor]
  have hFirst : (fun z => ϕ (f z)) = ϕ₀ := funext (fun a => compiledFirstState_place_body e S κ L ℓ first q r ψ a spectator)
  have hNext : (fun p : MinusBasis 9 (Qubits k) => (sourceSignedDilation (placeSourceRound e next) anchor *ᵥ ϕ) (p.1,f p.2)) =
      sourceSignedDilation next anchor *ᵥ ϕ₀ := by
    funext p
    rcases p with ⟨i,a⟩
    change (sourceSignedDilation (placeSourceRound e next) anchor *ᵥ ϕ) (i,(wireSubsetBasisEquiv e).symm (a,spectator)) = _
    rw [sourceSignedDilation_place_body,hFirst]
  rw [hNext]

end QSampVerif.HNTest.NativeLabel
