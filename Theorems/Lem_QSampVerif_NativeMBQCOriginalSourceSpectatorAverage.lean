import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourceSpectatorKet
import Theorems.Lem_QSampVerif_NativeSourceCoherentMajorityTape

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev TagMemory (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)

/-- With all original tag labels fixed, averaging the independent first
answers beyond the graph gives the original live spectator reference.
Only the computation part is averaged. -/
theorem nativeSourceGraphSpectatorKet_average {r n m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (s : RSPTagVertex r → Bool)
    (label : Qubits (r*r-m) → RSPTagVertex r → Fin 9 → Axis × Bool)
    (tag : RSPTagVertex r × Fin 8 → Axis × Bool) (axis : Fin (r*r-m) → Axis)
    (ψ₀ : QState n) (hψ : bornWeight ψ₀ = 1)
    (hTag : ∀ w v (j : Fin 8), label w v j.succ = tag (v,j))
    (hComp : ∀ (w : Qubits (r*r-m)) (i : Fin (r*r-m)),
      label w (nativeSourceGraphPrefixAddresses hFit (.inr i)) 0 = (axis i,w i)) :
    let W := Qubits (r*r-m)
    let Ω : Matrix (TagMemory n r) (TagMemory n r) ℂ :=
      amplitudeDensity ψ₀ ⊗ₖ (orientationProduct (fun p : RSPTagVertex r × Fin 8 => orientedSourceTagState (s p.1) (tag p)))
    (Fintype.card W : ℂ)⁻¹ • ∑ w : W, amplitudeDensity (nativeSourceGraphSpectatorKet hFit marks s (label w) ψ₀) =
      liveReference W Ω := by
  intro W Ω
  let b (i : Fin (r*r-m)) : Bool :=
    let v := nativeSourceGraphPrefixAddresses hFit (.inr i)
    if v ∈ marks then s v else nativeSourceMajority r marks s
  let comp (w : W) := orientationProduct (fun i : Fin (r*r-m) => orientedSourceTagState (b i) (axis i,w i))
  have hDen (w : W) : amplitudeDensity (nativeSourceGraphSpectatorKet hFit marks s (label w) ψ₀) = comp w ⊗ₖ Ω := by
    have h := (nativeSourceGraphSpectatorKet_density_norm hFit marks s (label w) ψ₀ hψ).1.symm
    simpa only [Ω,comp,b,nativeSourceMajorityComputation,hTag,hComp] using h
  have hAve := nativeSourceCrossLinear_uniformComputation
    (B := TagMemory n r) (C := W × TagMemory n r) (I := Unit) b axis
    (fun _ => (1 : Matrix (W × TagMemory n r) (W × TagMemory n r) ℂ)) (fun _ => 1) Ω
  simp only [hDen]
  simpa only [nativeSourceCrossLinear_apply,Fintype.sum_unique,Matrix.conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one] using hAve

end

end QSampVerif.HNTest.NativeLabel
