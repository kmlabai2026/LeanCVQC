import Theorems.Lem_QSampVerif_TriorthogonalCoordinateMarginal

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

/-- The ordered extraction CNOT network, with the three independent plus
control and zero target ancilla registers still explicit. -/
def threeSyndromePullback {Ref : Type*}
    (ψ : OuterBlockLabels → (Fin 3 → Check) → (Fin 3 → Fin 9 → ZMod 2) → Ref → ℂ)
    (p : OuterBlockLabels) (x : Fin 3 → Check) (z : Fin 3 → Fin 9 → ZMod 2) (r : Ref) : ℂ :=
  ψ (fun i => p i + xCheckShift (x i)) x (z + fun i => zCheckSyndrome (p i)) r

/-- Applying all three honest syndrome CNOT networks to the post-injection
outer codespaces leaves their exact coherent amplitudes and all prepared
ancillas in product. The data already may be entangled across the three
blocks and with any untouched reference. -/
theorem threeSyndromePullback_honest {Ref : Type*} (ψ : Blocks Logical → Ref → ℂ) (plusScale : ℂ)
    (p : OuterBlockLabels) (x : Fin 3 → Check) (z : Fin 3 → Fin 9 → ZMod 2) (r : Ref) :
    threeSyndromePullback
      (fun p _ z r => if z = 0 then plusScale * nativeOuterEncoding ψ p r else 0)
        p x z r = if z = 0 then plusScale * nativeOuterEncoding ψ p r else 0 := by
  unfold threeSyndromePullback
  dsimp only
  rw [nativeOuterEncoding_shiftX]
  by_cases h : ∀ j : Fin 3, zCheckSyndrome (p j) = 0
  · rw [show (fun j => zCheckSyndrome (p j)) = (0 : Fin 3 → Fin 9 → ZMod 2) from funext h, add_zero]
  · have hz := nativeOuterEncoding_badZ ψ p r (not_forall.mp h)
    rw [hz, mul_zero]
    simp

end QSampVerif.TriorthogonalCCZ
