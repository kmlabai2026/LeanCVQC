import Definitions.Def_QSampVerif_physTest
import Solutions.Sol_QSampVerif_lemma_12_14

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix ComplexOrder

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 12.14 (Polarization and physical tests), pp.142–143 (PDF 143–144).

For finite-dimensional `H₀, …, H₃`, a density operator `ξ` on `H₀`, an effect `0 ⪯ M ⪯ I` on
`H₃`, contractions `A, B : H₀ → H₁` and `C, D : H₂ → H₃`, and channels `Φ₀, Φ₁ : L(H₁) → L(H₂)`,
let `p_{b,z,w}` be the physical tests (391). If `η_{z,w} ≥ 0` and
`|p_{0,z,w} − p_{1,z,w}| ≤ η_{z,w}` for all `z, w ∈ Z`, then every `p_{b,z,w}` is a real number in
`[0, 1]` and `|Tr[M C (Φ₀ − Φ₁)(A ξ B†) D†]| ≤ Σ_{z,w ∈ Z} η_{z,w}`.

**Formalization Note.** A contraction is `A†A ⪯ I`; a channel is a map with a normalized Kraus
family (the published `IsChannel`); `Z = {i^k : k = 0, …, 3}`. -/
theorem lemma_12_14 {ι₀ ι₁ ι₂ ι₃ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (ξ : Matrix ι₀ ι₀ ℂ) (hξ : ξ.PosSemidef) (hξtr : ξ.trace = 1)
    (M : Matrix ι₃ ι₃ ℂ) (hM : M.PosSemidef) (hMI : (1 - M).PosSemidef)
    (A B : Matrix ι₁ ι₀ ℂ) (hA : (1 - Aᴴ * A).PosSemidef) (hB : (1 - Bᴴ * B).PosSemidef)
    (C D : Matrix ι₃ ι₂ ℂ) (hC : (1 - Cᴴ * C).PosSemidef) (hD : (1 - Dᴴ * D).PosSemidef)
    (Φ : Bool → Superop ι₁ ι₂) (hΦ : ∀ b, IsChannel (Φ b))
    (η : Fin 4 → Fin 4 → ℝ) (hη : ∀ k l, 0 ≤ η k l)
    (hp : ∀ k l, ‖physTest M C D (Φ false) A B ξ (zPhase k) (zPhase l) -
      physTest M C D (Φ true) A B ξ (zPhase k) (zPhase l)‖ ≤ η k l) :
    (∀ b k l, (physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l)).im = 0 ∧
      0 ≤ (physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l)).re ∧
      (physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l)).re ≤ 1) ∧
    ‖Matrix.trace (M * C * (Φ false (A * ξ * Bᴴ) - Φ true (A * ξ * Bᴴ)) * Dᴴ)‖ ≤
      ∑ k, ∑ l, η k l :=
  VerifiedMilestones.lemma_12_14 ξ hξ hξtr M hM hMI A B hA hB C D hC hD Φ hΦ η hη hp

end QSampVerif
