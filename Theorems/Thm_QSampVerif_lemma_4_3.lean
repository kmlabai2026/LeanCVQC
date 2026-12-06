import Definitions.Def_QSampVerif_updateCZ
import Solutions.Sol_QSampVerif_lemma_4_3

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 4.3 (Update Correctness), (45), p.27 (PDF 28).

For `x₁, x₂ ∈ {0, 1}` and `t₁, t₂ ∈ {0, …, 7}`,
`(X^{x₁} T^{t₁} ⊗ X^{x₂} T^{t₂}) CZ = CZ (X^{x₁'} T^{t₁'} ⊗ X^{x₂'} T^{t₂'})` with
`(x₁', t₁', x₂', t₂') = updateCZ(x₁, t₁, x₂, t₂)`, up to global phase.

**Formalization Note.** The paper declares (p.25): "Operator identities used to commute pads are
understood up to global phase". As an exact matrix identity (45) fails at `x₁ = x₂ = 1`,
`t₁ = t₂ = 0` (the two sides differ by `−1`), so the statement is equality up to a unit scalar.
`CZ` is the published `controlled pauliZ`. -/
theorem lemma_4_3 (x₁ x₂ : ZMod 2) (t₁ t₂ : ZMod 8) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (padXT x₁ t₁ ⊗ₖ padXT x₂ t₂) * controlled pauliZ =
        ω • (controlled pauliZ *
          (padXT (updateCZ x₁ t₁ x₂ t₂).1 (updateCZ x₁ t₁ x₂ t₂).2.1 ⊗ₖ
            padXT (updateCZ x₁ t₁ x₂ t₂).2.2.1 (updateCZ x₁ t₁ x₂ t₂).2.2.2)) :=
  VerifiedMilestones.lemma_4_3 x₁ x₂ t₁ t₂

end QSampVerif
