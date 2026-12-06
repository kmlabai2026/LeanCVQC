import Definitions.Def_QSampVerif_zPhase
import Solutions.Sol_QSampVerif_lemma_13_10

set_option autoImplicit false

namespace QSampVerif

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 13.10 (Vector polarization), (476), p.178 (PDF 179).

For vectors `a, b` with `‖a‖, ‖b‖ ≤ 1` and `u_z = (a + z b)/2`,
`|a⟩⟨b| = Σ_{z ∈ Z} z |u_z⟩⟨u_z|`, and `‖u_z‖ ≤ 1` for every `z ∈ Z = {1, i, −1, −i}`.

**Formalization Note.** `|a⟩⟨b|` is the matrix `vecMulVec a (star b)`; `Z` is enumerated as
`zPhase k = i^k`. -/
theorem lemma_13_10 {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) :
    Matrix.vecMulVec (WithLp.ofLp a) (star (WithLp.ofLp b)) =
      ∑ k : Fin 4, zPhase k • Matrix.vecMulVec (WithLp.ofLp ((2⁻¹ : ℂ) • (a + zPhase k • b)))
        (star (WithLp.ofLp ((2⁻¹ : ℂ) • (a + zPhase k • b)))) ∧
    ∀ k : Fin 4, ‖(2⁻¹ : ℂ) • (a + zPhase k • b)‖ ≤ 1 :=
  VerifiedMilestones.lemma_13_10 a b ha hb

end QSampVerif
