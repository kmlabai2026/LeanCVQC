import Definitions.Def_QSampVerif_mggGraph
import Solutions.Sol_QSampVerif_lemma_3_15

set_option autoImplicit false

namespace QSampVerif

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 3.15 (Margulis–Gabber–Galil edge expansion), (40), p.21 (PDF 22).

For every `r_G ≥ 1`, the graph `G_{r_G}` satisfies `|∂A| ≥ a_G |A|` for every `A ⊆ Z²_{r_G}` with
`|A| ≤ r_G²/2`, where `a_G = (8 − 5√2)/2`. -/
theorem lemma_3_15 (r : ℕ) [NeZero r] (A : Finset (ZMod r × ZMod r))
    (hA : (A.card : ℝ) ≤ (r : ℝ) ^ 2 / 2) :
    (8 - 5 * Real.sqrt 2) / 2 * (A.card : ℝ) ≤ ((mggGraph r).boundary A : ℝ) :=
  VerifiedMilestones.lemma_3_15 r A hA

end QSampVerif
