import Definitions.Def_QSampVerif_Multigraph
import Solutions.Sol_QSampVerif_lemma_3_16

set_option autoImplicit false

namespace QSampVerif

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 3.16 (Disagreements after excluding vertices), (41), p.22 (PDF 23).

Let `G = (V, E)` be an undirected multigraph of maximum degree `Δ` and edge expansion at least
`α ≥ 0`. For every `S ⊆ V` and binary labelling `(s_v)_{v ∈ V ∖ S}`, let
`m = min_{b ∈ {0,1}} #{v ∉ S : s_v = b}` and `c = #{uv ∈ E : u, v ∉ S, s_u ≠ s_v}` (with
multiplicity). Then `c ≥ α m − Δ|S|`.

**Formalization Note.** The labelling is a total map `s : V → Bool` whose values on `S` are never
read. "Maximum degree `Δ`" is the hypothesis that every degree is at most `Δ`. -/
theorem lemma_3_16 {V : Type*} [Fintype V] [DecidableEq V] (G : Multigraph V) (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (α : ℝ) (hα : 0 ≤ α) (hG : G.HasEdgeExpansion α)
    (S : Finset V) (s : V → Bool) :
    α * (min (Finset.univ.filter fun v => v ∉ S ∧ s v = false).card
        (Finset.univ.filter fun v => v ∉ S ∧ s v = true).card : ℕ) - (Δ : ℝ) * S.card ≤
      (G.disagreements S s : ℝ) :=
  VerifiedMilestones.lemma_3_16 G Δ hΔ α hα hG S s

end QSampVerif
