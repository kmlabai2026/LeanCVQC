import Definitions.Def_QAlgorithms_Defs_Gates
import Solutions.Sol_QSampVerif_lemma_3_19

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 3.19 (Pauli character cancellation), p.23 (PDF 24).

For an arbitrary operator `ρ` and operators `B_{a,b}`, `C_{a,b}` of compatible dimensions,
`(1/4) Σ_{r,x ∈ F₂} Σ_{a,b,a',b' ∈ F₂} (−1)^{r(a+a') + x(b+b')} (X^a Z^b ⊗ B_{a,b}) ρ
(X^{a'} Z^{b'} ⊗ C_{a',b'})† = Σ_{a,b ∈ F₂} (X^a Z^b ⊗ B_{a,b}) ρ (X^a Z^b ⊗ C_{a,b})†`.

**Formalization Note.** `F₂ = ZMod 2`; `X, Z` are the published `pauliX`, `pauliZ`; the qubit is
the first tensor factor; `ρ` and the `B`, `C` may be rectangular. -/
theorem lemma_3_19 {κ κ' κ₁ κ₂ : Type*} [Fintype κ] [Fintype κ'] [Fintype κ₁] [Fintype κ₂]
    (ρ : Matrix (Bool × κ) (Bool × κ') ℂ) (B : ZMod 2 → ZMod 2 → Matrix κ₁ κ ℂ)
    (C : ZMod 2 → ZMod 2 → Matrix κ₂ κ' ℂ) :
    (1 / 4 : ℂ) • ∑ r : ZMod 2, ∑ x : ZMod 2, ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ a' : ZMod 2,
      ∑ b' : ZMod 2, ((-1 : ℂ) ^ (r * (a + a') + x * (b + b')).val) •
        (((pauliX ^ a.val * pauliZ ^ b.val) ⊗ₖ B a b) * ρ *
          ((pauliX ^ a'.val * pauliZ ^ b'.val) ⊗ₖ C a' b')ᴴ) =
    ∑ a : ZMod 2, ∑ b : ZMod 2,
      ((pauliX ^ a.val * pauliZ ^ b.val) ⊗ₖ B a b) * ρ *
        ((pauliX ^ a.val * pauliZ ^ b.val) ⊗ₖ C a b)ᴴ :=
  VerifiedMilestones.lemma_3_19 ρ B C

end QSampVerif
