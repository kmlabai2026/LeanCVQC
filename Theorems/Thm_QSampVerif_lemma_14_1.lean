import Definitions.Def_QSampVerif_Resampler
import Solutions.Sol_QSampVerif_lemma_14_1

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Chung, Cojocaru, Lee, Lin, STOC 2027 submission (held version, sha256 dbc19d8f…7ee7),
Lemma 14.1 (Resampling accepted outputs), (481), p.184 (PDF 185).

There is a resampling circuit `R_C` for every target circuit `C`, produced from the description
of `C` by a classical polynomial-time map, whose induced map `T` on diagonal operators of the
output register `Y ∪ {⊥}` (`Y = {0,1}^{|outW|}`) satisfies `T(δ_⊥) = δ_⊥`, `T(|y⟩⟨y|) = P_C` for
`y ∈ Y`, `T(ρ) = p P_C + (1 − p) δ_⊥` with `p = Tr(ρ_acc)` for every output distribution `ρ`, and
`T(Y_acc) = Tr(Y_acc) P_C` for every diagonal Hermitian `Y`. -/
theorem lemma_14_1 :
    ∃ (R : (C : TargetCircuit) → Resampler C.outW.length) (f : Str → Str),
      PolyTimeComputable f ∧
      ∀ C : TargetCircuit, C.Valid →
        f C.encode = (R C).encode ∧ (R C).Valid ∧
        (R C).apply deltaNone = deltaNone ∧
        (∀ y : Qubits C.outW.length,
          (R C).apply (fun z => if z = some y then 1 else 0) = C.pushSomeQ) ∧
        (∀ ρ : Option (Qubits C.outW.length) → ℝ, (∀ z, 0 ≤ ρ z) → ∑ z, ρ z = 1 →
          (R C).apply ρ = fun z =>
            (∑ y, ρ (some y)) * C.pushSomeQ z + (1 - ∑ y, ρ (some y)) * deltaNone z) ∧
        (∀ Y : Option (Qubits C.outW.length) → ℝ,
          (R C).apply (fun z => if z = none then 0 else Y z) =
            fun z => (∑ y, Y (some y)) * C.pushSomeQ z) :=
  VerifiedMilestones.lemma_14_1

end QSampVerif
