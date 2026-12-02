# Formalized-CVQC

Lean formalization of *Classical Verification of Quantum Sampling with Negligible Error*. [Prove2Me mission](https://prove2.me/missions/Classical_Verification_of_Quantum_Sampling_with_Negligible_Error)

## Build

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
```

The project pins Lean 4.33.1 and the mission’s Mathlib revision. The build uses the local source files and needs no Prove2Me credentials.

## Project layout

- `Definitions/` contains the mission definitions and their Prove2Me imports, along with the checked Pauli binary representation and concatenated Steane check spaces.
- `Theorems/` contains the published statements for Theorem 14.5 and all ten milestones. The mission statement files mirror the platform’s `sorry` placeholders. Supporting proofs cover the interaction probabilities, finite-coin simulation bounds, and protocol parameter estimates.
- `Solutions/` contains the accepted proofs of Lemmas 3.15, 3.16, 3.18, 3.19, 4.3, 12.14, 13.10, 13.11, and 14.1. Each submission builds as its own module and retains its top-level `solution` declaration. The proofs of Lemmas 4.3, 13.10, and 13.11 are by **I am wealthy**, and the proof of Lemma 3.18 is by **OvermanOu**.

The proof of Lemma 14.1 builds with the verified finite-stack encoding compiler. Prove2Me closed the milestone when it accepted the compiler proof. [Resampling proof](https://prove2.me/submissions/94299604-9bec-4749-8dc6-938ccc5b5a2e) · [Compiler proof](https://prove2.me/submissions/bcd06b79-dfd0-4235-9ab6-1566484ee92e)

Lemma 3.15 uses **milia**’s verified Margulis–Gabber–Galil quadratic-form bound and its dependencies from [Formalpedia](https://github.com/prove2me/formalpedia/tree/22c157a4124cae346929f3f8ef86a31c3c0e63f2/envs/0df444a). The local `Thm_DetANN_*` modules contain the accepted proofs under their published theorem names.

The imported Lean source is distributed under [Apache 2.0](LICENSE-APACHE). The mission definitions were contributed by **iris**. The `Def_QAlgorithms_*` dependencies were contributed by **Goku**, with `Def_QAlgorithms_Defs_Complexity` contributed by **Gohan**. [Prove2Me terms](https://prove2.me/terms)

## Compilation tolerance

Section 11 gives an approximate H/CCZ compilation guarantee. Section 14 uses exact output equality. Every H/CCZ circuit with computational-basis inputs and measurements has dyadic probabilities, while the valid Clifford+T target H–T–H returns zero with probability $(2 + \sqrt{2})/4$. This rules out exact output preservation for the pinned target model. [Lean counterexample](Theorems/Lem_QSampVerif_RealCompilerRounding.lean)

The checked error transfer adds the compilation TV error to both completeness and soundness. Finite-coin implementation error enters completeness once and soundness twice. Realification itself preserves the target law exactly after ignoring the extra phase wire. The polynomial-time real synthesis step still needs a Lean proof. [Error transfer](Theorems/Lem_QSampVerif_SimulationError.lean) · [Realification](Theorems/Lem_QSampVerif_Realification.lean)
