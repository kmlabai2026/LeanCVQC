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
- `Theorems/` contains the published statements for Theorem 14.5 and all ten milestones. The ten milestone declarations use the accepted Lean proofs. Theorem 14.5 remains open. Supporting proofs cover the interaction probabilities, finite-coin simulation bounds, and protocol parameter estimates.
- `Solutions/` contains accepted proofs for all ten published milestones. Each proof has a distinct declaration under `VerifiedMilestones` so that later proofs can import several milestones together. The proofs of Lemmas 4.3, 13.10, and 13.11 are by **I am wealthy**, and the proof of Lemma 3.18 is by **OvermanOu**.

Lemma 3.13 verifies the concatenated Steane code's exact distance, encoding circuit, logical gates, and polynomial-time encoder and strict decoders. The encoder uses **Nickrobbins95**'s verified clocking theorem to obtain a total polynomial-time compiler on binary strings. [Steane proof](https://prove2.me/submissions/d8acf43a-8584-4e1a-8fc1-5748657b0cc0) · [Clocking theorem proof](https://prove2.me/submissions/abe2c10a-a848-4708-ade7-19a1321ac161)

The proof of Lemma 14.1 builds with the verified finite-stack encoding compiler. Prove2Me closed the milestone when it accepted the compiler proof. [Resampling proof](https://prove2.me/submissions/94299604-9bec-4749-8dc6-938ccc5b5a2e) · [Compiler proof](https://prove2.me/submissions/bcd06b79-dfd0-4235-9ab6-1566484ee92e)

Lemma 3.15 uses **milia**’s verified Margulis–Gabber–Galil quadratic-form bound and its dependencies from [Formalpedia](https://github.com/prove2me/formalpedia/tree/22c157a4124cae346929f3f8ef86a31c3c0e63f2/envs/0df444a). The local `Thm_DetANN_*` modules contain the accepted proofs under their published theorem names.

The Section 13 preparation Fourier theorem verifies inversion and the reference-mass normalization for arbitrary finite abelian character groups. The preparation composition proofs derive the centered error for a cross term from the positive-input estimate and then sum over the two component indices and the common Kraus record. [Fourier proof](https://prove2.me/submissions/273222c7-b33c-4496-a1d2-6bea93c44baa) · [Preparation composition](Theorems/Lem_QSampVerif_PreparationComposition.lean)

The imported Lean source is distributed under [Apache 2.0](LICENSE-APACHE). The mission definitions were contributed by **iris**. The `Def_QAlgorithms_*` dependencies were contributed by **Goku**, with `Def_QAlgorithms_Defs_Complexity` contributed by **Gohan**. [Prove2Me terms](https://prove2.me/terms)

## Compilation tolerance

Section 11 gives an approximate H/CCZ compilation guarantee. Section 14 uses exact output equality. Every H/CCZ circuit with computational-basis inputs and measurements has dyadic probabilities, while the valid Clifford+T target H–T–H returns zero with probability $(2 + \sqrt{2})/4$. This rules out exact output preservation for the pinned target model. [Lean counterexample](Theorems/Lem_QSampVerif_RealCompilerRounding.lean)

The checked error transfer adds the compilation TV error to both completeness and soundness. Finite-coin implementation error enters completeness once and soundness twice. [Error transfer](Theorems/Lem_QSampVerif_CompiledOutput.lean)

The real compiler emits an explicit H/CCZ gate word with a checked gate count and an exponentially accurate output distribution. It realifies H, S, X, and CNOT exactly. It approximates the realified T gate by reversible selection with dyadic weights followed by oblivious amplitude amplification. A verified translation preserves the compiled circuit's output distribution in the mission's Clifford+T instruction model. Verified finite-stack implementations cover binary precision, interval comparisons, physical gate emission, and serialization of the full compiled circuit in polynomial time. The native soundness analysis remains open. [Circuit compiler](Theorems/Lem_QSampVerif_RealCircuitCompiler.lean) · [T-gate approximation](Theorems/Lem_QSampVerif_RealTicketMatrix.lean) · [Native encoding](Theorems/Lem_QSampVerif_RealCompilerNativeEncoding.lean) · [Binary precision machine](Theorems/Lem_QSampVerif_DyadicRootMachine.lean) · [Physical gate emitter](Theorems/Lem_QSampVerif_PhysicalEmitter.lean) · [Uniform compiler](Theorems/Lem_QSampVerif_UniformRealCompiler.lean)
