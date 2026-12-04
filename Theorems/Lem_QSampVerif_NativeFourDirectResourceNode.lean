import Theorems.Lem_QSampVerif_NativePacketDirectResponse
import Theorems.Lem_QSampVerif_DistillationPhysicalOuterStep
import Theorems.Lem_QSampVerif_DistillationReplayBudget

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev Word (m : ℕ) := Fin m → ZMod 2
private abbrev Key (m : ℕ) := Word m × Word m
private abbrev Reports (n : ℕ) := Fin 3 → Word n

/-- Absorb the clear survivor correction into the original rectangular
ciphertext operator. It depends only on the Pauli coefficient and
the fixed support indicator. -/
noncomputable def nativeFourDirectResidual {n : ℕ} {S B : Type*} (bad : Fin 4 → Bool)
    (q : Key (3*n)) (A : Matrix B (Word n × S) ℂ) : Matrix B (Word n × S) ℂ :=
  if parentBad bad then A
  else
    let p := measuredPaulisOfReport q
    residualWithRootPauli A (replacementLabels (selectedBadChild bad) p.x p.z)

theorem nativeFourDirectResidual_refMass {n : ℕ} {S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (Ω : Matrix S S ℂ) (bad : Fin 4 → Bool) (q : Key (3*n)) (A : Matrix B (Word n × S) ℂ) :
    refMass (liveReference (Word n) Ω) (nativeFourDirectResidual bad q A) =
      refMass (liveReference (Word n) Ω) A := by
  unfold nativeFourDirectResidual
  split
  · rfl
  · exact residualWithRootPauli_refMass Ω _ _

private theorem sourceFourSign_square (a : ZMod 2) : PauliBinary.sign a * PauliBinary.sign a = 1 := by
  rw [← PauliBinary.sign_add,(by decide : ∀ b : ZMod 2, b+b=0),PauliBinary.sign_zero]

private theorem nativeFourSingleCoefficient {m : ℕ} {A B : Type*} (q : Key m) (K : Matrix B A ℂ) :
    let M : Matrix (Word m × (Unit × B)) (Word m × A) ℂ :=
      Matrix.of fun x y => if x.1 = y.1+q.1 then PauliBinary.sign (q.2 ⬝ᵥ y.1) * K x.2.2 y.2 else 0
    retainedPauliResidual M q () = K := by
  intro M
  ext b a
  have hCard : (Fintype.card (Word m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [retainedPauliResidual,Matrix.submatrix_apply,id_eq,measuredPauliCoeff,Matrix.of_apply,
    M,if_true,← mul_assoc,sourceFourSign_square,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel₀ hCard,one_mul]

/-- The original accepted clear CSS row can be reduced at its exact
native response coefficient, even when the prover's workspace is too
small to admit an honest packet split. -/
theorem nativeFourDirectRow_framed {n : ℕ} {S B : Type*} [Fintype S]
    (V : AddSubgroup (Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : Key n) (q : Key (3*n)) (A : Matrix B (Word n × S) ℂ)
    (r : Reports n) (hr : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    amplitudeDensity (retainedDecodedPauliBranch (fun _ => A) (trapJoin r) q *ᵥ preparedPaddedCSSNode children aux p) =
      amplitudeDensity (nativeFourDirectResidual bad q A *ᵥ rootPad p
        (fun x : Word n × S => framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  let M : Matrix (Word (3*n) × (Unit × B)) (Word (3*n) × (Word n × S)) ℂ :=
    Matrix.of fun x y => if x.1 = y.1+q.1 then PauliBinary.sign (q.2 ⬝ᵥ y.1) * A x.2.2 y.2 else 0
  have hA : retainedPauliResidual M q () = A := nativeFourSingleCoefficient q A
  have hBranch : (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix (fun b => ((),b)) id =
      retainedDecodedPauliBranch (fun _ => A) (trapJoin r) q := by
    ext b x
    simp only [retainedDecodedPauliBranch,Matrix.submatrix_apply,Matrix.of_apply,id_eq]
    split
    · change _ * retainedPauliResidual M q () b x.2 = _
      rw [hA]
    · rfl
  have hResidual : framedNodeResidual bad M q () = nativeFourDirectResidual bad q A := by
    simp only [framedNodeResidual,nativeFourDirectResidual,hA]
  have h := acceptedPaddedCSSNode_framed V s hs bad children hClean aux p M q () r
  unfold acceptedPaddedCSSNodeBranch at h
  dsimp only at h
  rw [if_pos hr,hBranch,hResidual] at h
  exact h

/-- The direct coefficients of an arbitrary native Four response spend
the same collective reference after absorbing the fixed survivor
Paulis. All actual raw reply coordinates are retained. -/
theorem nativeFourDirectNode_reference {n ambient : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (step : RoundStep ambient)
    (select : Qubits step.outW.length → Word (3*n)) (message : Str) (bad : Fin 4 → Bool)
    (K : Matrix (Qubits ambient) (Word (3*n) × (Word n × S)) ℂ) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : Key (3*n),
      refMass (liveReference (Word n) Ω)
        (nativeFourDirectResidual bad q (nativePacketResponsePauli step select message K raw q))) =
      refMass (extendMeasuredReference (3*n) (liveReference (Word n) Ω)) K := by
  simp only [nativeFourDirectResidual_refMass]
  exact nativePacketResponsePauli_reference step select message K (liveReference (Word n) Ω)

end QSampVerif.Distillation
