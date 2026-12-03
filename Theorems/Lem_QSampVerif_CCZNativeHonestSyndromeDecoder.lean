import Theorems.Lem_QSampVerif_CCZNativeSyndromeDecoderSeparation

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2350000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection
open scoped Classical

private noncomputable def codedNodePhase {Ref : Type*} (η : Ref → ℂ) (a : Qubits 42) (r : Ref) : ℂ :=
  let p := transversalBasis a
  PauliBinary.sign (parity p.1 p.2.1 p.2.2) * encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) p r

private noncomputable def logicalNodePhase {Ref : Type*} (η : Ref → ℂ) (a : Blocks Logical) (r : Ref) : ℂ :=
  PauliBinary.sign (parity a.1 a.2.1 a.2.2) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r)

private theorem logicalNodePhase_encoded {Ref : Type*} (η : Ref → ℂ) :
    (fun a r => encodeThree (logicalNodePhase η) (transversalBasis a) r) = codedNodePhase η := by
  funext a r
  exact (transversal_ccz_encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) (transversalBasis a) r).symm

private theorem encodeRegister_codedNodePhase_scale {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) (s : ℂ) :
    encodeRegister v 42 π keys (codedNodePhase (fun q : Ref × ℂ => η q.1 * q.2)) a (r,s) =
      encodeRegister v 42 π keys (codedNodePhase η) a r * s := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have h : codedNodePhase (fun q : Ref × ℂ => η q.1 * q.2) b (r,s) = codedNodePhase η b r * s := by
    unfold codedNodePhase encodeThree
    dsimp only
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg ((PauliBinary.sign (parity (transversalBasis b).1 (transversalBasis b).2.1 (transversalBasis b).2.2)) * ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    split <;> simp_all only [zero_mul,mul_assoc]
  rw [h,mul_assoc]

/-- The live phased outer-code amplitude used by the original syndrome
input, evaluated in the logical reference coordinate. -/
noncomputable abbrev placedSyndromePhase {Ref : Type*} (η : Ref → ℂ) := codedNodePhase η

theorem encodedPlacedSyndromePhase_value {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (η : Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    encodeRegister v 42 π keys (placedSyndromePhase η) a r =
      encodeRegister v 42 π keys (placedSyndromePhase (fun _ : Unit => 1)) a () * η r := by
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  have he : placedSyndromePhase η b r = placedSyndromePhase (fun _ : Unit => 1) b () * η r := by
    unfold placedSyndromePhase codedNodePhase encodeThree
    dsimp only
    rw [mul_assoc,Finset.sum_mul]
    apply congrArg ((PauliBinary.sign (parity (transversalBasis b).1 (transversalBasis b).2.1 (transversalBasis b).2.2)) * ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    split <;> simp_all only [zero_mul,mul_assoc,mul_one]
  rw [he,mul_assoc]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The loaded syndrome input carries the entire original unopened H bank
in the untouched reference of the syndrome command. -/
noncomputable def honestSyndromeDecoderInput {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v) (η : Ref → ℂ) : QState ambient :=
  let q := P.syndromePlace node member
  ambientPacketState q fun a r =>
    let x := P.syndromeFiberBase node member r
    let κ := (memory x,P.decoderFutureAmplitude node π decoderKeys 0 x)
    encodeRegister v 78 π syndromeKeys (initializedSyndromeState (codedNodePhase (fun t : Ref × ℂ => η t.1 * t.2))) a κ

/-- Direct basis evaluation of the original loaded syndrome input. -/
theorem honestSyndromeDecoderInput_evalCipher {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (η : Ref → ℂ) (x : Qubits ambient) :
    let q := P.syndromePlace node member
    let a := ambientPacketBasis q x
    let y := P.syndromeFiberBase node member a.2
    P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η x =
      encodeRegister v 78 π syndromeKeys (initializedSyndromeState (placedSyndromePhase (fun t : Ref × ℂ => η t.1 * t.2)))
        a.1 (memory y,P.decoderFutureAmplitude node π decoderKeys 0 y) := rfl

/-- The complete reported syndrome branch preserves its measured words in
basis and contributes the exact fine-grained syndrome coefficient. -/
noncomputable def syndromeDecoderBranch (raw : SyndromeRegisters (Report v)) (ψ : QState ambient) : QState ambient :=
  fun x => if P.syndromeBasisReport node member x = raw then
    runLayered (nativeSyndromeEval (P.syndromePlace node member)).circ ψ x else 0

private theorem syndromeDecoderBranch_eq_boundary {Ref : Type*} (memory : Qubits ambient → Ref)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (syndromeRaw : SyndromeRegisters (Report v)) (raw : Fin 11 → BellRecord v) (η : Ref → ℂ)
    (hMemory : ∀ x, memory (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = memory x) :
    let newKeys := runSyndromeKeys syndromeKeys
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys newKeys) (zeroSyndromePads v) syndromeRaw
    let nextMemory (x : Qubits ambient) := (memory x,if P.syndromeBasisReport node member x = syndromeRaw then coeff else 0)
    P.syndromeDecoderBranch node member syndromeRaw (P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η) =
      P.decoderBoundaryAmplitude node member nextMemory π decoderKeys raw 0
        (encodeRegister v 42 π (syndromeDataKeys newKeys) (codedNodePhase (fun r : Ref × ℂ => η r.1 * r.2))) := by
  intro newKeys coeff nextMemory
  funext x
  let q := P.syndromePlace node member
  let κ (r : AmbientPacketReference q) :=
    let z := P.syndromeFiberBase node member r
    (memory z,P.decoderFutureAmplitude node π decoderKeys 0 z)
  let μ (r : Ref × ℂ) := η r.1 * r.2
  let a := P.decoderWorkingReport node member 0 x
  have hκ : κ (ambientPacketBasis q x).2 = (memory x,P.decoderFutureAmplitude node π decoderKeys 0 x) :=
    Prod.ext (hMemory x) (P.decoderFutureAmplitude_syndromeFiber node member π decoderKeys x)
  have h := P.syndromeEval_honest_factor node member κ π syndromeKeys (logicalNodePhase μ) x
  dsimp only at h
  rw [logicalNodePhase_encoded] at h
  let U : Layered ambient := (nativeSyndromeEval q).circ
  change runLayered U (P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η) x =
    referenceSyndromeAmplitude v π (syndromeReportKeys newKeys) (zeroSyndromePads v)
      (P.syndromeBasisReport node member x) * encodeRegister v 42 π (syndromeDataKeys newKeys) (codedNodePhase μ) a
        (κ (ambientPacketBasis q x).2) at h
  unfold syndromeDecoderBranch decoderBoundaryAmplitude
  change (if P.syndromeBasisReport node member x = syndromeRaw then
    runLayered U (P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η) x else 0) = _
  rw [h,hκ]
  have hR0 : P.decoderReportsMatch node member raw 0 x := fun g hg => False.elim (Nat.not_lt_zero g.val hg)
  rw [if_pos hR0]
  dsimp only [μ,nextMemory]
  rw [encodeRegister_codedNodePhase_scale,encodeRegister_codedNodePhase_scale]
  by_cases hRaw : P.syndromeBasisReport node member x = syndromeRaw
  · simp only [hRaw,if_true,a,coeff]
    ring
  · rw [if_neg hRaw,if_neg hRaw,mul_zero,zero_mul]

/-- The original syndrome command and complete final decoder place the
ideal authenticated CCZ state on the exact three retained node packets.
The syndrome coefficient joins the complete fine-grained Bell coefficient. -/
theorem honestSyndromeFinalDecoder_retained {Ref : Type*} (memory : Qubits ambient → Ref)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (syndromeKeys : RegisterKeys v 78) (decoderKeys : DecoderPairKeys v)
    (syndromeRaw : SyndromeRegisters (Report v)) (raw : Fin 11 → BellRecord v) (η : Ref → ℂ)
    (final : RegisterKeys v 42) (c : ℂ)
    (hSyndromeMemory : ∀ x, memory (P.syndromeFiberBase node member
      (ambientPacketBasis (P.syndromePlace node member) x).2) = memory x)
    (hOuterMemory : ∀ x, memory (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) x).2) = memory x)
    (hBellMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hAccepted : decoderFramePrefix π decoderKeys raw
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys syndromeKeys))) 11 = some (final,c)) :
    let coeff := referenceSyndromeAmplitude v π (syndromeReportKeys (runSyndromeKeys syndromeKeys)) (zeroSyndromePads v) syndromeRaw
    let start := P.honestSyndromeDecoderInput node member memory π syndromeKeys decoderKeys η
    let after := P.syndromeDecoderBranch node member syndromeRaw start
    let out := P.decoderCommandPrefix node member split tracks raw
      (runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ after) 11
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, P.syndromeBasisReport node member x = syndromeRaw →
        (∀ g, P.decoderBasisBellReport node member g x = raw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        out x = c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * (η (memory x) * coeff)) * outside rest) := by
  intro coeff start after out
  let mem (x : Qubits ambient) := (memory x,if P.syndromeBasisReport node member x = syndromeRaw then coeff else 0)
  have hO (y : Qubits ambient) : mem (P.outerDecoderFiberBase node member
      (ambientPacketBasis (P.outerDecoderPlace node member) y).2) = mem y := by
    unfold mem
    rw [hOuterMemory,P.syndromeBasisReport_outerFiber node member y]
  have hB (g : Fin 11) (y : Qubits ambient) : mem (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = mem y := by
    unfold mem
    rw [hBellMemory,P.syndromeBasisReport_bellFiber node member g y]
  obtain ⟨outside,hWeight,hRetain⟩ := P.honestFinalDecoder_retained node member mem split tracks π decoderKeys raw
    (syndromeDataKeys (runSyndromeKeys syndromeKeys)) final c (fun r => η r.1 * r.2) hO hB hAccepted
  refine ⟨outside,hWeight,?_⟩
  intro x hSy hRaw kept rest
  have h := hRetain x hRaw
  let layers : Layered ambient := (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
  have hAfter := P.syndromeDecoderBranch_eq_boundary node member memory π syndromeKeys decoderKeys syndromeRaw raw η hSyndromeMemory
  dsimp only at hAfter
  change after = _ at hAfter
  change P.decoderCommandPrefix node member split tracks raw (runLayered layers after) 11 x = _
  rw [hAfter]
  have hx : mem x = (memory x,coeff) := by unfold mem; rw [if_pos hSy]
  change P.decoderCommandPrefix node member split tracks raw (runLayered layers _) 11 x =
    c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * (η (mem x).1 * (mem x).2)) * outside rest) at h
  rw [hx] at h
  exact h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
