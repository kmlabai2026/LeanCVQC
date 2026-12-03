import Theorems.Lem_QSampVerif_CCZNativePlacedNodeSpectator

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2500000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private theorem runPacketCipher_zero_fiber {Ref : Type*} {v roles : ℕ}
    (word : List (CipherPacketGate roles)) (φ : RegisterBasis v roles → Ref → ℂ) (r : Ref)
    (h : ∀ a, φ a r = 0) (a : RegisterBasis v roles) : runPacketCipher word φ a r = 0 := by
  induction word generalizing φ a with
  | nil => exact h a
  | cons g word ih =>
    apply ih (applyPacketGate g φ) _ a
    intro b
    cases g with
    | cnot q => exact h _
    | hadamard q =>
      simp only [applyPacketGate,physicalPacketFourierAt,TrapCode.fourier,h,mul_zero,Finset.sum_const_zero]

private theorem runThreeBlockCnot_zero_fiber {Ref : Type*} {v : ℕ} (gs : List OuterCnot)
    (φ : RegisterBasis v 42 → Ref → ℂ) (r : Ref) (h : ∀ a, φ a r = 0) (a : RegisterBasis v 42) :
    runThreeBlockCnot gs φ a r = 0 := by
  rw [runThreeBlockCnot_eq_word]
  have aux (word : List (Fin 2 ↪ Fin 42)) (f : RegisterBasis v 42 → Ref → ℂ)
      (hf : ∀ b, f b r = 0) (b : RegisterBasis v 42) :
      runAddressedCnotCipher id word f b r = 0 := by
    induction word generalizing f b with
    | nil => exact hf _
    | cons q tail ih => exact ih (physicalCNOTAt q f) (fun _ => hf _) _
  exact aux _ _ h a

private theorem runLocalPacket_zero_fiber {v roles ambient : ℕ}
    (place : Fin roles × Fin (3*7^v) ↪ Fin ambient) (C : Layered ambient)
    (T : (RegisterBasis v roles → AmbientPacketReference place → ℂ) →
      RegisterBasis v roles → AmbientPacketReference place → ℂ)
    (hRun : ∀ φ, runLayered C (ambientPacketState place φ) = ambientPacketState place (T φ))
    (hZero : ∀ φ r, (∀ a, φ a r = 0) → ∀ a, T φ a r = 0)
    (ψ : QState ambient) (x : Qubits ambient)
    (h : ∀ a, ψ ((ambientPacketBasis place).symm (a,(ambientPacketBasis place x).2)) = 0) :
    runLayered C ψ x = 0 := by
  let φ (a : RegisterBasis v roles) (r : AmbientPacketReference place) :=
    ψ ((ambientPacketBasis place).symm (a,r))
  have he : ambientPacketState place φ = ψ := by
    funext y
    exact congrArg ψ ((ambientPacketBasis place).symm_apply_apply y)
  rw [← he,hRun]
  exact hZero φ (ambientPacketBasis place x).2 h (ambientPacketBasis place x).1

private theorem reference_eq_of_canonical {v roles ambient : ℕ}
    (q : Fin roles × Fin (3*7^v) ↪ Fin ambient) {A : Type*} (read : Qubits ambient → A)
    (h : ∀ x, read ((ambientPacketBasis q).symm (0,(ambientPacketBasis q x).2)) = read x)
    (x : Qubits ambient) (a : RegisterBasis v roles) :
    read ((ambientPacketBasis q).symm (a,(ambientPacketBasis q x).2)) = read x := by
  let y := (ambientPacketBasis q).symm (a,(ambientPacketBasis q x).2)
  have hy : ambientPacketBasis q y = (a,(ambientPacketBasis q x).2) := Equiv.apply_symm_apply _ _
  have he := h y
  rw [hy] at he
  exact he.symm.trans (h x)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem inverseDecoder_zero_fiber (ψ : QState ambient) (x : Qubits ambient)
    (h : ∀ a, ψ ((ambientPacketBasis (P.outerDecoderPlace node member)).symm
      (a,(ambientPacketBasis (P.outerDecoderPlace node member) x).2)) = 0) :
    runLayered (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ ψ x = 0 :=
  runLocalPacket_zero_fiber _ _ _ (nativeOuterDecoderEval_run _)
    (fun φ r hz a => runThreeBlockCnot_zero_fiber outerDecoderGates φ r hz a) ψ x h

private theorem decoderRead_zero_fiber (raw : Fin 11 → BellRecord v) (g : Fin 11)
    (ψ : QState ambient) (x : Qubits ambient) (h : ∀ a,
      ψ ((ambientPacketBasis (P.decoderBellPlace node member g)).symm
        (a,(ambientPacketBasis (P.decoderBellPlace node member g) x).2)) = 0) :
    P.decoderReadBranch node member raw g ψ x = 0 := by
  unfold decoderReadBranch
  split
  · exact runLocalPacket_zero_fiber _ _ _ (nativeBellReadEval_run _)
      (fun φ r hz a => runPacketCipher_zero_fiber (nativeBellCipherWord 1) φ r hz a) ψ x h
  · rfl

private theorem decoderProjectedPrefix_syndrome_support
    (raw : Fin 11 → BellRecord v) (syndromeRaw : SyndromeRegisters (Report v))
    (ψ : QState ambient) (hψ : ∀ x, P.syndromeBasisReport node member x ≠ syndromeRaw → ψ x = 0)
    (n : Fin 12) (x : Qubits ambient) (hx : P.syndromeBasisReport node member x ≠ syndromeRaw) :
    P.decoderProjectedPrefix node member raw ψ n x = 0 := by
  induction n using Fin.induction generalizing x with
  | zero => exact hψ x hx
  | succ g ih =>
    simp only [decoderProjectedPrefix,Fin.induction_succ]
    apply P.decoderRead_zero_fiber node member raw g _ x
    intro a
    have hy := reference_eq_of_canonical (P.decoderBellPlace node member g)
      (P.syndromeBasisReport node member) (P.syndromeBasisReport_bellFiber node member g) x a
    exact ih _ (hy.trans_ne hx)

private theorem decoderProjectedPrefix_decoder_support (raw : Fin 11 → BellRecord v)
    (ψ : QState ambient) (n : Fin 12) (x : Qubits ambient) (g : Fin 11) (hg : g.val < n.val)
    (hx : P.decoderBasisBellReport node member g x ≠ raw g) :
    P.decoderProjectedPrefix node member raw ψ n x = 0 := by
  induction n using Fin.induction generalizing x with
  | zero => exact (Nat.not_lt_zero _ hg).elim
  | succ j ih =>
    simp only [decoderProjectedPrefix,Fin.induction_succ]
    by_cases he : j = g
    · subst j
      exact if_neg hx
    · apply P.decoderRead_zero_fiber node member raw j _ x
      intro a
      have hlt : g.val < j.val := by
        have hne : g.val ≠ j.val := fun h => he (Fin.ext h.symm)
        change g.val < j.val+1 at hg
        omega
      have hy := reference_eq_of_canonical (P.decoderBellPlace node member j)
        (P.decoderBasisBellReport node member g) (P.decoderFiberBase_otherRaw node member he) x a
      exact ih _ hlt (hy.trans_ne hx)

/-- All projected native commands preserve the literal syndrome and decoder
report guards. The proof holds for arbitrary incoming amplitudes. -/
theorem projectPlacedNode_zero_unless_reports
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (useRaw : Fin 14 → UseBankReports v) (syndromeRaw : SyndromeRegisters (Report v))
    (decoderRaw : Fin 11 → BellRecord v) (ψ : QState ambient) (x : Qubits ambient)
    (h : ¬ (P.syndromeBasisReport node member x = syndromeRaw ∧
      ∀ g, P.decoderBasisBellReport node member g x = decoderRaw g)) :
    P.projectPlacedNode node member split tracks useRaw syndromeRaw decoderRaw ψ x = 0 := by
  let first := P.roundEval split tracks node member (⟨0,by decide⟩ : Fin cczDistillationNodeRounds)
  let L : Layered ambient := first.circ
  let used := P.projectNodeUseLayer node member split tracks useRaw (runLayered L ψ)
  let synd := P.syndromeDecoderBranch node member syndromeRaw used
  let D : Layered ambient := (nativeOuterDecoderEval (P.outerDecoderPlace node member)).circ
  change P.decoderCommandPrefix node member split tracks decoderRaw (runLayered D synd) 11 x = 0
  rw [P.decoderCommandPrefix_eq node member split tracks]
  by_cases hs : P.syndromeBasisReport node member x = syndromeRaw
  · push Not at h
    obtain ⟨g,hg⟩ := h hs
    exact P.decoderProjectedPrefix_decoder_support node member decoderRaw _ 11 x g g.isLt hg
  · refine P.decoderProjectedPrefix_syndrome_support node member decoderRaw syndromeRaw _ ?_ 11 x hs
    intro y hy
    apply P.inverseDecoder_zero_fiber node member _ y
    intro a
    have hz := reference_eq_of_canonical (P.outerDecoderPlace node member)
      (P.syndromeBasisReport node member) (P.syndromeBasisReport_outerFiber node member) y a
    exact if_neg (hz.trans_ne hy)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
