import Theorems.Lem_QSampVerif_CCZNativeHonestDecoderProduct

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped Classical

private noncomputable def decoderFrameStep {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : CCZGlobalPreparationLayout.DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (g : Fin 11)
    (p : RegisterKeys v 42 × ℂ) : Option (RegisterKeys v 42 × ℂ) := do
  let i := CCZGlobalPreparationLayout.decoderHData g
  let b ← decodeBell v π (p.1 i) (keys g).1 (raw g)
  pure (Function.update p.1 i (absorbLogicalFrame π (keys g).2 b.1 b.2),
    p.2 * authenticatedHadamardCoeff v π (p.1 i) (keys g).1 (keys g).2 (raw g) b)

/-- The honest decoder's strict Bell checks and branch coefficients in the
original order, on the authenticated 42-wire working register. -/
noncomputable def decoderFramePrefix {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : CCZGlobalPreparationLayout.DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42)
    (endAt : Fin 12) : Option (RegisterKeys v 42 × ℂ) :=
  Fin.induction (some (k,1)) (fun g b => b.bind (decoderFrameStep π keys raw g)) endAt

private noncomputable def decoderLogicalPrefix {Ref : Type*} (ψ : Qubits 42 → Ref → ℂ) (endAt : Fin 12) : Qubits 42 → Ref → ℂ :=
  Fin.induction ψ (fun g f => logicalHadamardAt (CCZGlobalPreparationLayout.decoderHData g) f) endAt

private theorem decoderLogicalPrefix_fold {Ref : Type*} (ψ : Qubits 42 → Ref → ℂ) (endAt : Fin 12) :
    decoderLogicalPrefix ψ endAt = ((List.finRange 11).take endAt.val).foldl
      (fun f g => logicalHadamardAt (CCZGlobalPreparationLayout.decoderHData g) f) ψ := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ g ih =>
    have hg : g.val < (List.finRange 11).length := by simpa only [List.length_finRange] using g.isLt
    rw [decoderLogicalPrefix,Fin.induction_succ]
    change logicalHadamardAt (CCZGlobalPreparationLayout.decoderHData g) (decoderLogicalPrefix ψ g.castSucc) =
      ((List.finRange 11).take (g.val+1)).foldl _ ψ
    rw [ih,List.take_succ_eq_append_getElem hg,List.foldl_append]
    have he : (List.finRange 11)[g.val]'hg = g := by apply Fin.ext; simp
    rw [he]
    rfl

private theorem decoderLogicalPrefix_complete {Ref : Type*} (η : Ref → ℂ) :
    decoderLogicalPrefix (decodedPhaseInput η) 11 = decodedColumns
      (fun b => (magicState (b 0,b 1,b 2) : ℂ)) (fun b => (magicState (b 0,b 1,b 2) : ℂ)) η := by
  rw [decoderLogicalPrefix_fold]
  have hl : ((List.finRange 11).take ((11 : Fin 12).val)) = List.finRange 11 := by
    exact List.take_of_length_le (by decide)
  rw [hl]
  have hw : decoderHWord = (List.finRange 11).map (fun g => RealInstr.h (CCZGlobalPreparationLayout.decoderHData g)) := by
    unfold decoderHWord
    conv_lhs => rw [← List.ofFn_get decoderHadamards,List.ofFn_eq_map,List.map_map]
    rfl
  have h := decoderHWord_logical η
  rw [hw,List.foldl_map] at h
  exact h

private theorem physicalHadamardAt_scale {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v)) (i : Fin 42)
    (first second : Pad (Positions v)) (raw : BellRecord v) (f : RegisterBasis v 42 → Ref → ℂ) (c : ℂ) :
    physicalHadamardAt v 42 π i first second raw (fun a r => c * f a r) =
      fun a r => c * physicalHadamardAt v 42 π i first second raw f a r := by
  funext a r
  unfold physicalHadamardAt TrapCode.fourier
  rw [← mul_assoc,Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Simultaneously track the complete coherent output, scalar and updated
pad table of every fixed literal decoder report history. -/
theorem decoderWorkingPrefix_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : CCZGlobalPreparationLayout.DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k : RegisterKeys v 42) (ψ : Qubits 42 → Ref → ℂ) (n : Fin 12) :
    CCZGlobalPreparationLayout.decoderWorkingPrefix π keys raw (encodeRegister v 42 π k ψ) n =
      (decoderFramePrefix π keys raw k n).elim 0 (fun b a r =>
        b.2 * encodeRegister v 42 π b.1 (decoderLogicalPrefix ψ n) a r) := by
  induction n using Fin.induction with
  | zero =>
    funext a r
    change encodeRegister v 42 π k ψ a r = 1 * encodeRegister v 42 π k ψ a r
    rw [one_mul]
  | succ g ih =>
    simp only [CCZGlobalPreparationLayout.decoderWorkingPrefix,decoderFramePrefix,Fin.induction_succ]
    change physicalHadamardAt v 42 π (CCZGlobalPreparationLayout.decoderHData g) (keys g).1 (keys g).2 (raw g)
      (CCZGlobalPreparationLayout.decoderWorkingPrefix π keys raw (encodeRegister v 42 π k ψ) g.castSucc) = _
    rw [ih]
    change _ = ((decoderFramePrefix π keys raw k g.castSucc).bind (decoderFrameStep π keys raw g)).elim 0 _
    cases hb : decoderFramePrefix π keys raw k g.castSucc with
    | none =>
      funext a r
      simp [physicalHadamardAt,TrapCode.fourier]
    | some p =>
      let i := CCZGlobalPreparationLayout.decoderHData g
      let src := decoderLogicalPrefix ψ g.castSucc
      simp only [Option.elim_some,Option.bind_some]
      change physicalHadamardAt v 42 π i (keys g).1 (keys g).2 (raw g)
        (fun a r => p.2 * encodeRegister v 42 π p.1 src a r) = _
      rw [physicalHadamardAt_scale]
      funext a r
      rw [physicalHadamardAt_factor]
      cases hd : decodeBell v π (p.1 i) (keys g).1 (raw g) with
      | none => simp [decoderFrameStep,hd,i]
      | some b =>
        simp [decoderFrameStep,hd,i,decoderLogicalPrefix,Fin.induction_succ,src,mul_assoc]

namespace CCZGlobalPreparationLayout

/-- On a complete original decoder history, the literal physical commands
produce the two keyed magic-state triples with the exact branch coefficient. -/
theorem decoderProjectedFull_magic {Ref : Type*} {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (k : RegisterKeys v 42) (η : Ref → ℂ) (x : Qubits ambient)
    (hMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hRaw : ∀ g, P.decoderBasisBellReport node member g x = raw g) :
    P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0
      (encodeRegister v 42 π k (decodedPhaseInput η))) 11 x =
      (decoderFramePrefix π keys raw k 11).elim 0 (fun b => b.2 * encodeRegister v 42 π b.1
        (decodedColumns (fun q => (magicState (q 0,q 1,q 2) : ℂ)) (fun q => (magicState (q 0,q 1,q 2) : ℂ)) η)
        (P.decoderWorkingReport node member 11 x) (memory x)) := by
  rw [P.decoderProjectedPrefix_full node member memory π keys raw _ x hMemory hRaw,decoderWorkingPrefix_factor,
    decoderLogicalPrefix_complete]
  cases decoderFramePrefix π keys raw k 11 <;> rfl

/-- A complete accepted decoder history puts the keyed ideal CCZ state on
exactly the packets the parent retains, with a normalized independent factor
on the other 39 working packets. -/
theorem decoderProjectedFull_retained_factor {Ref : Type*} {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (memory : Qubits ambient → Ref) (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (hMemory : ∀ (g : Fin 11) y, memory (P.decoderFiberBase node member g
      (ambientPacketBasis (P.decoderBellPlace node member g) y).2) = memory y)
    (hAccepted : decoderFramePrefix π keys raw k 11 = some (final,c)) :
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ o, ‖outside o‖ ^ 2) = 1 ∧
      ∀ x : Qubits ambient, (∀ g, P.decoderBasisBellReport node member g x = raw g) →
        let kept := fun j : Fin 3 => P.decoderPacketReport x (node.retainedPacket member j)
        let rest := (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 x)).2
        P.decoderProjectedPrefix node member raw (P.decoderBoundaryAmplitude node member memory π keys raw 0
          (encodeRegister v 42 π k (decodedPhaseInput η))) 11 x =
          c * ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) kept * η (memory x)) * outside rest) := by
  obtain ⟨outside,hWeight,hOutside⟩ := decodedCipher_selected_factor π final η
  refine ⟨outside,hWeight,?_⟩
  intro x hRaw kept rest
  rw [P.decoderProjectedFull_magic node member memory π keys raw k η x hMemory hRaw,hAccepted]
  simp only [Option.elim_some]
  let a := P.decoderWorkingReport node member 11 x
  let chart := selectedRegister firstCandidateAddress (Report v)
  have hKept : (chart a).1 = kept := by
    funext j
    change a (firstCandidateAddress j) = _
    change P.decoderPacketReport x (node.decoderWorkingPackets member 11 (firstCandidateAddress j)) = _
    rw [node.decoderWorkingPackets_terminal]
  have hBasis : chart.symm (kept,rest) = a := by
    change chart.symm (kept,(chart a).2) = a
    rw [← hKept,Prod.eta,Equiv.symm_apply_apply]
  have he := hOutside kept rest (memory x)
  change encodeRegister v 42 π final _ (chart.symm (kept,rest)) (memory x) = _ at he
  rw [hBasis] at he
  exact congrArg (fun z : ℂ => c*z) he

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
