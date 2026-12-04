import Theorems.Lem_QSampVerif_ProtocolTargetHistoryOperator
import Theorems.Lem_QSampVerif_ProtocolTargetPauliOutputReference
import Theorems.Lem_QSampVerif_NativeMBQCPauliHistory

set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev Label (m : ℕ → ℕ) (j : ℕ) := Word m j × Word m j

private theorem targetClearOutcomeMass_raw_eq {B : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (Word m j × B (j+1)) (B j) ℂ)
    (accept : ∀ j, Finset (Word m j)) (left right : ∀ j, Word m j)
    (k count : ℕ) (q : FutureUseMasks m k count) (ψ : B k → ℂ) :
    let A (j : ℕ) (_ : Word m j) := accept j
    (∑ y : FutureUseOutcomes m left A k count, nativePlainMass (loadedSuffixPlain m B U left A k count q y ψ)) =
      ∑ y : FutureUseOutcomes m right A k count, nativePlainMass (loadedSuffixPlain m B U right A k count q y ψ) := by
  intro A
  induction count generalizing k with
  | zero => rfl
  | succ h ih =>
    change (∑ y : ↥(accept k) × FutureUseOutcomes m left A (k+1) h,
      nativePlainMass (loadedSuffixPlain m B U left A k (h+1) q y ψ)) =
      ∑ y : ↥(accept k) × FutureUseOutcomes m right A (k+1) h,
        nativePlainMass (loadedSuffixPlain m B U right A k (h+1) q y ψ)
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) q.2 (measuredWordSlice (y.val+q.1.1) *ᵥ (U k *ᵥ ψ))

private theorem targetHistoryUniformReference_reindex {B : ℕ → Type} [∀ j, Fintype (B j)] {k j : ℕ} (e : k = j) :
    (nativePacketUniformReference (B k)).submatrix (Equiv.cast (congrArg B e)).symm
      (Equiv.cast (congrArg B e)).symm = nativePacketUniformReference (B j) := by
  cases e
  rfl

/-- The averaged literal native Born path is exactly a sum of the
complete adaptive reference histories and their true strict clear
row masses. Both factors use the same original outcome and Pauli tape. -/
theorem targetChronological_bornReplay_historyExpansion {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (P : Prover) (next : Transcript → Str) (start : ℕ)
    (a : Path P start (targetReadRounds lam C).length) (past : Transcript)
    (hLen : start+(targetReadRounds lam C).length ≤ P.steps.length)
    (G : Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ψ : TargetGateLivePast v lam C Unit 0 → ℂ) :
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let m := targetReadPadWidth v lam C
    let count := (targetReadRounds lam C).length
    let path := targetNativePauliPath_adaptive π cap b output P next start a past
    let E := targetOriginalNativeReadPadTapeEquiv hOut π split tracks b
    let W := targetChronologicalPrepare (v := v) Unit hOut split tracks (targetRefinedCCZMember b) none
    let pads := targetChronologicalPad hOut π split tracks b (1 : Matrix Unit Unit ℂ)
    let orders (j : ℕ) := if h : j < Last lam C then b.order ⟨j,h⟩ else fun _ => false
    let χ : B 0 → ℂ := targetClearLoadedGate orders 0 ψ ∘
      Equiv.cast (targetChronologicalBasis_boundary v lam C Unit hOut split tracks 0 (Nat.zero_le _))
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let read (j : ℕ) (_ : Transcript) := targetRoundNativeSelector v cap ((targetReadRounds lam C)[j]?)
    (Fintype.card (OriginalTargetPadTape π split tracks b) : ℝ)⁻¹ *
      (∑ p : OriginalTargetPadTape π split tracks b, if path.passes 0 count (E p).1 then
        bornWeight (adaptivePath P next start count a past (G *ᵥ (pads p 0 *ᵥ χ))).2 else 0) =
    ∑ q : FutureUseMasks m 0 count,
      let H := nativePacketProverPauliPathEquiv P m start count (a,q)
      refMass (nativePacketUniformReference (B count))
        (nativePreparedPacketDirectHistoryOperator m step read next past (fun j _ => W j) G count H) *
      targetChronologicalClearHistoryWeight Unit hOut π split tracks cap step H b output ψ := by
  intro B m count path E W pads orders χ step read
  rw [targetChronological_bornReplay_plainMass hOut π split tracks cap b output output P next start a past hLen G χ]
  apply Finset.sum_congr rfl
  intro q _
  let H := nativePacketProverPauliPathEquiv P m start count (a,q)
  let F := nativePreparedPacketDirectHistoryOperator m step read next past (fun j _ => W j) G count H
  let U := targetChronologicalPrepare Unit hOut split tracks (targetRefinedCCZMember b) (some (π,b))
  let raw (j : ℕ) := path.select j (path.raw j)
  let rawH (j : ℕ) := read j [] (nativePacketHistoryCut m step H j).1
  let accept (j : ℕ) (_ : Word m j) := targetRoundNativeAccept π b output ((targetReadRounds lam C)[j]?)
  have hCipher : refMass (nativePacketUniformReference (B (physicalReadPathEnd 0 count)))
      (path.fixedDirectPauliOperator W 0 count q G) = refMass (nativePacketUniformReference (B count)) F := by
    let e : physicalReadPathEnd 0 count = count := by rw [physicalReadPathEnd_eq_add,Nat.zero_add]
    have h : path.fixedDirectPauliOperator W 0 count q G = F.submatrix id (Equiv.cast (congrArg B e)) :=
      targetChronologicalHistory_operator_eq π cap b output P next start a past hLen q W G
    rw [h,refMass_reindex_columns,targetHistoryUniformReference_reindex e]
  have hTape : futureUseMasksEquiv m 0 count (fun j => targetNativeHistoryLabel step H (0+j.val)) = q := by
    simp only [targetNativeHistoryLabel_eq_cut]
    exact targetNativeHistory_masks P start a q
  have hClear : (∑ y : FutureUseOutcomes m raw accept 0 count,
        nativePlainMass (loadedSuffixPlain m B U raw accept 0 count q y χ)) =
      targetChronologicalClearHistoryWeight Unit hOut π split tracks cap step H b output ψ := by
    let qH := futureUseMasksEquiv m 0 count (fun j => targetNativeHistoryLabel step H (0+j.val))
    change _ = ∑ y : FutureUseOutcomes m rawH accept 0 count,
      nativePlainMass (loadedSuffixPlain m B U rawH accept 0 count qH y χ)
    rw [show qH = q from hTape]
    exact targetClearOutcomeMass_raw_eq m U (fun j => accept j 0) raw rawH 0 count q χ
  exact congrArg₂ (· * ·) hCipher hClear

end QSampVerif
