import Theorems.Lem_QSampVerif_ProtocolTargetClearTerminalHandoff

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length
private abbrev Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- At all original gate reads the compatible clear words are determined
by the internal refinement. The terminal sample is absent. -/
theorem targetRoundNativeAccept_gate_output_eq {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C)
    (z z' : Qubits C.outW.length) (j : ℕ) (hj : j < Start lam C) :
    targetRoundNativeAccept π b z ((targetReadRounds lam C)[j]?) =
      targetRoundNativeAccept π b z' ((targetReadRounds lam C)[j]?) := by
  have hCount : Start lam C ≤ (targetReadRounds lam C).length := by
    rw [targetReadRounds_length_eq]
    exact Nat.le_add_right ..
  let i : Fin (targetReadRounds lam C).length := ⟨j,hj.trans_le hCount⟩
  rcases targetReadRound_cases_at lam C i with ⟨g,wire,hGate,hAt,_⟩ | ⟨g,a,d,e,s,hGate,hAt,_⟩ | ⟨out,hAt,_⟩
  · change j = targetReadGateStart lam C g.val at hAt
    rw [hAt,targetReadRound_hadamard lam C g wire hGate]
    rfl
  · change j = targetReadGateStart lam C g.val+s.val at hAt
    rw [hAt,targetReadRound_ccz lam C g a d e s hGate]
    rfl
  · have he : j = Start lam C+out.val := hAt
    exact False.elim (Nat.not_lt_of_ge (he.symm ▸ Nat.le_add_right _ out.val) hj)

private theorem nativePlainSum_congr_decoders {B : ℕ → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (m : ℕ → ℕ) (U : ∀ j, Matrix (Word m j × B (j+1)) (B j) ℂ)
    (raw : ∀ j, Word m j) (A A' : ∀ j, Word m j → Finset (Word m j))
    (k h : ℕ) (hAccept : ∀ j, k ≤ j → j < k+h → A j (raw j) = A' j (raw j))
    (q : FutureUseMasks m k h) (ψ : B k → ℂ) :
    (∑ y : FutureUseOutcomes m raw A k h,
      nativePlainMass (loadedSuffixPlain m B U raw A k h q y ψ)) =
    ∑ y : FutureUseOutcomes m raw A' k h,
      nativePlainMass (loadedSuffixPlain m B U raw A' k h q y ψ) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let row (w : Word m k) := measuredWordSlice (A := B (k+1)) (w+q.1.1) *ᵥ (U k *ᵥ ψ)
    let value (w : Word m k) := ∑ y : FutureUseOutcomes m raw A (k+1) h,
      nativePlainMass (loadedSuffixPlain m B U raw A (k+1) h q.2 y (row w))
    let value' (w : Word m k) := ∑ y : FutureUseOutcomes m raw A' (k+1) h,
      nativePlainMass (loadedSuffixPlain m B U raw A' (k+1) h q.2 y (row w))
    change (∑ p : ↥(A k (raw k)) × FutureUseOutcomes m raw A (k+1) h,
        nativePlainMass (loadedSuffixPlain m B U raw A (k+1) h q.2 p.2 (row p.1))) =
      ∑ p : ↥(A' k (raw k)) × FutureUseOutcomes m raw A' (k+1) h,
        nativePlainMass (loadedSuffixPlain m B U raw A' (k+1) h q.2 p.2 (row p.1))
    simp only [Fintype.sum_prod_type]
    change (∑ w : ↥(A k (raw k)), value w) = ∑ w : ↥(A' k (raw k)), value' w
    rw [Finset.sum_coe_sort (A k (raw k)) value,Finset.sum_coe_sort (A' k (raw k)) value',
      hAccept k le_rfl (by omega)]
    apply Finset.sum_congr rfl
    intro w _
    exact ih (k+1) (fun j hl hu => hAccept j (by omega) (by omega)) q.2 (row w)

/-- The coefficient left by summing the strict original gate rows is
independent of the terminal output word. It uses the same raw responses
and the same native clear matrices for every terminal word. -/
theorem targetChronologicalClearGateMass_output_eq {v lam ambient : ℕ} {C : TargetCircuit}
    (R : Type) [Fintype R] (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (b : TargetPadRefinement lam C) (x z : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (q : FutureUseMasks (targetReadPadWidth v lam C) 0 (Start lam C))
    (ψ : targetChronologicalBasis v lam C R hOut split tracks 0 → ℂ) :
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let m := targetReadPadWidth v lam C
    let k := Start lam C
    let path (output : Qubits C.outW.length) := targetNativePauliPath π cap b output step msg raw
    let select (j : ℕ) := (path x).select j ((path x).raw j)
    let accept (output : Qubits C.outW.length) (j : ℕ) (_ : Word m j) := (path output).accept j
    let U := targetChronologicalPrepare R hOut split tracks (targetRefinedCCZMember b) (some (π,b))
    (∑ y : FutureUseOutcomes m select (accept x) 0 k,
        nativePlainMass (loadedSuffixPlain m B U select (accept x) 0 k q y ψ)) =
      ∑ y : FutureUseOutcomes m select (accept z) 0 k,
        nativePlainMass (loadedSuffixPlain m B U select (accept z) 0 k q y ψ) := by
  intro B m k path select accept U
  apply nativePlainSum_congr_decoders m U select (accept x) (accept z) 0 k _ q ψ
  intro j _ hj
  exact targetRoundNativeAccept_gate_output_eq π b x z j (by simpa only [Nat.zero_add] using hj)

end QSampVerif
