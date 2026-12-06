import Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut
import Theorems.Lem_QSampVerif_NativeAdaptiveCounterfactual

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The complete raw reply path determines its original output effect
on every input matrix. Each admitted path contributes its full trace. -/
theorem nativeAcceptedOutput_pathTrace {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start count : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    nativeAcceptedOutput P next output start count history ρ o =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if output t = some o then (K * ρ * Kᴴ).trace else 0 := by
  let accept (tr : Transcript) := decide (output tr = some o)
  have hCut := adaptiveEffect_resourceCut P next accept start count 0 history
  rw [Nat.add_zero] at hCut
  change (adaptiveEffect P next accept start count history * ρ).trace = _
  rw [hCut,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  change ((Kᴴ * adaptiveEffect P next accept (start+count) 0 t * K) * ρ).trace =
    if output t = some o then (K * ρ * Kᴴ).trace else 0
  by_cases h : output t = some o
  · simp only [adaptiveEffect,accept,h,decide_true,if_true]
    let _ : DecidableEq (Qubits P.n) := Classical.decEq _
    change ((Kᴴ * 1 * K) * ρ).trace = (K * ρ * Kᴴ).trace
    rw [Matrix.mul_one,Matrix.mul_assoc (Kᴴ) K ρ,Matrix.trace_mul_comm]
  · simp only [adaptiveEffect,accept,h,decide_false,Bool.false_eq_true,if_false,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.trace_zero]

/-- The original fixed raw path has the same Kraus operator if the two
callbacks agree on that path's own chronological prefixes. -/
theorem adaptivePathKraus_eq_of_prefixCommand (P : Prover) (left right : Transcript → Str)
    (start count : ℕ) (a : Path P start count) (history : Transcript) :
    let full := adaptiveResourceHistory P left start count a history
    (∀ j < count, left (full.take (history.length+j)) = right (full.take (history.length+j))) →
    adaptivePathKraus P left start count a history = adaptivePathKraus P right start count a history := by
  intro full hCommand
  ext i j
  let ψ : QState P.n := Pi.single j 1
  have hPath := adaptivePath_eq_of_prefixCommand P left right start count a history ψ hCommand
  have hVec := ((adaptivePathKraus_apply P left start count a history ψ).trans (congrArg Prod.snd hPath)).trans
    (adaptivePathKraus_apply P right start count a history ψ).symm
  exact congrFun (by simpa only [ψ,Matrix.mulVec_single_one] using hVec :
    (adaptivePathKraus P left start count a history).col j =
    (adaptivePathKraus P right start count a history).col j) i

/-- A clock-indexed callback induces the same Kraus map from any two
prefixes at that clock, including on a completely unused raw suffix. -/
theorem adaptivePathKraus_eq_of_clock (P : Prover) (send : ℕ → Str)
    (start count : ℕ) (a : Path P start count) (left right : Transcript) (hLen : left.length = right.length) :
    adaptivePathKraus P (send ∘ List.length) start count a left =
      adaptivePathKraus P (send ∘ List.length) start count a right := by
  induction count generalizing start left right with
  | zero => rfl
  | succ k ih =>
    obtain ⟨raw,tail⟩ := a
    let msg := send left.length
    let row := (msg,reply P.steps[start]? raw)
    have hMessage : send right.length = msg := congrArg send hLen.symm
    have hLater : (left++[row]).length = (right++[row]).length := by simp only [List.length_append,hLen]
    simp only [adaptivePathKraus,Function.comp_apply,hMessage]
    exact congrArg (fun K => K * responseKraus P.steps[start]? msg raw)
      (ih (start+1) tail (left++[row]) (right++[row]) hLater)

/-- Refine an actual output by its unique admitted guard row and use
the selected physically equivalent callback on those raw paths. The
matrix trace identity also applies to signed and cross densities. -/
theorem nativeAcceptedOutput_guardedPaths {O D : Type*} [DecidableEq O] [Fintype D]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start count : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O)
    (selected : D → Transcript → Str) (guard : Path P start count → D → Prop)
    (hUnique : ∀ a, output (adaptiveResourceHistory P next start count a history) = some o → ∃! d, guard a d)
    (hAccept : ∀ a d, guard a d → output (adaptiveResourceHistory P next start count a history) = some o)
    (hCommand : ∀ a d, guard a d → let full := adaptiveResourceHistory P next start count a history
      ∀ j < count, next (full.take (history.length+j)) = selected d (full.take (history.length+j))) :
    nativeAcceptedOutput P next output start count history ρ o =
      ∑ d : D, ∑ a : Path P start count,
        let K := adaptivePathKraus P (selected d) start count a history
        if guard a d then (K * ρ * Kᴴ).trace else 0 := by
  rw [nativeAcceptedOutput_pathTrace,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  let F (d : D) := adaptivePathKraus P (selected d) start count a history
  change (if output t = some o then (K * ρ * Kᴴ).trace else 0) =
    ∑ d : D, if guard a d then (F d * ρ * (F d)ᴴ).trace else 0
  by_cases h : output t = some o
  · obtain ⟨d,hd,hOnly⟩ := hUnique a h
    rw [if_pos h,Finset.sum_eq_single d,if_pos hd]
    · exact congrArg (fun R => (R * ρ * Rᴴ).trace)
        (adaptivePathKraus_eq_of_prefixCommand P next (selected d) start count a history (hCommand a d hd))
    · intro e _ he
      exact if_neg (fun heGuard => he (hOnly e heGuard))
    · exact fun hdMem => (hdMem (Finset.mem_univ d)).elim
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun d _ => if_neg (fun hd => h (hAccept a d hd))).symm

end QSampVerif.NativeFixedTranscript
