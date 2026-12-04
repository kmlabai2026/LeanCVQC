import Theorems.Lem_QSampVerif_NativeAdaptiveResponseKraus
import Theorems.Lem_QSampVerif_NativeAdaptiveRecordIndices
import Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical

/-- The exact original transcript at a resource cut contains every
response, including empty rounds and replies longer than the view. -/
def adaptiveResourceHistory (P : Prover) (next : Transcript → Str) (start count : ℕ) (raw : Path P start count)
    (history : Transcript) : Transcript :=
  history ++ (adaptiveRecords P next start count raw history).map Prod.snd

theorem adaptiveResourceHistory_length (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (raw : Path P start count) (history : Transcript) :
    (adaptiveResourceHistory P next start count raw history).length = history.length + count := by
  simp only [adaptiveResourceHistory,List.length_append,List.length_map,adaptiveRecords_length]

private theorem adaptiveEffect_with_native_response (P : Prover) (next : Transcript → Str)
    (accept : Transcript → Bool) (start count : ℕ) (history : Transcript) :
    let s := P.steps[start]?
    let msg := next history
    adaptiveEffect P next accept start (count+1) history = ∑ a : Outcome s,
      (responseKraus s msg a)ᴴ * adaptiveEffect P next accept (start+1) count (history++[(msg,reply s a)]) *
        responseKraus s msg a := by
  dsimp only
  rw [adaptiveEffect]
  cases P.steps[start]? with
  | none =>
    change adaptiveEffect P next accept (start+1) count (history++[(next history,[])]) =
      ∑ _ : Unit, (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)ᴴ *
        adaptiveEffect P next accept (start+1) count (history++[(next history,[])]) * 1
    simp only [Fintype.sum_unique,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  | some s => rfl

/-- Exact operator splicing at an arbitrary original adaptive round.
It applies to the actual prover without any honest-layout premise. -/
theorem adaptiveEffect_resourceCut (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start count remaining : ℕ) (history : Transcript) :
    adaptiveEffect P next accept start (count+remaining) history =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        Kᴴ * adaptiveEffect P next accept (start+count) remaining t * K := by
  induction count generalizing start history with
  | zero =>
    have hCard : Fintype.card (Path P start 0) = 1 :=
      (Fintype.card_congr (show Path P start 0 ≃ Unit from Equiv.refl Unit)).trans Fintype.card_unit
    simp only [Nat.zero_add,Nat.add_zero,adaptivePathKraus,adaptiveResourceHistory,adaptiveRecords,
      List.map_nil,List.append_nil,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Finset.sum_const,
      Finset.card_univ,hCard,one_nsmul]
  | succ count ih =>
    rw [Nat.succ_add,adaptiveEffect_with_native_response]
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start+1) count, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    let s := P.steps[start]?
    let K := responseKraus s (next history) a
    let tr := history ++ [(next history,reply s a)]
    rw [ih (start+1) tr,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro tail _
    simp only [adaptiveResourceHistory,adaptiveRecords,List.map_cons,List.append_assoc,List.singleton_append,
      adaptivePathKraus,Matrix.conjTranspose_mul,Matrix.mul_assoc,tr,s,
      show start+1+count = start+(count+1) by omega]

/-- A rejected adaptive cut has no accepted continuation if the final
verdict is determined to reject on every extension of that transcript. -/
theorem adaptiveEffect_zero_of_no_extension (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start rounds : ℕ) (history : Transcript) (h : ∀ tr, history <+: tr → accept tr = false) :
    adaptiveEffect P next accept start rounds history = 0 := by
  induction rounds generalizing start history with
  | zero => rw [adaptiveEffect,h history (List.prefix_refl _)]; rfl
  | succ k ih =>
    rw [adaptiveEffect_with_native_response]
    have hTail (a : Outcome P.steps[start]?) :
        adaptiveEffect P next accept (start+1) k (history++[(next history,reply P.steps[start]? a)]) = 0 :=
      ih (start+1) _ (fun tr ht => h tr ((show history <+: history++[(next history,reply P.steps[start]? a)] from ⟨_,rfl⟩).trans ht))
    simp only [hTail,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]

/-- The original accepted output acts on every original resource
branch separately. A failed resource branch vanishes before the
target effect, and the density is never renormalized. -/
theorem nativeAcceptedOutput_resourceCut {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (admit : Transcript → Bool)
    (start count remaining : ℕ) (history : Transcript)
    (hReject : ∀ a : Path P start count,
      let t := adaptiveResourceHistory P next start count a history
      admit t = false → ∀ τ, t <+: τ → output τ = none)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    nativeAcceptedOutput P next output start (count+remaining) history ρ o =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if admit t then nativeAcceptedOutput P next output (start+count) remaining t (K * ρ * Kᴴ) o else 0 := by
  let accept (tr : Transcript) := decide (output tr = some o)
  change (adaptiveEffect P next accept start (count+remaining) history * ρ).trace = _
  rw [adaptiveEffect_resourceCut,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  let E := adaptiveEffect P next accept (start+count) remaining t
  change ((Kᴴ * E * K) * ρ).trace =
    if admit t then (E * (K * ρ * Kᴴ)).trace else 0
  have hTrace : ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
    calc
      _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  cases h : admit t with
  | false =>
    have hE : E = 0 := adaptiveEffect_zero_of_no_extension P next accept (start+count) remaining t
      (fun tr ht => by simp only [accept,hReject a h tr ht,reduceCtorEq,decide_false])
    rw [hTrace,hE]
    simp
  | true => simpa only [h,if_true] using hTrace

/-- The accepted original raw resource branches obey the incoming
operator budget collectively, even when the prover replies adaptively. -/
theorem adaptiveResourceCut_jointKraus (P : Prover) (next : Transcript → Str) (admit : Transcript → Bool)
    (start count : ℕ) (history : Transcript) :
    (∑ a : Path P start count,
      let K := adaptivePathKraus P next start count a history
      if admit (adaptiveResourceHistory P next start count a history) then Kᴴ * K else 0) ≤ 1 := by
  rw [← adaptivePathKraus_gram P next start count history]
  apply Finset.sum_le_sum
  intro a _
  split
  · exact le_rfl
  · exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)

end QSampVerif.NativeFixedTranscript
