import Theorems.Lem_QSampVerif_NativeAdaptiveTranscript
import Theorems.Lem_QSampVerif_NativeAdaptivePlacement
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical

noncomputable section

/-- The physical report is used as a literal list. A word with a wrong
length projects to zero because no basis assignment reports that word. -/
def rawResponse {n : ℕ} (s : Option (RoundStep n)) (msg raw : Str) (ψ : QState n) : QState n :=
  match s with
  | none => ψ
  | some step => fun x =>
    if step.outW.map x = raw then runLayered step.circ (loadX step.inW (padEnc msg) ψ) x else 0

theorem rawResponse_reply {n : ℕ} (s : Option (RoundStep n)) (msg : Str) (a : Outcome s) (ψ : QState n) :
    rawResponse s msg (reply s a) ψ = response s msg ψ a := by
  cases s with
  | none => rfl
  | some step =>
    funext x
    have h : List.ofFn (x ∘ step.outW.get) = step.outW.map x := by
      rw [← List.map_ofFn, show List.ofFn step.outW.get = step.outW from List.ofFn_getElem]
    change Qubits step.outW.length at a
    simp only [rawResponse,reply,response,project]
    rw [← h]
    apply if_congr _ rfl rfl
    exact ⟨fun h i => congrFun (List.ofFn_injective h) i,fun h => congrArg List.ofFn (funext h)⟩

/-- The literal step and the complete classical message and reply on
one report path, before any later verifier processing. -/
abbrev RoundRecord (n : ℕ) := Option (RoundStep n) × (Str × Str)

def replayRecord {n : ℕ} (ψ : QState n) (record : RoundRecord n) : QState n :=
  rawResponse record.1 record.2.1 record.2.2 ψ

def adaptiveRecords (P : Prover) (next : Transcript → Str) :
    (i k : ℕ) → Path P i k → Transcript → List (RoundRecord P.n)
  | _, 0, _, _ => []
  | i, k+1, (a,tail), tr =>
    let round := P.steps[i]?
    let word := (next tr,reply round a)
    (round,word) :: adaptiveRecords P next (i+1) k tail (tr++[word])

/-- The recorded path determines the projected vector by a literal native
operator fold, even when future messages depend on the exact raw reports. -/
theorem adaptivePath_eq_replay (P : Prover) (next : Transcript → Str) (i k : ℕ) (a : Path P i k)
    (tr : Transcript) (ψ : QState P.n) :
    let records := adaptiveRecords P next i k a tr
    adaptivePath P next i k a tr ψ = (tr ++ records.map Prod.snd, records.foldl replayRecord ψ) := by
  induction k generalizing i tr ψ with
  | zero => simp [adaptivePath,adaptiveRecords]
  | succ k ih =>
    rcases a with ⟨a,tail⟩
    simp only [adaptivePath,adaptiveRecords,List.map_cons,List.foldl_cons,replayRecord,rawResponse_reply]
    rw [ih]
    simp only [List.append_assoc,List.singleton_append]

/-- Remapping the native step preserves each spectator fiber's raw
branch, so independent copies remain factored on every report path. -/
theorem rawResponse_remap_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState m) (rest : {i : Fin m // i ∉ Set.range e} → Bool) :
    let split := wireSubsetBasisEquiv e
    (fun u => rawResponse (some (remapStep e s)) msg raw ψ (split.symm (u,rest))) =
      rawResponse (some s) msg raw (fun u => ψ (split.symm (u,rest))) := by
  dsimp only
  by_cases h : raw.length = s.outW.length
  · let a : Qubits s.outW.length := fun j => raw.get ⟨j.val,by rw [h]; exact j.isLt⟩
    have hA : List.ofFn a = raw := by
      apply List.ext_getElem
      · simp [h]
      · intro i h₁ h₂
        simp only [List.getElem_ofFn, a, List.get_eq_getElem]
    let b : Outcome (some (remapStep e s)) := outcomeRemap e s a
    let base : Outcome (some s) := a
    have hWord : reply (some (remapStep e s)) b = raw :=
      (outcomeRemap_word e s a).trans hA
    have hMoved := rawResponse_reply (some (remapStep e s)) msg b ψ
    have hBase := rawResponse_reply (some s) msg base (fun u => ψ ((wireSubsetBasisEquiv e).symm (u,rest)))
    rw [hWord] at hMoved
    rw [show reply (some s) base = raw from hA] at hBase
    rw [hMoved,hBase]
    exact remap_reply_fiber e s msg a ψ rest
  · funext u
    have hBase (x : Qubits n) : s.outW.map x ≠ raw := fun he => h (by simpa only [List.length_map] using (congrArg List.length he).symm)
    have hMoved (x : Qubits m) : (remapStep e s).outW.map x ≠ raw := fun he => h (by
      simpa only [remapStep,List.length_map] using (congrArg List.length he).symm)
    simp only [rawResponse,if_neg (hBase _),if_neg (hMoved _)]

/-- Put the recorded native step on its original physical copy bank,
preserving the message and raw report fields. -/
def remapRecord {n m : ℕ} (e : Fin n ↪ Fin m) (record : RoundRecord n) : RoundRecord m :=
  (record.1.map (remapStep e),record.2)

theorem rawResponse_smul {n : ℕ} (s : Option (RoundStep n)) (msg raw : Str)
    (c : ℂ) (ψ : QState n) : rawResponse s msg raw (c • ψ) = c • rawResponse s msg raw ψ := by
  cases s with
  | none => rfl
  | some step =>
    funext x
    have h : loadX step.inW (padEnc msg) (c • ψ) = c • loadX step.inW (padEnc msg) ψ := rfl
    simp only [rawResponse,h,← nativeCircuitLinear_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    split <;> simp

private theorem replayRecord_smul {n : ℕ} (c : ℂ) (ψ : QState n) (record : RoundRecord n) :
    replayRecord (c • ψ) record = c • replayRecord ψ record :=
  rawResponse_smul record.1 record.2.1 record.2.2 c ψ

theorem replayRecords_smul {n : ℕ} (c : ℂ) (ψ : QState n) (records : List (RoundRecord n)) :
    records.foldl replayRecord (c • ψ) = c • records.foldl replayRecord ψ := by
  induction records generalizing ψ with
  | nil => rfl
  | cons record tail ih => simp only [List.foldl_cons,replayRecord_smul,ih]

/-- An entire contiguous recorded copy schedule acts independently in
each complementary basis fiber, with its literal adaptive reports fixed. -/
theorem replayRecords_remap_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (records : List (RoundRecord n))
    (ψ : QState m) (rest : {i : Fin m // i ∉ Set.range e} → Bool) :
    let split := wireSubsetBasisEquiv e
    (fun u => (records.map (remapRecord e)).foldl replayRecord ψ (split.symm (u,rest))) =
      records.foldl replayRecord (fun u => ψ (split.symm (u,rest))) := by
  induction records generalizing ψ with
  | nil => rfl
  | cons record tail ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih]
    obtain ⟨s,msg,raw⟩ := record
    cases s with
    | none => rfl
    | some step =>
      exact congrArg (fun u => tail.foldl replayRecord u) (rawResponse_remap_fiber e step msg raw ψ rest)

/-- Product across disjoint copy banks is maintained on each full report
branch, allowing earlier real-copy outputs to be entangled within their
own untouched banks. -/
theorem replayRecords_remap_product {n m : ℕ} (e : Fin n ↪ Fin m) (records : List (RoundRecord n))
    (ψ : QState m) (base : QState n) (other : ({i : Fin m // i ∉ Set.range e} → Bool) → ℂ)
    (hProd : ∀ u rest, ψ ((wireSubsetBasisEquiv e).symm (u,rest)) = other rest * base u) :
    ∀ u rest, (records.map (remapRecord e)).foldl replayRecord ψ ((wireSubsetBasisEquiv e).symm (u,rest)) =
      other rest * records.foldl replayRecord base u := by
  intro u rest
  have h := replayRecords_remap_fiber e records ψ rest
  have hFiber : (fun v => ψ ((wireSubsetBasisEquiv e).symm (v,rest))) = other rest • base :=
    funext fun v => hProd v rest
  dsimp only at h
  rw [hFiber,replayRecords_smul] at h
  exact congrFun h u

end

end QSampVerif.NativeFixedTranscript
