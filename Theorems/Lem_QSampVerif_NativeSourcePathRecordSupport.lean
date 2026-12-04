import Theorems.Lem_QSampVerif_NativeSourceLoggedCall

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem nativeSourcePathRecord_slice {N m tape : ℕ} (width : Fin N → ℕ)
    (slot : ∀ j, Fin (width j) ↪ Fin tape)
    (hApart : ∀ i j, i ≠ j → ∀ k, slot i k ∉ Set.range (slot j))
    (stage : Fin N → NativeSourceRecordedStage m tape)
    (record : ∀ j, (stage j).Report → Qubits (width j))
    (hWrite : ∀ j a r, (stage j).next a r = Steane.replaceBits (slot j) a (record j r))
    (js : List (Fin N)) (hSingle : js.Nodup)
    (path : NativeSourceRecordedStage.Path (js.map stage)) (a : Qubits tape) (ψ : QState m)
    (i : Fin N) :
    let out := (NativeSourceRecordedStage.outputs (js.map stage) path a ψ).1
    (i ∈ js → ∃ r, out ∘ slot i = record i r) ∧
      (i ∉ js → out ∘ slot i = a ∘ slot i) := by
  induction js generalizing a ψ with
  | nil =>
    constructor
    · intro no
      exact False.elim (List.not_mem_nil no)
    · intro _
      rfl
  | cons j js ih =>
    change (stage j).Report × NativeSourceRecordedStage.Path (js.map stage) at path
    let next := (stage j).next a path.1
    let live := (stage j).state a path.1 ψ
    let out := (NativeSourceRecordedStage.outputs (js.map stage) path.2 next live).1
    have hTail := ih (List.nodup_cons.mp hSingle).2 path.2 next live
    change (i ∈ j::js → ∃ r, out ∘ slot i = record i r) ∧
      (i ∉ j::js → out ∘ slot i = a ∘ slot i)
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with he | he
      · subst j
        refine ⟨path.1,(hTail.2 (List.nodup_cons.mp hSingle).1).trans ?_⟩
        unfold next
        rw [hWrite]
        exact funext (Steane.replaceBits_inside (slot i) a (record i path.1))
      · exact hTail.1 he
    · intro hm
      have hOff : i ≠ j := fun e => hm (List.mem_cons.mpr (Or.inl e))
      refine (hTail.2 (fun h => hm (List.mem_cons.mpr (Or.inr h)))).trans ?_
      unfold next
      rw [hWrite]
      funext k
      exact Steane.replaceBits_outside (slot j) a (record j path.1) (slot i k) (hApart i j hOff k)

/-- Each completed physical path contains an actual local record in
every allocated source slice. Later original attempts preserve it. -/
theorem nativeSourceOrderedCalls_recordSupport {N m tape : ℕ} (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ j, Fin (width j) ↪ Fin tape)
    (hApart : ∀ i j, i ≠ j → ∀ k, slot i k ∉ Set.range (slot j))
    (a : Qubits tape) (ψ : QState m) :
    let stages := List.ofFn fun i => (T i).placed (chart (i.val+1)) (slot i)
    ∀ (path : NativeSourceRecordedStage.Path stages) (i : Fin N),
      ∃ raw : (T i).Report, (NativeSourceRecordedStage.outputs stages path a ψ).1 ∘ slot i = (T i).record raw := by
  intro stages
  let stage (j : Fin N) := (T j).placed (chart (j.val+1)) (slot j)
  change ∀ (path : NativeSourceRecordedStage.Path (List.ofFn stage)) (i : Fin N),
    ∃ raw : (T i).Report, (NativeSourceRecordedStage.outputs (List.ofFn stage) path a ψ).1 ∘ slot i = (T i).record raw
  rw [List.ofFn_eq_map]
  intro path i
  exact (nativeSourcePathRecord_slice width slot hApart stage (fun j => (T j).record)
    (fun _ _ _ => rfl) (List.finRange N) (List.nodup_finRange N) path a ψ i).1 (List.mem_finRange i)

end QSampVerif.HNTest.NativeLabel
