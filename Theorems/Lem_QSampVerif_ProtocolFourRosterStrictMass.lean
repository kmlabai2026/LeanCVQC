import Theorems.Lem_QSampVerif_ProtocolFourRosterChronology

set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 2700000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open Distillation NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)

abbrev StrictReportArray := {raw : ∀ i : Fin (rounds jobs depth), Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2 //
  ∀ i, R.ValidReport i (raw i)}

private theorem project_rejected (i : Fin (rounds jobs depth)) (raw : Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2)
    (h : ¬R.ValidReport i raw) (ψ : QState ambient) : R.project i raw ψ = 0 := by
  unfold project nativeDistillationAccepted
  exact if_neg h

private theorem project_zero (i : Fin (rounds jobs depth)) (raw : Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2) :
    R.project i raw 0 = 0 := by
  unfold project nativeDistillationAccepted
  split
  · simpa only [zero_smul] using rawResponse_smul _ [] (distillationRawReport raw) 0 (0 : QState ambient)
  · rfl

private theorem rejectedFold_zero (raw : ∀ i : Fin (rounds jobs depth), Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2)
    (h : ¬∀ i, R.ValidReport i (raw i)) (ψ : QState ambient) :
    (List.ofFn fun i => R.project i (raw i)).foldl (fun s f => f s) ψ = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  let layers := List.ofFn fun j => R.project j (raw j)
  have hAt : i.val < layers.length := by simpa only [layers,List.length_ofFn] using i.isLt
  have hSplit : layers = layers.take i.val ++ R.project i (raw i)::layers.drop (i.val+1) := by
    calc
      _ = layers.take (i.val+1) ++ layers.drop (i.val+1) := (List.take_append_drop ..).symm
      _ = _ := by
        rw [List.take_succ_eq_append_getElem hAt,List.append_assoc]
        simp only [layers,List.getElem_ofFn,Fin.eta,List.singleton_append]
  change layers.foldl (fun s f => f s) ψ = 0
  rw [hSplit,List.foldl_append,List.foldl_cons,R.project_rejected i (raw i) hi]
  have hRemain : ∀ layer ∈ layers.drop (i.val+1), layer 0 = 0 := by
    intro layer hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hl)
    exact R.project_zero j (raw j)
  generalize layers.drop (i.val+1) = rest at hRemain ⊢
  induction rest with
  | nil => rfl
  | cons f rest ih =>
    rw [List.foldl_cons,hRemain f List.mem_cons_self]
    exact ih (fun g hg => hRemain g (List.mem_cons_of_mem _ hg))

/-- Every discarded report path has zero physical amplitude, so the
strict accepted roster histories carry the entire incoming honest mass. -/
theorem chronological_strict_mass (ref : ({i : Fin ambient // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    (∑ raw : R.StrictReportArray, bornWeight
      ((List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ)) = bornWeight ψ := by
  intro ψ
  let weight (raw : ∀ i : Fin (rounds jobs depth), Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2) :=
    bornWeight ((List.ofFn fun i => R.project i (raw i)).foldl (fun s f => f s) ψ)
  have hWeight (raw : R.StrictReportArray) :
      bornWeight ((List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ) =
        weight raw.val := by
    have hm : (List.ofFn fun i => R.project i (raw.val i)) =
        (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).map (fun a s => a.project s) := by
      rw [List.map_ofFn]
      rfl
    change _ = bornWeight ((List.ofFn fun i => R.project i (raw.val i)).foldl (fun s f => f s) ψ)
    rw [hm,List.foldl_map]
  have hVanishing (raw : ∀ i : Fin (rounds jobs depth), Fin 3 → Fin (jobs[job i].resourceRows v) → ZMod 2)
      (h : ¬∀ i, R.ValidReport i (raw i)) : weight raw = 0 := by
    change bornWeight ((List.ofFn fun i => R.project i (raw i)).foldl (fun s f => f s) ψ) = _
    rw [R.rejectedFold_zero raw h ψ]
    simp [bornWeight]
  calc
    _ = ∑ raw : R.StrictReportArray, weight raw.val := Finset.sum_congr rfl (fun raw _ => hWeight raw)
    _ = ∑ raw, if ∀ i, R.ValidReport i (raw i) then weight raw else 0 := by
      rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
    _ = ∑ raw, weight raw := by
      apply Finset.sum_congr rfl
      intro raw _
      split
      · rfl
      · exact (hVanishing raw ‹_›).symm
    _ = _ := R.chronological_mass ref

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay
