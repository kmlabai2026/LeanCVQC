import Theorems.Lem_QSampVerif_NativeSourceGrowingTape
import Theorems.Lem_QSampVerif_NativeSourceDeferredPhaseGuard

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The gates and recorded acceptance wires travel together when a
chronological source stage is placed on a larger live chart. -/
abbrev NativeSourceTapeStage (m : ℕ) := Layered m × List (Fin m × Bool)

private def placeSourceTapeStage {n m : ℕ} (e : Fin n ↪ Fin m)
    (s : NativeSourceTapeStage n) : NativeSourceTapeStage m :=
  (Steane.embedCircuit e s.1,s.2.map (fun item => (e item.1,item.2)))

/-- Each guard uses the same ordered tape addresses in the fixed-width
phase test, even when later retained calls allocate a fresh chart. -/
def nativeSourceTapeStages (n tape : ℕ) : (K : ℕ) →
    (∀ i : Fin K, NativeSourceTapeStage (nativeSourceWidth n (i.val+1)+tape)) →
    List (NativeSourceTapeStage (nativeSourceWidth n K+tape))
  | 0,_ => []
  | K+1,C =>
    let earlier : List (NativeSourceTapeStage (nativeSourceWidth n (K+1)+tape)) :=
      (nativeSourceTapeStages n tape K (fun j => C j.castSucc)).map
        (placeSourceTapeStage (sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape))
    let last : NativeSourceTapeStage (nativeSourceWidth n (K+1)+tape) := C (Fin.last K)
    earlier ++ [last]

private theorem flatten_placedSourceTapeStages {n m : ℕ} (e : Fin n ↪ Fin m) (stages : List (NativeSourceTapeStage n)) :
    (stages.map (placeSourceTapeStage e)).flatMap Prod.fst = Steane.embedCircuit e (stages.flatMap Prod.fst) := by
  induction stages with
  | nil => rfl
  | cons a stages ih =>
    simp only [List.map_cons,List.flatMap_cons,placeSourceTapeStage,ih,Steane.embedCircuit,List.map_append]

theorem nativeSourceTapeStages_circuit (n tape K : ℕ)
    (C : ∀ i : Fin K, NativeSourceTapeStage (nativeSourceWidth n (i.val+1)+tape)) :
    (nativeSourceTapeStages n tape K C).flatMap Prod.fst = nativeSourceTapeCircuit n tape K (fun i => (C i).1) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [nativeSourceTapeStages,nativeSourceTapeCircuit,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,flatten_placedSourceTapeStages,ih]

private def placedSourceTapeGuard {m : ℕ} (s : NativeSourceTapeStage m) (x : Qubits m) : Bool :=
  s.2.all (fun p => x p.1 == p.2)

/-- The joint final source guard selects exactly the chronological
sequence of individual postselections. A later subcircuit may use the
earlier recorded bits as controls while the first reply is challenged. -/
theorem nativeSourceTapeCircuit_deferred (n tape K : ℕ)
    (C : ∀ i : Fin K, NativeSourceTapeStage (nativeSourceWidth n (i.val+1)+tape))
    (ψ : QState (nativeSourceWidth n K+tape)) :
    let stages := nativeSourceTapeStages n tape K C
    (stages.Pairwise fun a b => ∀ p ∈ a.2, ∀ l ∈ b.1, ∀ g ∈ l, historyMixingWire g ≠ some p.1) →
    markedHistoryFiber (fun x => stages.all (fun s => placedSourceTapeGuard s x)) true
      (runLayered (nativeSourceTapeCircuit n tape K (fun i => (C i).1)) ψ) =
      stages.foldl (fun χ s => markedHistoryFiber (placedSourceTapeGuard s) true (runLayered s.1 χ)) ψ := by
  intro stages hProtected
  let H := stages.map (fun s => (s.1,placedSourceTapeGuard s))
  have hGuards : H.Pairwise fun a b => ∀ l ∈ b.1, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x c, a.2 (Function.update x j c) = a.2 x := by
    rw [List.pairwise_map]
    apply hProtected.imp
    intro a b hab l hl g hg j hj x c
    unfold placedSourceTapeGuard
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have hEntry (p : Fin (nativeSourceWidth n K+tape) × Bool) (hp : p ∈ a.2) :
        (Function.update x j c p.1 == p.2) = (x p.1 == p.2) := by
      have hOff : p.1 ≠ j := by
        intro he
        exact hab p hp l hl g hg (he.symm ▸ hj)
      rw [Function.update_of_ne hOff]
    exact ⟨fun h p hp => hEntry p hp ▸ h p hp,fun h p hp => (hEntry p hp).symm ▸ h p hp⟩
  have h := sourceGuardedStages_deferred H hGuards ψ
  simpa only [H,List.all_map,List.foldl_map,List.flatMap_map,Function.comp_def,nativeSourceTapeStages_circuit,stages] using h

end QSampVerif.HNTest.NativeLabel
