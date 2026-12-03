import Theorems.Lem_QSampVerif_BrickworkRouting
import Theorems.Lem_QSampVerif_RSPTagEffect

set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity

section Routing

variable {I : Type} {n : ℕ} (source output : I ↪ Fin n)
variable (disjoint : ∀ i j, source i ≠ output j)

/-- Move each retained computation qubit to its fixed public output wire
using three native CNOT instructions per selected vertex. -/
def retainedRouteWord (vertices : List I) : List (Instr n) :=
  vertices.flatMap fun i => brickworkSwap (source i) (output i) (disjoint i i)

/-- The physical routing acts as simultaneous transpositions on the chosen
source and output pairs. -/
def retainedRoutePerm : List I → Equiv.Perm (Fin n)
  | [] => 1
  | i :: is => retainedRoutePerm is * Equiv.swap (source i) (output i)

theorem retainedRouteWord_run (vertices : List I) (ψ : QState n) :
    runLayer (retainedRouteWord source output disjoint vertices) ψ =
      permuteCircuitState (retainedRoutePerm source output vertices) ψ := by
  induction vertices generalizing ψ with
  | nil => exact (permuteCircuitState_one ψ).symm
  | cons i is ih =>
    change runLayer (brickworkSwap (source i) (output i) (disjoint i i) ++
      retainedRouteWord source output disjoint is) ψ =
        permuteCircuitState (retainedRoutePerm source output is * Equiv.swap (source i) (output i)) ψ
    rw [show runLayer (_ ++ _) ψ = runLayer (retainedRouteWord source output disjoint is)
      (runLayer (brickworkSwap (source i) (output i) (disjoint i i)) ψ) from List.foldl_append ..,
      brickworkSwap_run, ih, permuteCircuitState_mul]

theorem retainedRoutePerm_off (vertices : List I) (w : Fin n)
    (hSrc : ∀ i ∈ vertices, w ≠ source i) (hOut : ∀ i ∈ vertices, w ≠ output i) :
    retainedRoutePerm source output vertices w = w := by
  induction vertices with
  | nil => rfl
  | cons i is ih =>
    rw [retainedRoutePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hSrc i (by simp)) (hOut i (by simp))]
    exact ih (fun j hj => hSrc j (List.mem_cons_of_mem _ hj)) (fun j hj => hOut j (List.mem_cons_of_mem _ hj))

include disjoint in
theorem retainedRoutePerm_source (vertices : List I) (unique : vertices.Nodup) (i : I) (hi : i ∈ vertices) :
    retainedRoutePerm source output vertices (source i) = output i := by
  induction vertices with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [retainedRoutePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      apply retainedRoutePerm_off
      · exact fun k _ h => disjoint k i h.symm
      · exact fun k hk h => hj ((output.injective h) ▸ hk)
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [retainedRoutePerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (fun h => hij (source.injective h)) (disjoint i j)]
      exact ih hjs hi

include disjoint in
theorem retainedRoutePerm_output (vertices : List I) (unique : vertices.Nodup) (i : I) (hi : i ∈ vertices) :
    retainedRoutePerm source output vertices (output i) = source i := by
  induction vertices with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [retainedRoutePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      apply retainedRoutePerm_off
      · exact fun k hk h => hj ((source.injective h) ▸ hk)
      · exact fun k _ => disjoint i k
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [retainedRoutePerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (disjoint j i).symm (fun h => hij (output.injective h))]
      exact ih hjs hi

/-- Appending the retained computation routing preserves the entire raw
readout law on any report wires that avoid both ends of every swap. -/
theorem retainedRouteWord_report_mass (vertices : List I) (readout : List (Fin n)) (event : Str → Bool)
    (hSrc : ∀ w ∈ readout, ∀ i ∈ vertices, w ≠ source i)
    (hOut : ∀ w ∈ readout, ∀ i ∈ vertices, w ≠ output i)
    (ψ : QState n) :
    (∑ a : Qubits readout.length, if event (List.ofFn a) then
      bornWeight (project readout a (runLayer (retainedRouteWord source output disjoint vertices) ψ)) else 0) =
      ∑ a : Qubits readout.length, if event (List.ofFn a) then bornWeight (project readout a ψ) else 0 := by
  rw [project_summed_reports, project_summed_reports, retainedRouteWord_run]
  let perm := retainedRoutePerm source output vertices
  let e : Qubits n ≃ Qubits n := Equiv.arrowCongr perm.symm (Equiv.refl Bool)
  have hReport (x : Qubits n) : readout.map (e x) = readout.map x := by
    apply List.map_congr_left
    intro w hw
    change x (perm w) = x w
    rw [retainedRoutePerm_off source output vertices w (hSrc w hw) (hOut w hw)]
  calc
    _ = ∑ x : Qubits n, if event (readout.map (e x)) then ‖ψ (e x)‖ ^ 2 else 0 := by
      simp only [hReport]
      rfl
    _ = _ := e.sum_comp (fun x => if event (readout.map x) then ‖ψ x‖ ^ 2 else 0)

end Routing

section TagRound

variable {r : ℕ} [NeZero r] {N n : ℕ}

/-- Only coordinate zero of each kept bank is routed. The other eight
coordinates remain the two endpoints of their original Bell tests. -/
def rspRetainedComputationPorts (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N) :
    RSPTagVertex r ↪ Fin n where
  toFun v := bank (keep v, 0)
  inj' _ _ h := keep.injective (congrArg Prod.fst (bank.injective h))

def rspChronologicalVertices (r : ℕ) [NeZero r] : List (RSPTagVertex r) :=
  (List.finRange (r * r)).map (rspTagVertexOrder r).symm

theorem rspChronologicalVertices_nodup (r : ℕ) [NeZero r] : (rspChronologicalVertices r).Nodup :=
  (List.nodup_finRange _).map (rspTagVertexOrder r).symm.injective

/-- Measure native Bell tags and place the surviving computation qubits
into their fixed public vertex register. The reported words are just the
original tag words. -/
def rspTagRoutedStep (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v) : RoundStep n :=
  let tag := rspTagNativeStep r (rspTagIncidenceWire r bank keep)
  let source := rspRetainedComputationPorts bank keep
  let route := retainedRouteWord source output (fun i j => hOutput (keep i, 0) j) (rspChronologicalVertices r)
  ⟨tag.inW, tag.circ ++ singletonLayers [route], tag.outW⟩

/-- The whole routed step has the same physical report distribution as the
original tag round, for every incoming state. -/
theorem rspTagRoutedStep_effect (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v)
    (message : Str) (event : Str → Bool) (ψ : QState n) :
    (IndependentEnsembleHybrid.quad (nativeRoundEffect (rspTagRoutedStep bank keep output hOutput) message event) ψ).re =
      (IndependentEnsembleHybrid.quad
        (nativeRoundEffect (rspTagNativeStep r (rspTagIncidenceWire r bank keep)) message event) ψ).re := by
  let tag := rspTagNativeStep r (rspTagIncidenceWire r bank keep)
  let source := rspRetainedComputationPorts bank keep
  let vertices := rspChronologicalVertices r
  have hSrc (w : Fin n) (hw : w ∈ tag.outW) (v : RSPTagVertex r) (_ : v ∈ vertices) : w ≠ source v := by
    change w ∈ List.ofFn ((rspTagIncidenceWire r bank keep) ∘ (rspTagReportOrder r).symm) at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    let p := rspTagPort r ((rspTagReportOrder r).symm i)
    intro h
    have he : bank (keep p.1, p.2.succ) = bank (keep v, 0) := h
    exact Fin.succ_ne_zero _ (congrArg Prod.snd (bank.injective he))
  have hOut (w : Fin n) (hw : w ∈ tag.outW) (v : RSPTagVertex r) (_ : v ∈ vertices) : w ≠ output v := by
    change w ∈ List.ofFn ((rspTagIncidenceWire r bank keep) ∘ (rspTagReportOrder r).symm) at hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    let p := rspTagPort r ((rspTagReportOrder r).symm i)
    exact hOutput (keep p.1, p.2.succ) v
  let ζ := runLayered tag.circ (loadX tag.inW (padEnc message) ψ)
  let route := retainedRouteWord source output (fun i j => hOutput (keep i, 0) j) vertices
  have hRun : runLayered (rspTagRoutedStep bank keep output hOutput).circ
      (loadX (rspTagRoutedStep bank keep output hOutput).inW (padEnc message) ψ) = runLayer route ζ := by
    change runLayered (tag.circ ++ singletonLayers [route]) (loadX tag.inW (padEnc message) ψ) = _
    rw [show runLayered (tag.circ ++ singletonLayers [route]) (loadX tag.inW (padEnc message) ψ) =
      runLayered (singletonLayers [route]) ζ from List.foldl_append .., singletonLayers_run]
    simp [runLayered, ζ]
  rw [nativeRoundEffect_evaluate, nativeRoundEffect_evaluate, hRun]
  exact retainedRouteWord_report_mass source output _ vertices tag.outW event hSrc hOut ζ

/-- The final amplitudes are the Bell output with precisely the retained
computation coordinates placed at their corresponding output vertices. -/
theorem rspTagRoutedStep_run (bank : (Fin N × Fin 9) ↪ Fin n) (keep : RSPTagVertex r ↪ Fin N)
    (output : RSPTagVertex r ↪ Fin n) (hOutput : ∀ p v, bank p ≠ output v) (ψ : QState n) :
    let source := rspRetainedComputationPorts bank keep
    let vertices := rspChronologicalVertices r
    let perm := retainedRoutePerm source output vertices
    runLayered (rspTagRoutedStep bank keep output hOutput).circ ψ =
        permuteCircuitState perm (runLayered (rspTagNativeStep r (rspTagIncidenceWire r bank keep)).circ ψ) ∧
      (∀ v, perm (source v) = output v) ∧ (∀ v, perm (output v) = source v) := by
  let tag := rspTagNativeStep r (rspTagIncidenceWire r bank keep)
  let source := rspRetainedComputationPorts bank keep
  let vertices := rspChronologicalVertices r
  let apart (i j : RSPTagVertex r) : source i ≠ output j := hOutput (keep i, 0) j
  let route := retainedRouteWord source output apart vertices
  let perm := retainedRoutePerm source output vertices
  let ζ := runLayered tag.circ ψ
  have hVertex (v : RSPTagVertex r) : v ∈ vertices :=
    List.mem_map.mpr ⟨rspTagVertexOrder r v, List.mem_finRange _, (rspTagVertexOrder r).symm_apply_apply v⟩
  have hRun : runLayered (rspTagRoutedStep bank keep output hOutput).circ ψ = runLayer route ζ := by
    change runLayered (tag.circ ++ singletonLayers [route]) ψ = _
    rw [show runLayered (tag.circ ++ singletonLayers [route]) ψ =
      runLayered (singletonLayers [route]) ζ from List.foldl_append .., singletonLayers_run]
    simp [runLayered, ζ]
  exact ⟨hRun.trans (retainedRouteWord_run source output apart vertices ζ),
    fun v => retainedRoutePerm_source source output apart vertices (rspChronologicalVertices_nodup r) v (hVertex v),
    fun v => retainedRoutePerm_output source output apart vertices (rspChronologicalVertices_nodup r) v (hVertex v)⟩

end TagRound

end QSampVerif.HNTest.NativeMeasurement
