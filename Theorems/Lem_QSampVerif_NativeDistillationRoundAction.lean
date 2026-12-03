import Theorems.Lem_QSampVerif_NativeDistillationRound
import Theorems.Lem_QSampVerif_MBQCByRowMatrix

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer
open scoped Classical Matrix

noncomputable section

/-- The literal CNOT pullback of one aligned four-copy coordinate. -/
def distillationColumnBasis (reverse : Bool) (x : Qubits 4) : Qubits 4 :=
  if reverse then backwardReverseControls x else backward x

private def placedColumnBasis {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) (x : Qubits ambient) : Qubits ambient :=
  Steane.replaceBits (fourCopyColumn place i) x (distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i))

private theorem placedColumnBasis_on {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) (x : Qubits ambient) (j : Fin 4) :
    placedColumnBasis pattern place i x (place (j,i)) =
      distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i) j :=
  Steane.replaceBits_inside (fourCopyColumn place i) x _ j

private theorem placedColumnBasis_off {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin n) (x : Qubits ambient) (j : Fin ambient)
    (h : j ∉ Set.range (fourCopyColumn place i)) : placedColumnBasis pattern place i x j = x j :=
  Steane.replaceBits_outside (fourCopyColumn place i) x _ j h

/-- Pull back all aligned columns of the native distillation word. -/
def distillationNodeBasis {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) : Qubits ambient :=
  (List.finRange n).foldr (placedColumnBasis pattern place) x

/-- Every physical column follows its specified ordinary or reversed
three-CNOT word. The other columns leave both its copy labels and wire
ordering intact. -/
theorem distillationNodeBasis_at {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (x : Qubits ambient) (j : Fin 4) (i : Fin n) :
    distillationNodeBasis pattern place x (place (j,i)) =
      distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i) j := by
  have hFold (order : List (Fin n)) (hDistinct : order.Nodup) (j : Fin 4) :
      order.foldr (placedColumnBasis pattern place) x (place (j,i)) =
        if i ∈ order then distillationColumnBasis (pattern i) (x ∘ fourCopyColumn place i) j else x (place (j,i)) := by
    induction order generalizing j with
    | nil => simp
    | cons t rest ih =>
      obtain ⟨hFresh,hRest⟩ := List.nodup_cons.mp hDistinct
      rw [List.foldr_cons]
      by_cases he : t = i
      · subst t
        rw [placedColumnBasis_on]
        have hCol : rest.foldr (placedColumnBasis pattern place) x ∘ fourCopyColumn place i =
            x ∘ fourCopyColumn place i := by
          funext u
          change rest.foldr (placedColumnBasis pattern place) x (place (u,i)) = x (place (u,i))
          rw [ih hRest u,if_neg hFresh]
        rw [hCol]
        simp
      · have hOff : place (j,i) ∉ Set.range (fourCopyColumn place t) := by
          rintro ⟨u,hu⟩
          exact he (congrArg Prod.snd (place.injective hu))
        rw [placedColumnBasis_off _ _ _ _ _ hOff,ih hRest]
        simp [Ne.symm he]
  simpa only [distillationNodeBasis,List.mem_finRange,if_true] using hFold _ (List.nodup_finRange n) j

theorem distillationNodeBasis_outside {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (x : Qubits ambient) (i : Fin ambient) (hi : i ∉ Set.range place) :
    distillationNodeBasis pattern place x i = x i := by
  unfold distillationNodeBasis
  induction List.finRange n with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldr_cons,placedColumnBasis_off,ih]
    rintro ⟨k,hk⟩
    exact hi ⟨(k,j),hk⟩

private def columnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (i : Fin n) : List (Instr ambient) :=
  (if pattern i then reverseControlsWord else word).map (Steane.embedInstr (fourCopyColumn place i))

private theorem run_columnWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (i : Fin n) (ψ : QState ambient) (x : Qubits ambient) :
    runLayer (columnWord pattern place i) ψ x = ψ (placedColumnBasis pattern place i x) := by
  let e := fourCopyColumn place i
  let w := if pattern i then reverseControlsWord else word
  change runLayered (Steane.embedCircuit e [w]) ψ x = _
  rw [Steane.runEmbedded_apply]
  change runLayer w (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e) = _
  cases h : pattern i with
  | false =>
    simpa [w,h,placedColumnBasis,distillationColumnBasis,e] using
      run_word_apply (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e)
  | true =>
    simpa [w,h,placedColumnBasis,distillationColumnBasis,e] using
      run_reverseControlsWord_apply (fun y => ψ (Steane.replaceBits e x y)) (x ∘ e)

private theorem run_columnWords {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (order : List (Fin n)) (ψ : QState ambient) (x : Qubits ambient) :
    runLayer (order.flatMap (columnWord pattern place)) ψ x =
      ψ (order.foldr (placedColumnBasis pattern place) x) := by
  induction order generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons]
    change ((columnWord pattern place i ++ rest.flatMap (columnWord pattern place)).foldl _ ψ) x = _
    rw [List.foldl_append]
    exact (ih (runLayer (columnWord pattern place i) ψ)).trans (run_columnWord pattern place i ψ _)

/-- Hadamards on the marked measured coordinates and identity elsewhere.
The matrix is indexed by the actual ambient wires and retains arbitrary
spectator entanglement. -/
def distillationReadMatrix {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (j : Fin ambient) : Matrix Bool Bool ℂ :=
  if ∃ i, fourCopyReadout place i = j ∧ measuredPattern pattern i = true then hMat else 1

theorem distillationReadMatrix_at {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (i : Fin (3*n)) :
    distillationReadMatrix pattern place (fourCopyReadout place i) = if measuredPattern pattern i then hMat else 1 := by
  unfold distillationReadMatrix
  have h : (∃ j, fourCopyReadout place j = fourCopyReadout place i ∧ measuredPattern pattern j = true) ↔
      measuredPattern pattern i = true :=
    ⟨fun ⟨j,hj,h⟩ => (fourCopyReadout place).injective hj ▸ h, fun h => ⟨i,rfl,h⟩⟩
  exact if_congr h rfl rfl

private def readWord {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (i : Fin (3*n)) : List (Instr ambient) :=
  if measuredPattern pattern i then [.h (fourCopyReadout place i)] else []

private theorem run_readWords {n ambient : ℕ} (pattern : Fin n → Bool) (place : Fin 4 × Fin n ↪ Fin ambient)
    (order : List (Fin (3*n))) (ψ : QState ambient) :
    runLayer (order.flatMap (readWord pattern place)) ψ =
      (order.map (fourCopyReadout place)).foldl (fun φ j => apply1 (distillationReadMatrix pattern place j) j φ) ψ := by
  induction order generalizing ψ with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons,List.map_cons,List.foldl_cons]
    change (readWord pattern place i ++ rest.flatMap (readWord pattern place)).foldl _ ψ = _
    rw [List.foldl_append]
    have hOne : runLayer (readWord pattern place i) ψ =
        apply1 (distillationReadMatrix pattern place (fourCopyReadout place i)) (fourCopyReadout place i) ψ := by
      rw [distillationReadMatrix_at]
      cases h : measuredPattern pattern i
      · simp only [readWord,h,Bool.false_eq_true,if_false,runLayer,List.foldl_nil]
        funext x
        simp [apply1,Matrix.one_apply]
      · simp only [readWord,h,if_true,runLayer,List.foldl_cons,List.foldl_nil,Instr.apply]
    change runLayer (rest.flatMap _) (runLayer (readWord pattern place i) ψ) = _
    rw [hOne,ih]

private theorem nativeDistillationRound_flatten {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) :
    (nativeDistillationRound pattern place).circ.flatten =
      (List.finRange n).flatMap (columnWord pattern place) ++
        (List.finRange (3*n)).flatMap (readWord pattern place) := by
  change (singletonLayers ((nativeDistillationJobs pattern place).map CircuitTemplate.instantiated).flatten).flatten = _
  rw [show ∀ c : Layered ambient, (singletonLayers c).flatten = c.flatten from fun c => by
    simpa only [singletonLayers,List.flatMap] using List.flatMap_singleton' c.flatten]
  unfold nativeDistillationJobs
  rw [List.map_append,List.flatten_append,List.flatten_append]
  have hFlat {ι α : Type} (xs : List ι) (f : ι → List (List α)) :
      ((xs.map f).flatten).flatten = xs.flatMap (fun i => (f i).flatten) := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp only [List.map_cons,List.flatten_cons,List.flatten_append,List.flatMap_cons,ih]
  congr 1
  · simp only [List.ofFn_eq_map,List.map_map,Function.comp_def,hFlat]
    apply List.flatMap_congr (fun i _ => ?_)
    change ([(if pattern i then reverseControlsWord else word).map
      (Steane.embedInstr (fourCopyColumn place i))]).flatten = _
    simp [columnWord]
  · simp only [List.ofFn_eq_map,List.map_map,Function.comp_def,hFlat]
    apply List.flatMap_congr (fun i _ => ?_)
    change (Steane.embedCircuit _ (if measuredPattern pattern i then [[.h 0]] else [])).flatten = _
    cases h : measuredPattern pattern i <;> simp only [readWord,h,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- The exact native mixed-basis round on the original ambient state.
First apply the coordinatewise CNOT pullback, then the tensor of the
actual measured-wire basis rotations. -/
theorem nativeDistillationRound_action {n ambient : ℕ} (pattern : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (ψ : QState ambient) :
    runLayered (nativeDistillationRound pattern place).circ ψ =
      rowTensor (distillationReadMatrix pattern place) *ᵥ (fun x => ψ (distillationNodeBasis pattern place x)) := by
  rw [runLayered_eq_runLayer_flatten,nativeDistillationRound_flatten]
  rw [show ∀ a b : List (Instr ambient), runLayer (a ++ b) ψ = runLayer b (runLayer a ψ) from
    fun _ _ => List.foldl_append]
  rw [show runLayer ((List.finRange n).flatMap (columnWord pattern place)) ψ =
    (fun x => ψ (distillationNodeBasis pattern place x)) from funext (run_columnWords pattern place _ ψ)]
  rw [run_readWords,rowSweep_eq_rowTensor _ _ ((List.nodup_finRange _).map (fourCopyReadout place).injective)]
  congr 2
  funext j
  by_cases h : j ∈ (List.finRange (3*n)).map (fourCopyReadout place)
  · rw [if_pos h]
  · rw [if_neg h]
    symm
    unfold distillationReadMatrix
    rw [if_neg]
    rintro ⟨i,hi,_⟩
    exact h (hi ▸ List.mem_map_of_mem (List.mem_finRange i))

end

end QSampVerif.Distillation
