import Theorems.Lem_QSampVerif_PreparationBlockProducts
import Theorems.Lem_QSampVerif_RoundEffects

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity TrapCopy MBQCPadWord
open scoped Classical

noncomputable section

def dataWire (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (7^v) ↪ Fin (k.physicalWires v) := (Fin.castLEEmb (by omega)).trans (k.physicalBlock v j)

theorem logicalInput_dataWire (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    k.logicalInput v j = k.dataWire v j (Steane.encoderInput v) := rfl

theorem physicalBlock_eq {k : PreparationTreeKind} {v : ℕ} {j l : Fin k.logicalWires} {i t : Fin (3*7^v)}
    (h : k.physicalBlock v j i = k.physicalBlock v l t) : j = l ∧ i = t := by
  have hVal := congrArg (fun q : Fin (k.physicalWires v) => q.val) h
  have hPair : (j,i) = (l,t) := finProdFinEquiv.injective (Fin.ext hVal)
  exact ⟨congrArg Prod.fst hPair,congrArg Prod.snd hPair⟩

theorem dataWire_eq {k : PreparationTreeKind} {v : ℕ} {j l : Fin k.logicalWires} {i t : Fin (7^v)}
    (h : k.dataWire v j i = k.dataWire v l t) : j = l ∧ i = t := by
  have hBlock := physicalBlock_eq h
  exact ⟨hBlock.1,Fin.ext (congrArg (fun q : Fin (3*7^v) => q.val) hBlock.2)⟩

theorem dataWire_mem_resetWires (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) (i : Fin (7^v)) :
    k.dataWire v j i ∈ k.resetWires v := by
  let t : Fin (2*7^v) := ⟨i.val,i.isLt.trans_le (by omega)⟩
  unfold resetWires
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_ofFn.mpr ⟨t,rfl⟩⟩

def inputKet (k : PreparationTreeKind) (v : ℕ) (i : Fin (k.physicalWires v)) : Bool → ℂ :=
  if i ∈ k.resetWires v then Pi.single false 1 else equatorialState 0

def dataSupport (k : PreparationTreeKind) (v : ℕ) : Set (Fin (k.physicalWires v)) :=
  {i | ∃ j t, k.dataWire v j t = i}

def trapAndControl (k : PreparationTreeKind) (v : ℕ) : QState (k.physicalWires v) :=
  fun x => ∏ i : {w // w ∉ k.dataSupport v}, k.inputKet v i.val (x i.val)

private theorem trapAndControl_replace (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires)
    (x : Qubits (k.physicalWires v)) (y : Qubits (7^v)) :
    k.trapAndControl v (Steane.replaceBits (k.dataWire v j) x y) = k.trapAndControl v x :=
  Finset.prod_congr rfl (fun i _ => by
    rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨t,ht⟩ => i.property ⟨j,t,ht⟩)])

private def inputBasis (v : ℕ) (b : Bool) : QState (7^v) :=
  fun x => if x = Function.update (fun _ => false) (Steane.encoderInput v) b then 1 else 0

private theorem basisDataFactor (k : PreparationTreeKind) (v : ℕ) (x : Qubits (k.physicalWires v))
    (b : Qubits k.logicalWires) :
    blockProduct (k.dataWire v) (fun j => inputBasis v (b j)) (k.trapAndControl v) x =
      if b = x ∘ k.logicalInput v then
        ∏ w : {w // w ∉ Set.range (k.logicalInput v)}, k.inputKet v w.val (x w.val) else 0 := by
  let pos := Steane.encoderInput v
  let logical := k.logicalInput v
  let outsideData : Finset (Fin (k.physicalWires v)) := Finset.univ.filter (· ∉ k.dataSupport v)
  let outsideLogical : Finset (Fin (k.physicalWires v)) := Finset.univ.filter (· ∉ Set.range logical)
  have hSubset : outsideData ⊆ outsideLogical := by
    intro w hw
    simp only [outsideData,outsideLogical,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
    rintro ⟨j,rfl⟩
    exact hw ⟨j,pos,rfl⟩
  have hOutside (j : Fin k.logicalWires) (t : Fin (7^v)) (ht : t ≠ pos) :
      k.dataWire v j t ∉ Set.range logical := by
    rintro ⟨l,hl⟩
    exact ht (dataWire_eq hl.symm).2
  by_cases hZeros : ∀ j t, t ≠ pos → x (k.dataWire v j t) = false
  · have hCheck (j : Fin k.logicalWires) :
        x ∘ k.dataWire v j = Function.update (fun _ => false) pos (b j) ↔ (x ∘ logical) j = b j := by
      constructor
      · intro h
        simpa only [Function.comp_apply,Function.update_self,logicalInput_dataWire,logical,pos] using congrFun h pos
      · intro h
        funext t
        by_cases ht : t = pos
        · subst t
          simpa only [Function.comp_apply,Function.update_self,logicalInput_dataWire,logical,pos] using h
        · rw [Function.update_of_ne ht]
          exact hZeros j t ht
    have hTraps : k.trapAndControl v x =
        ∏ w : {w // w ∉ Set.range logical}, k.inputKet v w.val (x w.val) := by
      unfold trapAndControl
      rw [← Finset.prod_subtype (p := fun w => w ∉ k.dataSupport v) outsideData (by simp [outsideData]) (fun w => k.inputKet v w (x w)),
        ← Finset.prod_subtype (p := fun w => w ∉ Set.range logical) outsideLogical (by simp [outsideLogical]) (fun w => k.inputKet v w (x w))]
      apply Finset.prod_subset hSubset
      intro w hw hData
      have hwLogic : w ∉ Set.range logical := by simpa [outsideLogical] using hw
      have hwData : w ∈ k.dataSupport v := by simpa [outsideData] using hData
      obtain ⟨j,t,rfl⟩ := hwData
      have ht : t ≠ pos := fun h => hwLogic ⟨j,by subst t; rfl⟩
      rw [inputKet,if_pos (k.dataWire_mem_resetWires v j t),hZeros j t ht,Pi.single_eq_same]
    change (∏ j, if x ∘ k.dataWire v j = Function.update (fun _ => false) pos (b j) then (1 : ℂ) else 0) *
      k.trapAndControl v x = if b = x ∘ logical then _ else _
    simp only [hCheck,hTraps]
    by_cases h : b = x ∘ logical
    · subst b
      simp
      rfl
    · obtain ⟨j,hj⟩ : ∃ j, (x ∘ logical) j ≠ b j := by
        simpa only [funext_iff,not_forall,ne_comm] using h
      simp only [if_neg h]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj),zero_mul]
  · push Not at hZeros
    obtain ⟨j,t,ht,hx⟩ := hZeros
    have hInput : x ∘ k.dataWire v j ≠ Function.update (fun _ => false) pos (b j) := by
      intro h
      exact hx ((congrFun h t).trans (Function.update_of_ne ht _ _))
    have hProd : (∏ j, inputBasis v (b j) (x ∘ k.dataWire v j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hInput)
    have hOutsideProd : (∏ w : {w // w ∉ Set.range logical}, k.inputKet v w.val (x w.val)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨k.dataWire v j t,hOutside j t ht⟩ : {w // w ∉ Set.range logical}))
      change k.inputKet v (k.dataWire v j t) (x (k.dataWire v j t)) = 0
      rw [inputKet,if_pos (k.dataWire_mem_resetWires v j t),Pi.single_eq_of_ne hx]
    unfold blockProduct
    rw [hProd,zero_mul]
    split_ifs
    · exact hOutsideProd.symm
    · rfl

private theorem run_dataEncoding_basis (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (b : Qubits k.logicalWires) :
    runLayer (k.dataEncoding v) (blockProduct (k.dataWire v) (fun j => inputBasis v (b j)) (k.trapAndControl v)) =
      blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v) := by
  have hDisjoint (i j : Fin k.logicalWires) (h : i ≠ j) : Disjoint (Set.range (k.dataWire v j)) (Set.range (k.dataWire v i)) := by
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨a,ha⟩ ⟨b,hb⟩
    exact h (dataWire_eq (hb.trans ha.symm)).1
  have hWord : k.dataEncoding v = (List.finRange k.logicalWires).flatMap
      (fun j => (Steane.embedCircuit (k.dataWire v j) (Steane.encoder v)).flatten) := by
    unfold dataEncoding
    rw [List.ofFn_eq_map,List.flatMap_def]
    rfl
  have hEncode (s : Bool) : runLayered (Steane.encoder v) (inputBasis v s) = (CSS.logicalState v s).ofLp :=
    congrArg WithLp.ofLp (Steane.encoder_correct v hv s)
  rw [hWord,runLayer_blockProduct _ _ _ hDisjoint (k.trapAndControl_replace v) _ (List.nodup_finRange _)]
  simp only [List.mem_finRange,if_true,hEncode]

/-- The physical encoders prepare the joint Steane-encoded logical state,
including its coherent cross-block amplitudes and the untouched traps. -/
theorem run_dataEncoding (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (ψ : QState k.logicalWires) :
    runLayer (k.dataEncoding v) (fun x => ψ (x ∘ k.logicalInput v) *
      ∏ w : {w // w ∉ Set.range (k.logicalInput v)}, k.inputKet v w.val (x w.val)) =
      ∑ b, ψ b • blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v) := by
  let basis (b : Qubits k.logicalWires) := blockProduct (k.dataWire v) (fun j => inputBasis v (b j)) (k.trapAndControl v)
  have hExpansion : (fun x => ψ (x ∘ k.logicalInput v) *
      ∏ w : {w // w ∉ Set.range (k.logicalInput v)}, k.inputKet v w.val (x w.val)) = ∑ b, ψ b • basis b := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisDataFactor,basis]
    rw [Finset.sum_eq_single (x ∘ k.logicalInput v)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb,mul_zero]
    · simp
  rw [hExpansion]
  change runLayered [k.dataEncoding v] _ = _
  rw [← nativeCircuitLinear_apply,map_sum]
  exact Finset.sum_congr rfl (fun b _ => by
    rw [map_smul,nativeCircuitLinear_apply]
    exact congrArg (ψ b • ·) (k.run_dataEncoding_basis v hv b))

/-- The unpermuted encoded bank comes from the actual reset, logical
resource preparation and data encoding prefix of the selected copy. -/
theorem run_preparationEncoding (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v) (order : Bool) :
    runLayer (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++ k.dataEncoding v)
      (MBQCRecordedCopy.plusRows (k.physicalWires v)) =
      ∑ b, runLayer (k.logicalWord order) (zeroState k.logicalWires) b •
        blockProduct (k.dataWire v) (fun j => (CSS.logicalState v (b j)).ofLp) (k.trapAndControl v) := by
  rw [show runLayer (_ ++ k.dataEncoding v) _ = runLayer (k.dataEncoding v) (runLayer
    (k.inputReset v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)))
      (MBQCRecordedCopy.plusRows (k.physicalWires v))) from List.foldl_append ..]
  rw [funext (k.run_logicalPreparation v order)]
  exact k.run_dataEncoding v hv _

end

end QSampVerif.PreparationTreeKind
