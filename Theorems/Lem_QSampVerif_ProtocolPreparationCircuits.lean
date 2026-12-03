import Theorems.Lem_QSampVerif_ProtocolPreparationJobs
import Theorems.Lem_QSampVerif_BrickworkPermutationSlots
import Theorems.Lem_QSampVerif_GadgetWholePair
import Definitions.QSampVerif_SteaneCompiler

set_option autoImplicit false

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity Distillation

private def boolIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def pairIndex {A B : Type} {m n : ℕ} (e : A ≃ Fin m) (f : B ≃ Fin n) :
    A × B ≃ Fin (m*n) := (e.prodCongr f).trans finProdFinEquiv

private def cnotGadgetSlots : GadgetSlot 2 ≃ Fin 16 :=
  pairIndex boolIndex (pairIndex boolIndex (pairIndex boolIndex (Equiv.refl (Fin 2))))

/-- Keep the gadget's member, layer, track, and endpoint order when placing
its logical wires. -/
def cnotGadgetEndpoints : GadgetEndpoint 2 ≃ Fin (16*2) :=
  pairIndex cnotGadgetSlots (Equiv.refl (Fin 2))

/-- Slot order used by the fixed logical preparation circuit. -/
def cnotGadgetSlotOrder : Fin 16 ≃ GadgetSlot 2 := cnotGadgetSlots.symm

def cnotGadgetPairWire (order : Bool) (s : GadgetSlot 2) : Fin 2 ↪ Fin (16*2) :=
  (⟨fun i => (s,i),fun _ _ h => congrArg Prod.snd h⟩ : Fin 2 ↪ GadgetEndpoint 2).trans
    ((gadgetEndpointLayout order).trans cnotGadgetEndpoints).toEmbedding

private def cnotGadgetSeedWord (order : Bool) : List (Instr (16*2)) :=
  (List.ofFn fun i : Fin 16 =>
    let s := cnotGadgetSlots.symm i
    let e := (gadgetEndpointLayout order).trans cnotGadgetEndpoints
    let a := e (s,0)
    let b := e (s,1)
    let h : a ≠ b := by
      intro he
      have hBit := congrArg Prod.snd (e.injective he)
      exact (by decide : (0 : Fin 2) ≠ 1) hBit
    [Instr.h a,Instr.cnot a b h]).flatten

private theorem cnotGadgetSeedWord_length (order : Bool) : (cnotGadgetSeedWord order).length = 32 := by
  cases order <;> rfl

/-- The logical preparation starts on computational zeros. CNOT gadget
leaves are prepared in their bare order and decorated after distillation.
CCZ leaves use the injection convention of Section 10. -/
def logicalWord : (k : PreparationTreeKind) → Bool → List (Instr k.logicalWires)
  | .zero,_ => []
  | .plus,_ => ([.h 0] : List (Instr 1))
  | .hadamard,_ => ([.h 0,.cnot 0 1 (by decide),.h 1] : List (Instr 2))
  | .cnotPair,order => cnotGadgetSeedWord order
  | .ccz,_ => ([.h 0,.h 1,.h 2] ++ nativeCCZWord (n := 3) 0 1 2 (by decide) (by decide) (by decide)) ++ [.h 2]

theorem logicalWord_cnotPair (order : Bool) :
    PreparationTreeKind.cnotPair.logicalWord order = (List.finRange 16).flatMap fun i =>
      (Steane.embedCircuit (cnotGadgetPairWire order (cnotGadgetSlotOrder i))
        [[Instr.h 0,Instr.cnot 0 1 (by decide)]]).flatten := by
  change (List.ofFn _).flatten = _
  rw [List.ofFn_eq_map,List.flatMap_def]
  rfl

def logicalWordSize : PreparationTreeKind → ℕ
  | .zero => 0
  | .plus => 1
  | .hadamard => 3
  | .cnotPair => 32
  | .ccz => 39

theorem logicalWord_length (k : PreparationTreeKind) (order : Bool) :
    (k.logicalWord order).length = k.logicalWordSize := by
  cases k
  · rfl
  · rfl
  · rfl
  · exact cnotGadgetSeedWord_length order
  · change (([Instr.h 0,Instr.h 1,Instr.h 2] ++ nativeCCZWord (n := 3) 0 1 2
        (by decide) (by decide) (by decide)) ++ [Instr.h 2]).length = 39
    rw [List.length_append,List.length_append,nativeCCZWord_length]
    rfl

/-- One common spare wire stays in the plus state between neighboring
controlled permuters. The following two spare rows belong to brickwork. -/
def physicalWires (k : PreparationTreeKind) (v : ℕ) : ℕ := k.logicalWires*(3*7^v)+1

def physicalBlock (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (3*7^v) ↪ Fin (k.physicalWires v) :=
  (⟨fun i => finProdFinEquiv (j,i),fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩ :
    Fin (3*7^v) ↪ Fin (k.logicalWires*(3*7^v))).trans (Fin.castLEEmb (by simp [physicalWires]))

private def firstPart (v : ℕ) : Fin (7^v) ↪ Fin (3*7^v) :=
  Fin.castLEEmb (by omega)

private def initialPart (v : ℕ) : Fin (2*7^v) ↪ Fin (3*7^v) :=
  Fin.castLEEmb (by omega)

def logicalInput (k : PreparationTreeKind) (v : ℕ) : Fin k.logicalWires ↪ Fin (k.physicalWires v) where
  toFun j := k.physicalBlock v j (firstPart v (Steane.encoderInput v))
  inj' := by
    intro i j h
    have hRows := congrArg (fun a : Fin (k.physicalWires v) => a.val) h
    change (finProdFinEquiv (i,firstPart v (Steane.encoderInput v))).val =
      (finProdFinEquiv (j,firstPart v (Steane.encoderInput v))).val at hRows
    exact congrArg Prod.fst (finProdFinEquiv.injective (Fin.ext hRows))

/-- Embed a resource block together with the common last control wire. -/
def blockWithControl (k : PreparationTreeKind) (v : ℕ) (j : Fin k.logicalWires) :
    Fin (3*7^v+1) ↪ Fin (k.physicalWires v) where
  toFun i := if h : i.val < 3*7^v then k.physicalBlock v j ⟨i.val,h⟩ else (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))
  inj' := by
    intro a b h
    have ha := a.isLt
    have hb := b.isLt
    change (if ha : a.val < 3*7^v then k.physicalBlock v j ⟨a.val,ha⟩ else (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))) =
      (if hb : b.val < 3*7^v then k.physicalBlock v j ⟨b.val,hb⟩ else (⟨k.logicalWires*(3*7^v),by simp [physicalWires]⟩ : Fin (k.physicalWires v))) at h
    have hBound (i : Fin (3*7^v)) : (k.physicalBlock v j i).val < k.logicalWires*(3*7^v) :=
      (finProdFinEquiv (j,i)).isLt
    by_cases hA : a.val < 3*7^v <;> by_cases hB : b.val < 3*7^v
    · rw [dif_pos hA,dif_pos hB] at h
      exact Fin.ext (congrArg (fun i : Fin (3*7^v) => i.val) ((k.physicalBlock v j).injective h))
    · rw [dif_pos hA,dif_neg hB] at h
      have hLt := hBound ⟨a.val,hA⟩
      rw [h] at hLt
      exact (Nat.lt_irrefl _ hLt).elim
    · rw [dif_neg hA,dif_pos hB] at h
      have hLt := hBound ⟨b.val,hB⟩
      rw [← h] at hLt
      exact (Nat.lt_irrefl _ hLt).elim
    · exact Fin.ext (by omega)

/-- Change the data and zero-trap inputs from plus states to zeros. -/
def inputReset (k : PreparationTreeKind) (v : ℕ) : List (Instr (k.physicalWires v)) :=
  (List.ofFn fun j : Fin k.logicalWires =>
    List.ofFn fun i : Fin (2*7^v) => Instr.h (k.physicalBlock v j (initialPart v i))).flatten

/-- Apply the concatenated code encoder to the data part of every block. -/
def dataEncoding (k : PreparationTreeKind) (v : ℕ) : List (Instr (k.physicalWires v)) :=
  (List.ofFn fun j : Fin k.logicalWires =>
    (Steane.embedCircuit ((firstPart v).trans (k.physicalBlock v j)) (Steane.encoder v)).flatten).flatten

/-- The copies of the same private permutation network on every resource block. -/
def privatePermutation (k : PreparationTreeKind) (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) : List (Option (Instr (k.physicalWires v))) :=
  (List.ofFn fun j : Fin k.logicalWires =>
    (fixedSecretPermutationSlots π).map (Option.map (Steane.embedInstr (blockWithControl k v j)))).flatten

/-- The complete real preparation word. Every wire starts in the plus state.
The same within-block permutation is embedded in every logical block. -/
def preparationSlots (k : PreparationTreeKind) (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) : List (Option (Instr (k.physicalWires v))) :=
  (inputReset k v ++ (k.logicalWord order).map (Steane.embedInstr (k.logicalInput v)) ++
    dataEncoding k v).map some ++ privatePermutation k v π

private theorem flatten_ofFn_length {A : Type*} {n : ℕ} (f : Fin n → List A) (w : ℕ)
    (h : ∀ i, (f i).length = w) : (List.ofFn f).flatten.length = n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih (fun i => f i.succ) (fun i => h i.succ)]
    rw [Nat.succ_mul,Nat.add_comm]

theorem fixedAdjacentPositions_count (n : ℕ) : (fixedAdjacentPositions n).length = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fixedAdjacentPositions,List.length_append,List.length_map,List.length_range,ih,
      Nat.choose_succ_succ,Nat.choose_one_right]
    exact Nat.add_comm ..

def preparationSlotCount (k : PreparationTreeKind) (v : ℕ) : ℕ :=
  k.logicalWires*(2*7^v) + k.logicalWordSize + k.logicalWires*(3*(7^v-1)) +
    k.logicalWires*((3*7^v).choose 2*49)

theorem preparationSlots_length (k : PreparationTreeKind) (v : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (order : Bool) :
    (k.preparationSlots v π order).length = k.preparationSlotCount v := by
  have hReset : (inputReset k v).length = k.logicalWires*(2*7^v) :=
    flatten_ofFn_length _ _ (by intro i; simp)
  have hEncode : (dataEncoding k v).length = k.logicalWires*(3*(7^v-1)) := by
    apply flatten_ofFn_length
    intro j
    rw [List.length_flatten]
    change numInstr (Steane.embedCircuit _ (Steane.encoder v)) = _
    rw [show numInstr (Steane.embedCircuit ((firstPart v).trans (k.physicalBlock v j)) (Steane.encoder v)) =
      numInstr (Steane.encoder v) by simp [numInstr,Steane.embedCircuit,List.map_map,Function.comp_def]]
    rw [Steane.encoder_numInstr,Steane.encoder_length]
  have hPerm : (privatePermutation k v π).length = k.logicalWires*((3*7^v).choose 2*49) := by
    apply flatten_ofFn_length
    intro j
    rw [List.length_map,fixedSecretPermutationSlots_length,fixedAdjacentPositions_count]
  simp only [preparationSlots,List.length_append,List.length_map,hReset,logicalWord_length,hEncode,hPerm,
    preparationSlotCount]

def dimensions (k : PreparationTreeKind) (v : ℕ) : ℕ × ℕ :=
  (k.physicalWires v+2,8*(k.preparationSlotCount v*brickworkGateSlotStrips (k.physicalWires v))+1)

theorem preparationCopyGeometry (k : PreparationTreeKind) (v : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (order : Bool) (color : Option Bool) :
    let copy := fixedGateSlotCopyPlan (k.preparationSlots v π order) color
    (copy.shape.rows,copy.shape.columns) = k.dimensions v ∧ copy.Valid := by
  exact ⟨by simp only [fixedGateSlotCopyPlan,preparationSlots_length,dimensions], fixedGateSlotCopyPlan_valid (k.preparationSlots v π order) color⟩

end QSampVerif.PreparationTreeKind
