import Theorems.Lem_QSampVerif_BrickworkProgram

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- One even strip followed by one odd strip. Independently programmed
blocks can be concatenated while keeping the public matching sequence. -/
structure BrickworkStripPair (rows : ℕ) where
  even : Fin (brickworkPairs rows 0) → BrickworkTileInstruction
  odd : Fin (brickworkPairs rows 1) → BrickworkTileInstruction

def brickworkRowCast {width rows : ℕ} (h : width = rows) : Qubits rows ≃ Qubits width :=
  Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool)

noncomputable def brickworkReindexStrip {width rows : ℕ} (h : width = rows)
    (M : Matrix (Qubits width) (Qubits width) ℂ) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  M.submatrix (brickworkRowCast h) (brickworkRowCast h)

private theorem reindexStrip_mul {width rows : ℕ} (h : width = rows)
    (A B : Matrix (Qubits width) (Qubits width) ℂ) :
    brickworkReindexStrip h (A * B) = brickworkReindexStrip h A * brickworkReindexStrip h B := by
  exact (Matrix.submatrix_mul_equiv A B _ _ _).symm

private theorem reindexStrip_one {width rows : ℕ} (h : width = rows) :
    brickworkReindexStrip h (1 : Matrix (Qubits width) (Qubits width) ℂ) = 1 :=
  Matrix.submatrix_one_equiv _

noncomputable def brickworkStripOn {rows leading : ℕ} (hLead : leading ≤ rows)
    (g : Fin (brickworkPairs rows leading) → BrickworkTileInstruction) :
    Matrix (Qubits rows) (Qubits rows) ℂ :=
  brickworkReindexStrip (brickworkRowLayout_width rows leading hLead)
    (orderedBrickworkStrip leading (brickworkPairs rows leading) (brickworkTrailing rows leading) g)

private theorem stripOn_idle {rows leading : ℕ} (hLead : leading ≤ rows) :
    brickworkStripOn hLead (fun _ => .identity) = 1 := by
  rw [brickworkStripOn, orderedBrickworkStrip_identity, reindexStrip_one]

/-- The operator on the public alternating matchings. -/
noncomputable def BrickworkStripPair.operator {rows : ℕ} (hr : 2 ≤ rows)
    (s : BrickworkStripPair rows) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  brickworkStripOn (by omega : 1 ≤ rows) s.odd * brickworkStripOn (Nat.zero_le rows) s.even

/-- Locate a gate’s adjacent pair in its public parity matching. -/
def activePair {rows : ℕ} (g : BrickworkPairGate rows) (leading : ℕ)
    (hLeading : g.upper.val % 2 = leading) : Fin (brickworkPairs rows leading) :=
  ⟨(g.upper.val - leading) / 2, by
    have hU := g.upper.isLt
    have hl : leading ≤ 1 := by omega
    unfold brickworkPairs
    omega⟩

theorem activePair_upper {rows : ℕ} (g : BrickworkPairGate rows) (leading : ℕ)
    (hLeading : g.upper.val % 2 = leading) :
    g.upper.val = leading + 2 * (activePair g leading hLeading).val := by
  change g.upper.val = leading + 2 * ((g.upper.val - leading) / 2)
  omega

/-- Place an active tile in the corresponding public strip of a pair. -/
def emitBrickworkTile {rows : ℕ} (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) : BrickworkStripPair rows :=
  if he : g.upper.val % 2 = 0 then
    ⟨brickworkPlacedInstruction (activePair g 0 he) t, fun _ => .identity⟩
  else
    ⟨fun _ => .identity, brickworkPlacedInstruction (activePair g 1 (by omega)) t⟩

private theorem emitBrickworkTile_even {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) (he : g.upper.val % 2 = 0) :
    (emitBrickworkTile g t).operator hr = brickworkStripOn (Nat.zero_le rows)
      (brickworkPlacedInstruction (activePair g 0 he) t) := by
  simp [emitBrickworkTile, he, BrickworkStripPair.operator, stripOn_idle]

private theorem emitBrickworkTile_odd {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (t : BrickworkTileInstruction) (ho : g.upper.val % 2 = 1) :
    (emitBrickworkTile g t).operator hr = brickworkStripOn (by omega : 1 ≤ rows)
      (brickworkPlacedInstruction (activePair g 1 ho) t) := by
  have he : g.upper.val % 2 ≠ 0 := by omega
  simp [emitBrickworkTile, he, BrickworkStripPair.operator, stripOn_idle]

noncomputable def brickworkStripPairProduct {rows : ℕ} (hr : 2 ≤ rows)
    (ss : List (BrickworkStripPair rows)) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  (ss.reverse.map (BrickworkStripPair.operator hr)).prod

private theorem stripPairProduct_append {rows : ℕ} (hr : 2 ≤ rows)
    (xs ys : List (BrickworkStripPair rows)) :
    brickworkStripPairProduct hr (xs ++ ys) =
      brickworkStripPairProduct hr ys * brickworkStripPairProduct hr xs := by
  simp [brickworkStripPairProduct, List.reverse_append, List.prod_append]

private theorem transferPlacedWord {leading pairs trailing rows : ℕ}
    (h : leading + (pairs * 2 + trailing) = rows) (j : Fin pairs) (g : Instr 2) (ψ : QState rows) :
    let a := ((brickworkNativeTileWord g).map BrickworkTileInstruction.phase).prod
    let e := (brickworkPairEmbedding leading pairs trailing j).trans (finCongr h).toEmbedding
    ‖a‖ = 1 ∧ (brickworkReindexStrip h (brickworkPlacedStripWord leading pairs trailing j
      (brickworkNativeTileWord g))).mulVec ψ = a • (Steane.embedInstr e g).apply ψ := by
  subst rows
  have hId (A : Matrix (Qubits (leading + (pairs * 2 + trailing))) _ ℂ) :
      brickworkReindexStrip rfl A = A := by
    ext x y
    rfl
  dsimp only
  rw [hId]
  simpa using brickworkPlacedStripWord_apply leading pairs trailing j g ψ

private theorem transferEmbedding {rows leading : ℕ} (hLead : leading ≤ rows)
    (g : BrickworkPairGate rows) (hParity : g.upper.val % 2 = leading) :
    (brickworkPairEmbedding leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
      (activePair g leading hParity)).trans
      (finCongr (brickworkRowLayout_width rows leading hLead)).toEmbedding =
      consecutiveBrickworkWires g.upper := by
  ext i
  change (brickworkPairEmbedding leading _ _ (activePair g leading hParity) i).val = g.upper.val + i.val
  rw [brickworkPairEmbedding_val, activePair_upper g leading hParity]

private theorem stripPairsOfGate_matrix {rows leading : ℕ} (hr : 2 ≤ rows) (hLead : leading ≤ rows)
    (g : BrickworkPairGate rows) (hParity : g.upper.val % 2 = leading)
    (he : ∀ t, (emitBrickworkTile g t).operator hr = brickworkStripOn hLead
      (brickworkPlacedInstruction (activePair g leading hParity) t))
    (ts : List BrickworkTileInstruction) :
    brickworkStripPairProduct hr (ts.map (emitBrickworkTile g)) =
      brickworkReindexStrip (brickworkRowLayout_width rows leading hLead)
        (brickworkPlacedStripWord leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
          (activePair g leading hParity) ts) := by
  induction ts with
  | nil => exact (reindexStrip_one _).symm
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl, List.map_append, stripPairProduct_append, ih]
    have hWord : brickworkPlacedStripWord leading (brickworkPairs rows leading)
        (brickworkTrailing rows leading) (activePair g leading hParity) ([t] ++ ts) =
      brickworkPlacedStripWord leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
        (activePair g leading hParity) ts *
        orderedBrickworkStrip leading (brickworkPairs rows leading) (brickworkTrailing rows leading)
          (brickworkPlacedInstruction (activePair g leading hParity) t) := by
      simp [brickworkPlacedStripWord, List.prod_append]
    rw [hWord, reindexStrip_mul]
    simp only [brickworkStripPairProduct, List.map_singleton, List.reverse_singleton, List.prod_singleton, he]
    rfl

/-- Each native gate has the same action as the alternating public strips
apart from a unit global phase. -/
theorem brickworkEmitGate_apply {rows : ℕ} (hr : 2 ≤ rows) (g : BrickworkPairGate rows)
    (ψ : QState rows) :
    let a := ((brickworkNativeTileWord g.instr).map BrickworkTileInstruction.phase).prod
    ‖a‖ = 1 ∧ (brickworkStripPairProduct hr ((brickworkNativeTileWord g.instr).map
      (emitBrickworkTile g))).mulVec ψ = a • g.native.apply ψ := by
  have bridge (leading : ℕ) (hLead : leading ≤ rows) (hParity : g.upper.val % 2 = leading)
      (he : ∀ t, (emitBrickworkTile g t).operator hr = brickworkStripOn hLead
        (brickworkPlacedInstruction (activePair g leading hParity) t)) :
      let a := ((brickworkNativeTileWord g.instr).map BrickworkTileInstruction.phase).prod
      ‖a‖ = 1 ∧ (brickworkStripPairProduct hr ((brickworkNativeTileWord g.instr).map
        (emitBrickworkTile g))).mulVec ψ = a • g.native.apply ψ := by
    rw [stripPairsOfGate_matrix hr hLead g hParity he]
    have h := transferPlacedWord (brickworkRowLayout_width rows leading hLead)
      (activePair g leading hParity) g.instr ψ
    rw [transferEmbedding hLead g hParity] at h
    exact h
  by_cases h : g.upper.val % 2 = 0
  · exact bridge 0 (Nat.zero_le rows) h fun t => emitBrickworkTile_even hr g t h
  · have h' : g.upper.val % 2 = 1 := by omega
    exact bridge 1 (by omega) h' fun t => emitBrickworkTile_odd hr g t h'

/-- Emit the public brickwork schedule for a native circuit, in pairs of strips.
Each native gate changes only the angles at one adjacent pair per strip. -/
def brickworkCompiledStrips {n : ℕ} (c : Layered n) : List (BrickworkStripPair (n + 2)) :=
  (brickworkRoutedProgram c).flatMap fun g => (brickworkNativeTileWord g.instr).map (emitBrickworkTile g)

theorem brickworkCompiledStrips_length {n : ℕ} (c : Layered n) :
    (brickworkCompiledStrips c).length ≤ 6 * ((12 * (n + 2) + 1) * numInstr c) := by
  have h (gs : List (BrickworkPairGate (n + 2))) :
      (gs.flatMap fun g => (brickworkNativeTileWord g.instr).map (emitBrickworkTile g)).length ≤
        6 * gs.length := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.mul_succ]
      have ht := brickworkNativeTileWord_length_le g.instr
      omega
  exact (h _).trans (Nat.mul_le_mul_left 6 (brickworkRoutedProgram_length c))

private theorem brickworkCompileGates_apply {rows : ℕ} (hr : 2 ≤ rows) (gs : List (BrickworkPairGate rows))
    (ψ : QState rows) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      (brickworkStripPairProduct hr (gs.flatMap fun g =>
        (brickworkNativeTileWord g.instr).map (emitBrickworkTile g))).mulVec ψ =
          a • runLayer (gs.map BrickworkPairGate.native) ψ := by
  induction gs generalizing ψ with
  | nil => exact ⟨1, norm_one, by simp [brickworkStripPairProduct, runLayer]⟩
  | cons g gs ih =>
    obtain ⟨b, hb, hEq⟩ := ih (g.native.apply ψ)
    let a := ((brickworkNativeTileWord g.instr).map BrickworkTileInstruction.phase).prod
    have h := brickworkEmitGate_apply hr g ψ
    refine ⟨a * b, by rw [norm_mul, h.1, hb, one_mul], ?_⟩
    simp only [List.flatMap_cons, stripPairProduct_append, ← Matrix.mulVec_mulVec, h.2,
      Matrix.mulVec_smul, hEq, smul_smul, List.map_cons]
    rfl

/-- The entire alternating brickwork program implements the original circuit
on its initial rows. The two spare rows are spectators of the resulting map. -/
theorem brickworkCompiledStrips_apply {n : ℕ} (c : Layered n) (ψ : QState (n + 2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (brickworkStripPairProduct (by omega : 2 ≤ n + 2)
      (brickworkCompiledStrips c)).mulVec ψ = a • runLayered (brickworkPaddedCircuit c) ψ := by
  obtain ⟨a, ha, hEq⟩ := brickworkCompileGates_apply (by omega : 2 ≤ n + 2) (brickworkRoutedProgram c) ψ
  refine ⟨a, ha, ?_⟩
  rw [brickworkRoutedProgram_native, ← runLayered_eq_runLayer_flatten,
    brickworkNearestCircuit_run] at hEq
  exact hEq

def BrickworkStripPair.idle (rows : ℕ) : BrickworkStripPair rows :=
  ⟨fun _ => .identity, fun _ => .identity⟩

theorem BrickworkStripPair.idle_operator {rows : ℕ} (hr : 2 ≤ rows) :
    (BrickworkStripPair.idle rows).operator hr = 1 := by
  simp [BrickworkStripPair.idle, BrickworkStripPair.operator, stripOn_idle]

/-- Pad the public geometry to the desired number of pairs of strips, once the
size bound guarantees space for the program. -/
def brickworkFixedStrips {n : ℕ} (c : Layered n) (slots : ℕ) : List (BrickworkStripPair (n + 2)) :=
  let ss := brickworkCompiledStrips c
  ss ++ List.replicate (slots - ss.length) (BrickworkStripPair.idle (n + 2))

theorem brickworkFixedStrips_length {n : ℕ} (c : Layered n) (slots : ℕ)
    (h : (brickworkCompiledStrips c).length ≤ slots) :
    (brickworkFixedStrips c slots).length = slots := by
  simp only [brickworkFixedStrips, List.length_append, List.length_replicate]
  omega

theorem brickworkFixedStrips_apply {n : ℕ} (c : Layered n) (slots : ℕ) (ψ : QState (n + 2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (brickworkStripPairProduct (by omega : 2 ≤ n + 2)
      (brickworkFixedStrips c slots)).mulVec ψ = a • runLayered (brickworkPaddedCircuit c) ψ := by
  have hi (m : ℕ) : brickworkStripPairProduct (by omega : 2 ≤ n + 2)
      (List.replicate m (BrickworkStripPair.idle (n + 2))) = 1 := by
    simp [brickworkStripPairProduct, BrickworkStripPair.idle_operator]
  rw [brickworkFixedStrips, stripPairProduct_append, hi, Matrix.one_mul]
  exact brickworkCompiledStrips_apply c ψ

end QSampVerif
