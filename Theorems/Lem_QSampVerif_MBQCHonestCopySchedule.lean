import Theorems.Lem_QSampVerif_MBQCHonestEdgeRound
import Theorems.Lem_QSampVerif_BrickworkSchedule

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer

/-- Each public vertex has its own graph wire and a fresh seven-wire
workspace for its outgoing horizontal edge. Unused workspaces are harmless. -/
structure MBQCQuantumGrid (rows columns n : ℕ) where
  data : (Fin rows × Fin columns) ↪ Fin n
  work : ((Fin rows × Fin columns) × Fin 7) ↪ Fin n
  separate : ∀ i j, data i ≠ work j

namespace MBQCQuantumGrid

/-- A concrete graph needs one data wire and seven scratch wires per vertex. -/
def width (rows cols : ℕ) : ℕ := cols*rows + (cols*rows)*7

def vertexEquiv (rows cols : ℕ) : Fin rows × Fin cols ≃ Fin (cols*rows) :=
  (Equiv.prodComm (Fin rows) (Fin cols)).trans finProdFinEquiv

def affine (rows cols : ℕ) : MBQCQuantumGrid rows cols (width rows cols) where
  data := (vertexEquiv rows cols).toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))
  work := ((Equiv.prodCongr (vertexEquiv rows cols) (Equiv.refl (Fin 7))).trans finProdFinEquiv).toEmbedding.trans
    (wireOffset (cols*rows) (Nat.le_refl _))
  separate := by
    intro v w h
    have hA := (vertexEquiv rows cols v).isLt
    have hB := congrArg Fin.val h
    change (vertexEquiv rows cols v).val = cols*rows + (w.2.val + 7*(vertexEquiv rows cols w.1).val) at hB
    omega

@[simp] theorem affine_data (rows cols : ℕ) (r : Fin rows) (c : Fin cols) :
    ((affine rows cols).data (r,c)).val = r.val + rows*c.val := rfl

@[simp] theorem affine_work (rows cols : ℕ) (r : Fin rows) (c : Fin cols) (j : Fin 7) :
    ((affine rows cols).work ((r,c),j)).val = cols*rows + (j.val + 7*(r.val + rows*c.val)) := rfl

def horizontalPorts {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (row : Fin rows) (col next : Fin cols) (different : col ≠ next) : MBQCHorizontalPorts n where
  message := {
    toFun := fun j => L.work ((row,col),Fin.castLE (by decide : 6 ≤ 7) j)
    inj' := fun _ _ he => Fin.ext (congrArg (fun p => p.2.val) (L.work.injective he)) }
  left := L.data (row,col)
  right := L.data (row,next)
  scratch := L.work ((row,col),6)
  messageLeft := fun j => (L.separate _ _).symm
  messageRight := fun j => (L.separate _ _).symm
  messageScratch := by
    intro j he
    have h := congrArg (fun p => p.2.val) (L.work.injective he)
    change j.val = 6 at h
    exact (Nat.ne_of_lt j.isLt) h
  leftRight := fun h => different (congrArg Prod.snd (L.data.injective h))
  leftScratch := L.separate _ _
  rightScratch := L.separate _ _

def edgeStep {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (edge : BrickworkEdge) (fits : edge.inGrid rows cols) : RoundStep n :=
  match edge with
  | .vertical row col =>
    let upper : Fin rows × Fin cols := (⟨row,fits.1⟩,⟨col,fits.2.1⟩)
    let lower : Fin rows × Fin cols := (⟨row+1,fits.2.2.1⟩,⟨col,fits.2.2.2⟩)
    mbqcVerticalRound (L.data upper) (L.data lower) (by
      intro h
      have hRow := congrArg (fun p => p.1.val) (L.data.injective h)
      change row = row+1 at hRow
      omega)
  | .horizontal row col =>
    (L.horizontalPorts ⟨row,fits.1⟩ ⟨col,fits.2.1⟩ ⟨col+1,fits.2.2.2⟩ (by
      intro h
      have hCol := congrArg Fin.val h
      change col = col+1 at hCol
      omega)).step

theorem edgeStep_valid {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (edge : BrickworkEdge)
    (fits : edge.inGrid rows cols) :
    (L.edgeStep edge fits).inW.Nodup ∧ (L.edgeStep edge fits).outW.Nodup ∧
      ∀ l ∈ (L.edgeStep edge fits).circ, LayerOk l := by
  cases edge
  · exact mbqcVerticalRound_valid _ _ _
  · exact MBQCHorizontalPorts.step_valid _

/-- Real and trap copies run the same honest public schedule. Their private
roles affect the initial states and existing verifier messages. -/
def schedule {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) : List (RoundStep n) :=
  (brickworkEdges rows cols).attach.map fun edge => L.edgeStep edge.val (brickworkEdges_inGrid rows cols edge.property)

theorem schedule_valid {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) (s : RoundStep n)
    (hs : s ∈ L.schedule) : s.inW.Nodup ∧ s.outW.Nodup ∧ ∀ l ∈ s.circ, LayerOk l := by
  obtain ⟨edge,_,rfl⟩ := List.mem_map.mp hs
  exact L.edgeStep_valid edge.val _

@[simp] theorem schedule_length {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n) :
    L.schedule.length = (brickworkEdges rows cols).length := by simp [schedule]

end MBQCQuantumGrid

end QSampVerif
