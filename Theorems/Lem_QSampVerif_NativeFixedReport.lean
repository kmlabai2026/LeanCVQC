import Theorems.Lem_QSampVerif_ChosenChallenge
import Theorems.Lem_QSampVerif_NativeResponse
import Theorems.Lem_QSampVerif_NativeRoutedLookupBasis
import Theorems.Lem_QSampVerif_NativePacketResponse

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private def fixedReportWord {n : ℕ} (out : List (Fin n)) (report : Str) : List (Instr n) :=
  ((List.finRange n).filter (xmask out report)).map Instr.x

/-- Write a fixed classical response by flipping exactly its nonzero bits. -/
def fixedReportCircuit {n : ℕ} (out : List (Fin n)) (report : Str) : Layered n :=
  singletonLayers [fixedReportWord out report]

theorem fixedReportCircuit_valid {n : ℕ} (out : List (Fin n)) (report : Str) :
    ∀ l ∈ fixedReportCircuit out report, LayerOk l := singletonLayers_layerOk _

theorem fixedReportCircuit_numInstr_le {n : ℕ} (out : List (Fin n)) (report : Str) :
    numInstr (fixedReportCircuit out report) ≤ n := by
  rw [fixedReportCircuit, singletonLayers_numInstr]
  simp only [fixedReportWord, numInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem fixedReportCircuit_run {n : ℕ} (out : List (Fin n)) (report : Str) (ψ : QState n) :
    runLayered (fixedReportCircuit out report) ψ = loadX out report ψ := by
  let w := (List.finRange n).filter (xmask out report)
  rw [fixedReportCircuit, singletonLayers_run]
  change runLayer (w.map Instr.x) ψ = _
  rw [xWord_run w ((List.nodup_finRange n).filter _)]
  unfold loadX
  simp [w]

/-- A report supported on a single fixed word is unchanged by its unique live
projection. All other first projections have zero amplitude. -/
theorem project_fixedReport {n : ℕ} (out : List (Fin n)) (word : Qubits out.length) (ψ : QState n)
    (hψ : ∀ x, ψ x ≠ 0 → ∀ j : Fin out.length, x (out.get j) = word j)
    (a : Qubits out.length) : project out a ψ = if a = word then ψ else 0 := by
  classical
  funext x
  by_cases hx : ψ x = 0
  · split <;> simp [project, hx]
  · have h : (∀ j : Fin out.length, x (out.get j) = a j) ↔ a = word := by
      constructor
      · intro ha
        funext j
        exact (ha j).symm.trans (hψ x hx j)
      · rintro rfl
        exact hψ x hx
    simp only [project, h]
    split <;> rfl

theorem project_fixedPacket {n p : ℕ} (ψ : QState n) (word : Str)
    (a : Qubits (List.ofFn (NativePacket.packetWire n p)).length) :
    let x : Qubits p := fun i => word.getD i.val false
    project (List.ofFn (NativePacket.packetWire n p)) a (NativePacket.withPacket ψ x) =
      if a = (fun i => word.getD i.val false) then NativePacket.withPacket ψ x else 0 := by
  classical
  dsimp only
  refine project_fixedReport _ _ _ ?_ a
  intro y h j
  have hy : y ∘ NativePacket.packetWire n p = (fun i => word.getD i.val false) := by
    by_contra hn
    exact h (if_neg hn)
  let i : Fin p := Fin.cast List.length_ofFn j
  have hWire : (List.ofFn (NativePacket.packetWire n p)).get j = NativePacket.packetWire n p i := List.get_ofFn _ j
  exact (congrArg y hWire).trans (congrFun hy i)

/-- Reading one output wire of a native CPA round selects exactly the Born
mass on the coordinates where that wire is set. -/
theorem finalResponseOne_singleton {n : ℕ} (inW : List (Fin n)) (c : Layered n) (wire : Fin n)
    (msg : Str) (ψ : QState n) :
    let φ := runLayered c (loadX inW (padEnc msg) ψ)
    finalResponseOne (⟨inW, c, [wire]⟩ : RoundStep n) msg ψ =
      ∑ x : Qubits n, if x wire then ‖φ x‖ ^ 2 else 0 := by
  classical
  let φ := runLayered c (loadX inW (padEnc msg) ψ)
  change (∑ a : Qubits 1, (∑ x, ‖project [wire] a φ x‖ ^ 2) *
    (if (List.ofFn a).head?.getD false = true then (1 : ℝ) else 0)) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let a : Qubits 1 := fun _ => x wire
  rw [Finset.sum_eq_single a]
  · cases hx : x wire <;> simp [project, List.ofFn_succ, a, φ, hx]
  · intro b _ hb
    have hDiff : x wire ≠ b 0 := by
      intro he
      apply hb
      funext i
      exact (congrArg b (Subsingleton.elim i 0)).trans he.symm
    simp [project, Fin.forall_fin_one, hDiff]
  · simp

end QSampVerif
