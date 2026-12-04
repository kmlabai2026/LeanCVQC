import Theorems.Lem_QSampVerif_NativeSourcePhysicalHistoryFold
import Theorems.Lem_QSampVerif_NativeSourceTapeOrderedPlacement
import Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths
import Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- Read the recorded source prefix and restrict the quantum state to
the live chart at that chronological position. -/
noncomputable def nativeSourceTapeHistoryDecode {m tape n : ℕ} {Log : Type*}
    (read : Qubits tape → Log) (chart : Fin n ↪ Fin m) :
    ((Qubits tape × QState m) →₀ ℝ) →ₗ[ℝ] ((Log × QState n) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single
    (read p.1,fun q => p.2 (Steane.replaceBits chart (fun _ => false) q)) 1

private theorem nativeSourceHistoryDecode_restrict {n m : ℕ} (f : Fin n ↪ Fin m) (ψ : QState n) :
    (fun q => Steane.onRegister f ψ (Steane.replaceBits f (fun _ => false) q)) = ψ := by
  funext q
  have hBlank : Steane.outsideZero f (Steane.replaceBits f (fun _ => false) q) :=
    fun j hj => Steane.replaceBits_outside f _ q j hj
  simp only [Steane.onRegister,hBlank,if_true]
  exact congrArg ψ (funext fun j => Steane.replaceBits_inside f _ q j)

/-- The public record of a placed attempt depends on its old decoded
prefix and its own finite report. All other physical tape bits can be
retained by the circuit without altering its public ket transition. -/
theorem nativeSourceTapeHistoryDecode_placed {m tape before after size : ℕ} {Log : Type*}
    (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape)
    (readBefore readAfter : Qubits tape → Log) (write : Log → T.Report → Log)
    (hRead : ∀ a r, readAfter ((T.placed chart dst).next a r) = write (readBefore a) r) :
    letI := T.finiteReport
    let K : ((Log × QState before) →₀ ℝ) →ₗ[ℝ] ((Log × QState after) →₀ ℝ) :=
      Finsupp.linearCombination ℝ fun p => ∑ r : T.Report, Finsupp.single (write p.1 r,T.ket r p.2) 1
    ∀ x, nativeSourceTapeHistoryDecode readAfter chart ((T.placed chart dst).ketHistoryStep x) =
      K (nativeSourceTapeHistoryDecode readBefore (T.input.trans chart) x) := by
  intro K x
  let _ := T.finiteReport
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [NativeSourceRecordedStage.ketHistoryStep,nativeSourceTapeHistoryDecode,Finsupp.linearCombination_single,
      K,map_smul,map_sum,one_smul]
    apply congrArg (fun x : (Log × QState after) →₀ ℝ => c • x)
    refine Finset.sum_congr rfl fun r _ => ?_
    change Finsupp.single (readAfter ((T.placed chart dst).next p.1 r),fun q =>
      Steane.onRegister chart (T.ket r (fun b => p.2 (Steane.replaceBits (T.input.trans chart) (fun _ => false) b)))
        (Steane.replaceBits chart (fun _ => false) q)) (1 : ℝ) =
        Finsupp.single (write (readBefore p.1) r,T.ket r (fun b => p.2 (Steane.replaceBits (T.input.trans chart) (fun _ => false) b))) 1
    rw [hRead,nativeSourceHistoryDecode_restrict]

/-- Read the original public reports from their chronological private
rows, stopping exactly at the current attempt. -/
def nativeSourceTapeHistoryPrefix {tape N : ℕ} {Record : Type*} {width : Fin N → ℕ}
    (dst : ∀ i, Fin (width i) ↪ Fin tape) (entry : ∀ i, Qubits (width i) → Record)
    (k : ℕ) (a : Qubits tape) : List Record :=
  ((List.finRange N).take k).map (fun i => entry i (a ∘ dst i))

theorem nativeSourceTapeHistoryPrefix_get {tape N : ℕ} {Record : Type*} {width : Fin N → ℕ}
    (dst : ∀ i, Fin (width i) ↪ Fin tape) (entry : ∀ i, Qubits (width i) → Record) (a : Qubits tape) (i : Fin N) :
    (nativeSourceTapeHistoryPrefix dst entry N a)[i.val]?.getD (entry i (a ∘ dst i)) = entry i (a ∘ dst i) := by
  rw [nativeSourceTapeHistoryPrefix,List.take_of_length_le (by simp)]
  rw [List.getElem?_eq_getElem (by simp),List.getElem_map,List.getElem_finRange]
  rfl

/-- Each actual placed call appends its own report and preserves every
earlier entry. The decoder has no dependence on future tape rows. -/
theorem nativeSourceTapeHistoryPrefix_placed {m tape N : ℕ} {Record : Type*} {width : Fin N → ℕ}
    (dst : ∀ i, Fin (width i) ↪ Fin tape) (entry : ∀ i, Qubits (width i) → Record)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, dst i q ∉ Set.range (dst j))
    (i : Fin N) {before after : ℕ} (T : NativeSourceLocalCall before after (width i))
    (chart : Fin after ↪ Fin m) (a : Qubits tape) (r : T.Report) :
    let newTape := (T.placed chart (dst i)).next a r
    nativeSourceTapeHistoryPrefix dst entry (i.val+1) newTape =
      nativeSourceTapeHistoryPrefix dst entry i.val a ++ [entry i (T.record r)] := by
  intro newTape
  unfold nativeSourceTapeHistoryPrefix
  rw [List.take_succ_eq_append_getElem (by simp),List.getElem_finRange,List.map_append,
    List.map_singleton]
  change ((List.finRange N).take i.val).map (fun j => entry j (newTape ∘ dst j)) ++ [entry i (newTape ∘ dst i)] = _
  rw [T.placed_reads_own_slice chart (dst i) a r]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨k,hk,hj'⟩ := List.mem_iff_getElem.mp hj
  have hk' : k < i.val := by
    simp only [List.length_take,List.length_finRange,Nat.min_eq_left i.isLt.le] at hk
    exact hk
  have hjVal : k = j.val := by
    have h := congrArg Fin.val hj'
    simpa only [List.getElem_take,List.getElem_finRange,Fin.val_cast] using h
  have hji : j ≠ i := by
    intro he
    subst j
    omega
  rw [T.placed_keeps_slice chart (dst i) a r (dst j) (hSeparate j i hji)]

private theorem nativeSourceHistoryFold_ofFn {m tape : ℕ} (N : ℕ)
    (steps : Fin N → NativeSourceRecordedStage m tape) (x : (Qubits tape × QState m) →₀ ℝ) :
    NativeSourceRecordedStage.ketHistoryFold (List.ofFn steps) x =
      dependentChronologicalApply (fun _ => (Qubits tape × QState m) →₀ ℝ) x N (fun i => (steps i).ketHistoryStep) := by
  let V := (Qubits tape × QState m) →₀ ℝ
  have hLoop (ys : List (NativeSourceRecordedStage m tape)) (G : V →ₗ[ℝ] V) :
      ys.foldr (fun s tail => tail.comp s.ketHistoryStep) G =
        G.comp (ys.foldr (fun s tail => tail.comp s.ketHistoryStep) (LinearMap.id : V →ₗ[ℝ] V)) := by
    induction ys with
    | nil => simp
    | cons s ys ih => simp only [List.foldr_cons,ih,LinearMap.comp_assoc]
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ_last,dependentChronologicalApply_succ]
    simp only [NativeSourceRecordedStage.ketHistoryFold,List.foldr_append,List.foldr_cons,List.foldr_nil,LinearMap.id_comp]
    rw [hLoop,LinearMap.comp_apply,← NativeSourceRecordedStage.ketHistoryFold,ih]

/-- Preserve the exact chronological public history as the live input
grows from the initial prover state to the entire retained chart. -/
theorem nativeSourceTapeHistoryDecode_chronological {m tape : ℕ} {Log : Type*}
    (N : ℕ) (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (dst : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart (i.val+1)) = chart i.val)
    (read : ℕ → Qubits tape → Log) (write : ∀ i, Log → (T i).Report → Log)
    (hRead : ∀ i a r, read (i.val+1) (((T i).placed (chart (i.val+1)) (dst i)).next a r) = write i (read i.val a) r)
    (a : Qubits tape) (ψ : QState (live 0)) :
    let stages := List.ofFn fun i => (T i).placed (chart (i.val+1)) (dst i)
    let K (i : Fin N) : ((Log × QState (live i.val)) →₀ ℝ) →ₗ[ℝ] ((Log × QState (live (i.val+1))) →₀ ℝ) :=
      letI := (T i).finiteReport
      Finsupp.linearCombination ℝ fun p => ∑ r : (T i).Report, Finsupp.single (write i p.1 r,(T i).ket r p.2) 1
    nativeSourceTapeHistoryDecode (read N) (chart N)
      (NativeSourceRecordedStage.ketHistoryFold stages (Finsupp.single (a,Steane.onRegister (chart 0) ψ) 1)) =
      dependentChronologicalApply (fun i => (Log × QState (live i)) →₀ ℝ) (Finsupp.single (read 0 a,ψ) 1) N K := by
  intro stages K
  let V := (Qubits tape × QState m) →₀ ℝ
  let U (i : ℕ) := (Log × QState (live i)) →₀ ℝ
  let F (i : ℕ) : V →ₗ[ℝ] U i := nativeSourceTapeHistoryDecode (read i) (chart i)
  let C (i : Fin N) := ((T i).placed (chart (i.val+1)) (dst i)).ketHistoryStep
  let initial : V := Finsupp.single (a,Steane.onRegister (chart 0) ψ) 1
  have hFold (x : V) : NativeSourceRecordedStage.ketHistoryFold stages x =
      dependentChronologicalApply (fun _ => V) x N C := nativeSourceHistoryFold_ofFn N _ x
  have hInitial : F 0 initial = Finsupp.single (read 0 a,ψ) 1 := by
    change Finsupp.linearCombination ℝ (fun p : Qubits tape × QState m => Finsupp.single
      (read 0 p.1,fun q => p.2 (Steane.replaceBits (chart 0) (fun _ => false) q)) (1 : ℝ))
        (Finsupp.single (a,Steane.onRegister (chart 0) ψ) 1) = _
    rw [Finsupp.linearCombination_single,one_smul]
    change Finsupp.single (read 0 a,fun q => Steane.onRegister (chart 0) ψ (Steane.replaceBits (chart 0) (fun _ => false) q))
      (1 : ℝ) = _
    rw [nativeSourceHistoryDecode_restrict]
  have hStep (i : Fin N) (x : V) : F (i.val+1) (C i x) = K i (F i.val x) := by
    have h := nativeSourceTapeHistoryDecode_placed (T i) (chart (i.val+1)) (dst i)
      (read i.val) (read (i.val+1)) (write i) (hRead i) x
    rw [hChart i] at h
    exact h
  change F N (NativeSourceRecordedStage.ketHistoryFold stages initial) = _
  rw [hFold,dependentChronologicalApply_map F initial N C K hStep,hInitial]

/-- Evaluate the original adaptive terminal effect on the complete
decoded tape. The premise checks the actual terminal circuit on every
reachable protected raw record, with its unnormalized output ket. -/
theorem nativeSourceTapeHistoryDecode_effect {m tape n k : ℕ}
    (ss : List (NativeSourceRecordedStage m tape)) (a : Qubits tape) (ψ : QState m)
    (read : Qubits tape → List NativeSourcePublicRecord) (chart : Fin (nativeSourceWidth n k) ↪ Fin m)
    (hReplay : NativeSourceRecordedStage.ReplaysState ss a ψ)
    (hProtected : ss.Pairwise fun u v => ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x)
    (hDistinct : Function.Injective (fun p => (NativeSourceRecordedStage.outputs ss p a ψ).1))
    (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool)
    (hGuard : ∀ s ∈ ss, ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, s.guard (Function.update x j b) = s.guard x)
    (hKey : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ (x : Qubits (m+tape)) (b : Bool), Function.update x j b ∘ packetWire m tape = x ∘ packetWire m tape)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (hTerminal : ∀ p : NativeSourceRecordedStage.Path ss,
      let out := NativeSourceRecordedStage.outputs ss p a ψ
      let φ (q : Qubits (nativeSourceWidth n k)) := out.2 (Steane.replaceBits chart (fun _ => false) q)
      (∑ x : Qubits (m+tape), if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0) =
        nativeSourceHistoryObservable n k effect (Finsupp.single (read out.1) (Matrix.vecMulVec φ (star φ)))) :
    let all := ss.flatMap NativeSourceRecordedStage.circuit ++ W
    let final := NativeSourceRecordedStage.ketHistoryFold ss (Finsupp.single (a,ψ) 1)
    (∑ x : Qubits (m+tape), if ss.all (fun s => s.guard x) && accept x then
      ‖runLayered all (withPacket ψ a) x‖^2 else 0) =
      nativeSourceHistoryObservable n k effect (nativeSourceKetDensity n k (nativeSourceTapeHistoryDecode read chart final)) := by
  intro all final
  rw [NativeSourceRecordedStage.circuit_event_with_terminal ss a ψ hReplay hProtected id hDistinct W accept hGuard hKey]
  simp only [final,NativeSourceRecordedStage.ketHistoryFold_single,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  let out := NativeSourceRecordedStage.outputs ss p a ψ
  let φ (q : Qubits (nativeSourceWidth n k)) := out.2 (Steane.replaceBits chart (fun _ => false) q)
  change _ = nativeSourceHistoryObservable n k effect (nativeSourceKetDensity n k
    (nativeSourceTapeHistoryDecode read chart (Finsupp.single out 1)))
  unfold nativeSourceTapeHistoryDecode
  rw [Finsupp.linearCombination_single,one_smul]
  change _ = nativeSourceHistoryObservable n k effect (nativeSourceKetDensity n k (Finsupp.single (read out.1,φ) 1))
  simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]
  exact hTerminal p

end QSampVerif.HNTest.NativeLabel
