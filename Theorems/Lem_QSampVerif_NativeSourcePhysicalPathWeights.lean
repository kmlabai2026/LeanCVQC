import Theorems.Lem_QSampVerif_NativeSourceLocalBranchLinearity

set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel.NativeSourceRecordedStage

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

variable {m tape : ℕ}

/-- Insert the private coin amplitudes at their original stages while
following exactly the same measured raw path and protected tape. -/
noncomputable def outputsWithAmplitudes : (ss : List (NativeSourceRecordedStage m tape)) →
    (Fin ss.length → ℂ) → Path ss → Qubits tape → QState m → Qubits tape × QState m
  | [],_,_,a,ψ => (a,ψ)
  | s::ss,weight,path,a,ψ => outputsWithAmplitudes ss (fun i => weight i.succ) path.2
      (s.next a path.1) (weight 0 • s.state a path.1 ψ)

/-- On one whole fixed-advice raw path, all private amplitudes move
to a single product at its terminal measurement. The original raw
reply sequence gives precisely the same protected record. -/
theorem outputsWithAmplitudes_eq (ss : List (NativeSourceRecordedStage m tape))
    (weight : Fin ss.length → ℂ) (path : Path ss) (a : Qubits tape) (ψ : QState m) (c : ℂ)
    (hLinear : ∀ s ∈ ss, ∀ a r (d : ℂ) φ, s.state a r (d • φ) = d • s.state a r φ) :
    let out := outputs ss path a ψ
    outputsWithAmplitudes ss weight path a (c • ψ) = (out.1,((∏ i, weight i)*c) • out.2) := by
  induction ss generalizing a ψ c with
  | nil =>
    change (a,c • ψ) = (a,((∏ i : Fin 0, weight i)*c) • ψ)
    simp
  | cons s ss ih =>
    rcases path with ⟨r,p⟩
    intro out
    change outputsWithAmplitudes ss (fun i => weight i.succ) p (s.next a r) (weight 0 • s.state a r (c • ψ)) = _
    rw [hLinear s List.mem_cons_self,smul_smul]
    rw [ih (fun i => weight i.succ) p (s.next a r) (s.state a r ψ) (weight 0*c)
      (fun u hu => hLinear u (List.mem_cons_of_mem _ hu))]
    have hProd : (∏ i, weight i) = weight 0 * ∏ i : Fin ss.length, weight i.succ :=
      Fin.prod_univ_succ (fun i : Fin (ss.length+1) => weight i)
    have hMul : (∏ i : Fin ss.length, weight i.succ) * (weight 0*c) =
        (weight 0 * ∏ i : Fin ss.length, weight i.succ) * c := by ac_rfl
    rw [hProd,hMul]
    rfl

private theorem withPacket_scale (ψ : QState m) (a : Qubits tape) (c : ℂ) :
    withPacket (c • ψ) a = c • withPacket ψ a := by
  funext x
  by_cases h : x ∘ packetWire m tape = a <;> simp [withPacket,h]

/-- The complete guarded measurement sees the product of the original
coin probabilities. All original raw histories remain inside the
physical test at every fixed choice of private advice. -/
theorem outputsWithAmplitudes_event (ss : List (NativeSourceRecordedStage m tape))
    (weight : Fin ss.length → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (path : Path ss)
    (a : Qubits tape) (ψ : QState m) (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool)
    (hLinear : ∀ s ∈ ss, ∀ a r (d : ℂ) φ, s.state a r (d • φ) = d • s.state a r φ) :
    let out := outputs ss path a ψ
    let weighted := outputsWithAmplitudes ss (fun i => (Real.sqrt (weight i) : ℂ)) path a ψ
    (∑ x : Qubits (m+tape), if accept x then ‖runLayered W (withPacket weighted.2 weighted.1) x‖^2 else 0) =
      (∏ i, weight i) * ∑ x : Qubits (m+tape), if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0 := by
  intro out weighted
  let c : ℂ := ∏ i, (Real.sqrt (weight i) : ℂ)
  have hOut : weighted = (out.1,c • out.2) := by
    have h := outputsWithAmplitudes_eq ss (fun i => (Real.sqrt (weight i) : ℂ)) path a ψ (1 : ℂ) hLinear
    simpa only [one_smul,mul_one] using h
  have hNorm : ‖c‖^2 = ∏ i, weight i := by
    rw [show ‖c‖ = ∏ i, ‖(Real.sqrt (weight i) : ℂ)‖ from norm_prod _ _,← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hWeight i)]
  rw [hOut,withPacket_scale,Steane.runLayered_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,hNorm]
  cases accept x <;> simp

/-- Moving all input coin weights outside the fixed native circuit
keeps exactly its guarded total. The terminal may still use the full
original raw history as classical control. -/
theorem circuit_event_eq_weightedPaths (ss : List (NativeSourceRecordedStage m tape))
    (weight : Fin ss.length → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (a : Qubits tape) (ψ : QState m)
    (hReplay : ReplaysState ss a ψ)
    (hLinear : ∀ s ∈ ss, ∀ a r (d : ℂ) φ, s.state a r (d • φ) = d • s.state a r φ)
    (hProtected : ss.Pairwise fun u v => ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x)
    (hDistinct : Function.Injective (fun p => (outputs ss p a ψ).1))
    (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool)
    (hGuard : ∀ s ∈ ss, ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, s.guard (Function.update x j b) = s.guard x)
    (hKey : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ (x : Qubits (m+tape)) (b : Bool), Function.update x j b ∘ packetWire m tape = x ∘ packetWire m tape) :
    (∑ p : Path ss,
      let out := outputsWithAmplitudes ss (fun i => (Real.sqrt (weight i) : ℂ)) p a ψ
      ∑ x : Qubits (m+tape), if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0) =
    (∏ i, weight i) * ∑ x : Qubits (m+tape), if ss.all (fun s => s.guard x) && accept x then
      ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket ψ a) x‖^2 else 0 := by
  rw [circuit_event_with_terminal ss a ψ hReplay hProtected id hDistinct W accept hGuard hKey,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => outputsWithAmplitudes_event ss weight hWeight p a ψ W accept hLinear

end QSampVerif.HNTest.NativeLabel.NativeSourceRecordedStage

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- The actual chronological placed source program receives each mode's
private weight once for the whole raw-history Born sum. Its tape and
guard coordinates are those of the original sequence of calls. -/
theorem nativeSourceOrderedCalls_weighted_event (N m tape : ℕ)
    (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart i.succ) = chart i.castSucc)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j))
    (a : Qubits tape) (hSeed : ∀ i, a ∘ slot i = (T i).seed) (ψ : QState (live 0))
    (weight : Fin N → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool)
    (hKey : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ (x : Qubits (m+tape)) (b : Bool), Function.update x j b ∘ packetWire m tape = x ∘ packetWire m tape) :
    let ss := List.ofFn fun i => (T i).placed (chart i.succ) (slot i)
    let φ := Steane.onRegister (chart 0) ψ
    let wt (i : Fin ss.length) := weight (Fin.cast List.length_ofFn i)
    (∑ p : NativeSourceRecordedStage.Path ss,
      let out := NativeSourceRecordedStage.outputsWithAmplitudes ss (fun i => (Real.sqrt (wt i) : ℂ)) p a φ
      ∑ x : Qubits (m+tape), if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0) =
    (∏ i, wt i) * ∑ x : Qubits (m+tape), if ss.all (fun s => s.guard x) && accept x then
      ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket φ a) x‖^2 else 0 := by
  intro ss φ wt
  have hReplay := nativeSourceOrderedCalls_replays N m tape live width T chart slot hChart hSeparate a hSeed ψ
  have hProtected := nativeSourceOrderedCalls_protect_guards N m tape live width T chart slot hSeparate
  have hDistinct := nativeSourceOrderedCalls_records_distinct N m tape live width T chart slot hSeparate a φ
  have hLinear : ∀ s ∈ ss, ∀ a r (d : ℂ) ψ, s.state a r (d • ψ) = d • s.state a r ψ := by
    intro s hs b r d v
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (T i).placed_state_smul (chart i.succ) (slot i) b r d v
  have hGuard (s : NativeSourceRecordedStage m tape) (hs : s ∈ ss) (l : List (Instr (m+tape))) (hl : l ∈ W)
      (g : Instr (m+tape)) (hg : g ∈ l) (j : Fin (m+tape)) (hj : historyMixingWire g = some j)
      (x : Qubits (m+tape)) (b : Bool) : s.guard (Function.update x j b) = s.guard x := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact congrArg (fun t => (T i).guard (t ∘ slot i)) (hKey l hl g hg j hj x b)
  exact NativeSourceRecordedStage.circuit_event_eq_weightedPaths ss wt (fun i => hWeight _) a φ hReplay hLinear
    hProtected hDistinct W accept hGuard hKey

end QSampVerif.HNTest.NativeLabel
