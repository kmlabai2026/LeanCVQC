import Theorems.Lem_QSampVerif_NativeSourceTapeSlices

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- The finite branches of a placed source call include its original
raw replies and any reconstructed label recorded on its private tape. -/
structure NativeSourceLocalCall (before after tape : ℕ) where
  Report : Type
  finiteReport : Fintype Report
  input : Fin before ↪ Fin after
  circuit : Layered (after+tape)
  seed : Qubits tape
  guard : Qubits tape → Bool
  record : Report → Qubits tape
  ket : Report → QState before → QState after
  distinct : Function.Injective record
  replay : ∀ ψ : QState before,
    letI := finiteReport
    markedHistoryFiber (fun x => guard (x ∘ packetWire after tape)) true
      (runLayered circuit (withPacket (Steane.onRegister input ψ) seed)) =
      ∑ r, withPacket (ket r ψ) (record r)

namespace NativeSourceLocalCall

variable {before after size m tape : ℕ}

/-- Package the original two raw responses and an intervening recorded
label in the order used by the full retained branch sum. -/
noncomputable def ofTripleReport (input : Fin before ↪ Fin after) (C : Layered (after+size))
    (seed : Qubits size) (guard : Qubits size → Bool)
    {R V S : Type} [Fintype R] [Fintype V] [Fintype S] (record : R × V × S → Qubits size)
    (ket : R × V × S → QState before → QState after) (distinct : Function.Injective record)
    (replay : ∀ ψ : QState before,
      markedHistoryFiber (fun x => guard (x ∘ packetWire after size)) true (runLayered C (withPacket (Steane.onRegister input ψ) seed)) =
        ∑ r : R, ∑ v : V, ∑ s : S, withPacket (ket (r,v,s) ψ) (record (r,v,s))) :
    NativeSourceLocalCall before after size where
  Report := R × V × S
  finiteReport := inferInstance
  input := input
  circuit := C
  seed := seed
  guard := guard
  record := record
  ket := ket
  distinct := distinct
  replay ψ := by
    rw [replay ψ,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]

/-- A real retained response needs no quantum extraction after the
two original replies. Place its local circuit and states on the
retained chart with fresh zero spectators. -/
noncomputable def grow (T : NativeSourceLocalCall before after size) (e : Fin after ↪ Fin m) :
    NativeSourceLocalCall before m size where
  Report := T.Report
  finiteReport := T.finiteReport
  input := T.input.trans e
  circuit := Steane.embedCircuit (sourceTapeChartPlacement e size) T.circuit
  seed := T.seed
  guard := T.guard
  record := T.record
  ket := fun r ψ => Steane.onRegister e (T.ket r ψ)
  distinct := T.distinct
  replay ψ := by
    let _ := T.finiteReport
    have h := nativeSourceTapeChartPlacement_guarded_run e T.circuit T.seed (Steane.onRegister T.input ψ)
      (fun x => T.guard (x ∘ packetWire after size)) T.record (fun r => T.ket r ψ) (T.replay ψ)
    have hTape (x : Qubits (m+size)) : (x ∘ sourceTapeChartPlacement e size) ∘ packetWire after size = x ∘ packetWire m size :=
      funext fun j => congrArg x (sourceTapeChartPlacement_history e j)
    simp only [hTape,Steane.onRegister_comp] at h
    exact h

private theorem onRegister_restrict {n m : ℕ} (f : Fin n ↪ Fin m) (ψ : QState n) :
    (fun q => Steane.onRegister f ψ (Steane.replaceBits f (fun _ => false) q)) = ψ := by
  funext q
  have hClean : Steane.outsideZero f (Steane.replaceBits f (fun _ => false) q) := by
    intro j hj
    exact Steane.replaceBits_outside f _ q j hj
  simp only [Steane.onRegister,hClean,if_true]
  exact congrArg ψ (funext fun j => Steane.replaceBits_inside f _ q j)

/-- Place a complete local attempt and its new live chart into the
common arena. The only tape writes are in the attempt's allocation. -/
noncomputable def placed (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) : NativeSourceRecordedStage m tape :=
  let live := sourceTapeChartPlacement chart size
  let slot := nativeSourceTapeSlicePlacement m dst
  { Report := T.Report
    finiteReport := T.finiteReport
    circuit := Steane.embedCircuit slot (Steane.embedCircuit live T.circuit)
    guard := fun x => T.guard ((x ∘ packetWire m tape) ∘ dst)
    next := fun a r => Steane.replaceBits dst a (T.record r)
    state := fun _ r φ => Steane.onRegister chart
      (T.ket r (fun q => φ (Steane.replaceBits (T.input.trans chart) (fun _ => false) q))) }

theorem placed_replay (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (hSeed : a ∘ dst = T.seed)
    (ψ : QState before) :
    let s := T.placed chart dst
    let φ := Steane.onRegister (T.input.trans chart) ψ
    letI := s.finiteReport
    markedHistoryFiber s.guard true (runLayered s.circuit (withPacket φ a)) =
      ∑ r : s.Report, withPacket (s.state a r φ) (s.next a r) := by
  intro s φ
  let _ := T.finiteReport
  have hLocal := T.replay ψ
  have hReplay := nativeSourceTapePlacedStage_guarded_run chart dst T.circuit a (Steane.onRegister T.input ψ)
    (fun x => T.guard (x ∘ packetWire after size)) T.record (fun r => T.ket r ψ) (by simpa only [hSeed] using hLocal)
  have hGuard (x : Qubits (m+tape)) :
      ((x ∘ nativeSourceTapeSlicePlacement m dst) ∘ sourceTapeChartPlacement chart size) ∘ packetWire after size =
        (x ∘ packetWire m tape) ∘ dst := by
    funext j
    change x (nativeSourceTapeSlicePlacement m dst (sourceTapeChartPlacement chart size (packetWire after size j))) = _
    rw [sourceTapeChartPlacement_history,nativeSourceTapeSlicePlacement_packet]
    rfl
  simp only [hGuard] at hReplay
  rw [Steane.onRegister_comp T.input chart ψ] at hReplay
  change _ = ∑ r : T.Report, withPacket (Steane.onRegister chart
    (T.ket r (fun q => Steane.onRegister (T.input.trans chart) ψ
      (Steane.replaceBits (T.input.trans chart) (fun _ => false) q)))) (Steane.replaceBits dst a (T.record r))
  rw [onRegister_restrict]
  exact hReplay

theorem placed_keeps_slice (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (r : T.Report)
    {w : ℕ} (other : Fin w ↪ Fin tape) (hOther : ∀ j, other j ∉ Set.range dst) :
    (T.placed chart dst).next a r ∘ other = a ∘ other :=
  funext (fun j => Steane.replaceBits_outside dst a (T.record r) (other j) (hOther j))

theorem placed_reads_own_slice (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (r : T.Report) :
    (T.placed chart dst).next a r ∘ dst = T.record r :=
  funext (Steane.replaceBits_inside dst a (T.record r))

theorem placed_output (T : NativeSourceLocalCall before after size)
    (chart : Fin after ↪ Fin m) (dst : Fin size ↪ Fin tape) (a : Qubits tape) (r : T.Report)
    (ψ : QState before) :
    (T.placed chart dst).state a r (Steane.onRegister (T.input.trans chart) ψ) = Steane.onRegister chart (T.ket r ψ) := by
  change Steane.onRegister chart (T.ket r (fun q => Steane.onRegister (T.input.trans chart) ψ
    (Steane.replaceBits (T.input.trans chart) (fun _ => false) q))) = _
  rw [onRegister_restrict]

end NativeSourceLocalCall

/-- Each original chronological call uses its already allocated tape
slice and live chart. The next attempt starts with its own unchanged
seed, on the exact grown output chart of the preceding call. -/
theorem nativeSourceOrderedCalls_replays (N m tape : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hChart : ∀ i, (T i).input.trans (chart i.succ) = chart i.castSucc)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j))
    (a : Qubits tape) (hSeed : ∀ i, a ∘ slot i = (T i).seed) (ψ : QState (live 0)) :
    NativeSourceRecordedStage.ReplaysState (List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))) a
      (Steane.onRegister (chart 0) ψ) := by
  induction N generalizing a with
  | zero => trivial
  | succ N ih =>
    rw [List.ofFn_succ]
    let W := T 0
    let e := chart (0 : Fin (N+1)).succ
    let b := slot 0
    let s := W.placed e b
    let ψ₀ : QState (live (0 : Fin (N+1)).castSucc) := ψ
    let φ := Steane.onRegister (chart 0) ψ
    let tail := List.ofFn (fun i : Fin N => (T i.succ).placed (chart i.succ.succ) (slot i.succ))
    change NativeSourceRecordedStage.ReplaysState (s::tail) a φ
    have hEmbed : W.input.trans e = chart 0 := hChart 0
    have hState : φ = Steane.onRegister (W.input.trans e) ψ₀ :=
      (congrArg (fun f : Fin (live (0 : Fin (N+1)).castSucc) ↪ Fin m => Steane.onRegister f ψ₀) hEmbed).symm
    refine ⟨?_,?_⟩
    · rw [hState]
      exact W.placed_replay e b a (hSeed 0) ψ₀
    · intro r
      let z := s.next a r
      change NativeSourceRecordedStage.ReplaysState tail z (s.state a r φ)
      have hOutput : s.state a r φ = Steane.onRegister e (W.ket r ψ₀) :=
        (congrArg (s.state a r) hState).trans (W.placed_output e b a r ψ₀)
      rw [hOutput]
      have hTailSeed (i : Fin N) : z ∘ slot i.succ = (T i.succ).seed :=
        (W.placed_keeps_slice e b a r (slot i.succ) (hSeparate i.succ 0 (Fin.succ_ne_zero i))).trans (hSeed i.succ)
      exact ih (fun i => live i.succ) (fun i => width i.succ) (fun i => T i.succ)
        (fun i => chart i.succ) (fun i => slot i.succ) (fun i => hChart i.succ)
        (fun i j h => hSeparate i.succ j.succ (fun he => h (Fin.succ_inj.mp he))) z hTailSeed (W.ket r ψ₀)

theorem nativeSourceOrderedCalls_protect_guards (N m tape : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j)) :
    (List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))).Pairwise fun u v =>
      ∀ l ∈ v.circuit, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, u.guard (Function.update x j b) = u.guard x := by
  rw [List.pairwise_ofFn]
  intro i j hij l hl g hg k hk x b
  apply congrArg (T i).guard
  funext q
  apply Function.update_of_ne
  intro he
  have hOff := hSeparate i j (ne_of_lt hij) q
  exact nativeSourceTapePlacedStage_preserves_unallocated (chart j.succ) (slot j) (T j).circuit
    (slot i q) hOff l hl g hg (he ▸ hk)

private theorem recordedStage_read_preserved {m tape : ℕ} {A : Type*} (ss : List (NativeSourceRecordedStage m tape))
    (read : Qubits tape → A) (hKeep : ∀ s ∈ ss, ∀ a r, read (s.next a r) = read a)
    (p : NativeSourceRecordedStage.Path ss) (a : Qubits tape) (ψ : QState m) :
    read (NativeSourceRecordedStage.outputs ss p a ψ).1 = read a := by
  induction ss generalizing a ψ with
  | nil => rfl
  | cons s ss ih =>
    rcases p with ⟨r,p⟩
    change read (NativeSourceRecordedStage.outputs ss p (s.next a r) (s.state a r ψ)).1 = read a
    rw [ih (fun t ht => hKeep t (List.mem_cons_of_mem _ ht)) p]
    exact hKeep s List.mem_cons_self a r

/-- The complete original raw paths remain distinct after all stages.
Each stage's own recorded value is recoverable from its reserved cells. -/
theorem nativeSourceOrderedCalls_records_distinct (N m tape : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hSeparate : ∀ i j, i ≠ j → ∀ q, slot i q ∉ Set.range (slot j)) (a : Qubits tape) (ψ : QState m) :
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    Function.Injective (fun p => (NativeSourceRecordedStage.outputs ss p a ψ).1) := by
  induction N generalizing a ψ with
  | zero =>
    intro ss p q _
    exact Subsingleton.elim (show Unit from p) (show Unit from q)
  | succ N ih =>
    let W := T 0
    let e := chart (0 : Fin (N+1)).succ
    let b := slot 0
    let s := W.placed e b
    let tail := List.ofFn (fun i : Fin N => (T i.succ).placed (chart i.succ.succ) (slot i.succ))
    change Function.Injective (fun p : NativeSourceRecordedStage.Path (List.ofFn (fun i =>
      (T i).placed (chart i.succ) (slot i))) => (NativeSourceRecordedStage.outputs _ p a ψ).1)
    rw [List.ofFn_succ]
    rintro ⟨r,p⟩ ⟨r',q⟩ h
    change (NativeSourceRecordedStage.outputs tail p (s.next a r) (s.state a r ψ)).1 =
      (NativeSourceRecordedStage.outputs tail q (s.next a r') (s.state a r' ψ)).1 at h
    have hKept (v : NativeSourceRecordedStage m tape) (hv : v ∈ tail) (c : Qubits tape) (z : v.Report) :
        v.next c z ∘ b = c ∘ b := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact (T j.succ).placed_keeps_slice _ _ _ _ b (hSeparate 0 j.succ (Fin.succ_ne_zero j).symm)
    have hFirst (r : s.Report) (p : NativeSourceRecordedStage.Path tail) :
        (NativeSourceRecordedStage.outputs tail p (s.next a r) (s.state a r ψ)).1 ∘ b = W.record r :=
      (recordedStage_read_preserved tail (fun c => c ∘ b) hKept p _ _).trans (W.placed_reads_own_slice e b a r)
    have hr : r = r' := W.distinct ((hFirst r p).symm.trans ((congrArg (fun c => c ∘ b) h).trans (hFirst r' q)))
    subst r'
    have hTail := ih (fun i => live i.succ) (fun i => width i.succ) (fun i => T i.succ)
      (fun i => chart i.succ) (fun i => slot i.succ)
      (fun i j he => hSeparate i.succ j.succ (fun hj => he (Fin.succ_inj.mp hj))) (s.next a r) (s.state a r ψ)
    exact Prod.ext rfl (hTail h)

/-- The complete circuit on the ordered source tape has the original
Born sum through a physical continuation. The phase checks can be
deferred through that continuation while it reads the raw tape. -/
theorem nativeSourceOrderedCalls_event (N m : ℕ) (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (chart : ∀ i : Fin (N+1), Fin (live i) ↪ Fin m)
    (hChart : ∀ i, (T i).input.trans (chart i.succ) = chart i.castSucc)
    (ψ : QState (live 0)) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun i => (T i).seed)
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    let φ := Steane.onRegister (chart 0) ψ
    ∀ (W : Layered (m+tape)) (accept : Qubits (m+tape) → Bool),
      (∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g ≠ some (packetWire m tape j)) →
      (∑ x : Qubits (m+tape), if ss.all (fun s => s.guard x) && accept x then
        ‖runLayered (ss.flatMap NativeSourceRecordedStage.circuit ++ W) (withPacket φ a) x‖^2 else 0) =
        ∑ p : NativeSourceRecordedStage.Path ss, let out := NativeSourceRecordedStage.outputs ss p a φ
          ∑ x, if accept x then ‖runLayered W (withPacket out.2 out.1) x‖^2 else 0 := by
  intro tape slot a ss φ W accept hW
  have hApart (i j : Fin N) := nativeSourceTapeSlice_off width (i := i) (j := j)
  have hReplay := nativeSourceOrderedCalls_replays N m tape live width T chart slot hChart hApart a
    (nativeSourceTapeSeed_slice width (fun i => (T i).seed)) ψ
  have hProtection := nativeSourceOrderedCalls_protect_guards N m tape live width T chart slot hApart
  have hDistinct := nativeSourceOrderedCalls_records_distinct N m tape live width T chart slot hApart a φ
  have hKey (l : List (Instr (m+tape))) (hl : l ∈ W) (g : Instr (m+tape)) (hg : g ∈ l)
      (k : Fin (m+tape)) (hk : historyMixingWire g = some k) (x : Qubits (m+tape)) (b : Bool) :
      Function.update x k b ∘ packetWire m tape = x ∘ packetWire m tape := by
    funext j
    apply Function.update_of_ne
    intro he
    exact hW l hl g hg j (he ▸ hk)
  have hGuard (s : NativeSourceRecordedStage m tape) (hs : s ∈ ss) (l : List (Instr (m+tape))) (hl : l ∈ W)
      (g : Instr (m+tape)) (hg : g ∈ l) (k : Fin (m+tape)) (hk : historyMixingWire g = some k)
      (x : Qubits (m+tape)) (b : Bool) : s.guard (Function.update x k b) = s.guard x := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact congrArg (fun c => (T i).guard (c ∘ slot i)) (hKey l hl g hg k hk x b)
  exact NativeSourceRecordedStage.circuit_event_with_terminal ss a φ hReplay hProtection id hDistinct W accept hGuard hKey

end QSampVerif.HNTest.NativeLabel
