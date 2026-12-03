import Theorems.Lem_QSampVerif_RSPNativeMarkedFreshWork

set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout
open scoped Classical Matrix

private theorem embed_historyFiber {m k : ℕ} {H : Type*} [DecidableEq H]
    (read : Qubits m → H) (h : H) (e : Fin k ↪ Fin m) (program : Layered k)
    (hRead : ∀ x y, read (Steane.replaceBits e x y) = read x) (ψ : QState m) :
    markedHistoryFiber read h (runLayered (Steane.embedCircuit e program) ψ) =
      runLayered (Steane.embedCircuit e program) (markedHistoryFiber read h ψ) := by
  funext x
  by_cases hx : read x = h
  · unfold markedHistoryFiber
    rw [if_pos hx,Steane.runEmbedded_apply,Steane.runEmbedded_apply]
    congr 1
    funext y
    rw [hRead,if_pos hx]
  · unfold markedHistoryFiber
    rw [if_neg hx,Steane.runEmbedded_apply]
    simp only [hRead,if_neg hx,Steane.runLayered_zero]

/-- The physical state immediately before the original second reply. -/
noncomputable def beforeSecond {n N extra : ℕ} (A : MarkedRuntimeAttempt n N extra) (i : Fin N)
    (ψ : QState (arenaWidth n N extra)) : QState (arenaWidth n N extra) :=
  runLayered (placedCircuit (extra := extra) i A.second A.anchor)
    (runLayered A.formatRecord (runLayered (A.firstPorts.circuit N) ψ))

/-- All operations between the prepared input and the second original
reply commute with projecting a protected external register. -/
theorem beforeSecond_historyFiber {n N extra : ℕ} {W H : Type*} [DecidableEq H]
    (A : MarkedRuntimeAttempt n N extra) (i : Fin N) (wire : W → Fin (arenaWidth n N extra))
    (read : (W → Bool) → H) (h : H)
    (hFirst : ∀ j, wire j ∉ Set.range (A.firstPorts.placement N))
    (hKeep : ∀ j, wire j ∉ Set.range (attemptPlacement n N extra i))
    (hFormat : ∀ l ∈ A.formatRecord, ∀ g ∈ l, ∀ u,
      historyMixingWire g = some u → ∀ j, wire j ≠ u) (ψ : QState (arenaWidth n N extra)) :
    let inspect (x : Qubits (arenaWidth n N extra)) := read (x ∘ wire)
    markedHistoryFiber inspect h (A.beforeSecond i ψ) = A.beforeSecond i (markedHistoryFiber inspect h ψ) := by
  intro inspect
  have hOff {k : ℕ} (e : Fin k ↪ Fin (arenaWidth n N extra)) (he : ∀ j, wire j ∉ Set.range e)
      (x : Qubits (arenaWidth n N extra)) (y : Qubits k) : inspect (Steane.replaceBits e x y) = inspect x := by
    apply congrArg read
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (he j)
  have hFmt (l : List (Instr (arenaWidth n N extra))) (hl : l ∈ A.formatRecord)
      (g : Instr (arenaWidth n N extra)) (hg : g ∈ l) (u : Fin (arenaWidth n N extra))
      (hu : historyMixingWire g = some u) (x : Qubits (arenaWidth n N extra)) (b : Bool) :
      inspect (Function.update x u b) = inspect x := by
    apply congrArg read
    funext j
    exact Function.update_of_ne (hFormat l hl g hg u hu j) b x
  unfold beforeSecond MarkedReplyPorts.circuit placedCircuit
  rw [embed_historyFiber inspect h _ _ (hOff _ hKeep),
    runLayered_historyFiber inspect h _ hFmt,
    embed_historyFiber inspect h _ _ (hOff _ hFirst)]

/-- The actual four-stage marked operation commutes with measuring any
older protected record. The original first/second reply banks and the
fresh local attempt register are disjoint from that record. Formatting
may read it as a control. -/
theorem circuit_historyFiber {n N extra : ℕ} {W H : Type*} [DecidableEq H]
    (A : MarkedRuntimeAttempt n N extra) (i : Fin N) (wire : W → Fin (arenaWidth n N extra))
    (read : (W → Bool) → H) (h : H)
    (hFirst : ∀ j, wire j ∉ Set.range (A.firstPorts.placement N))
    (hSecond : ∀ j, wire j ∉ Set.range (A.secondPorts.placement N))
    (hKeep : ∀ j, wire j ∉ Set.range (attemptPlacement n N extra i))
    (hFormat : ∀ l ∈ A.formatRecord, ∀ g ∈ l, ∀ u,
      historyMixingWire g = some u → ∀ j, wire j ≠ u) (ψ : QState (arenaWidth n N extra)) :
    let inspect (x : Qubits (arenaWidth n N extra)) := read (x ∘ wire)
    markedHistoryFiber inspect h (runLayered (A.circuit i) ψ) =
      runLayered (A.circuit i) (markedHistoryFiber inspect h ψ) := by
  intro inspect
  rw [circuit_run,circuit_run]
  change markedHistoryFiber inspect h (runLayered (A.secondPorts.circuit N) (A.beforeSecond i ψ)) =
    runLayered (A.secondPorts.circuit N) (A.beforeSecond i (markedHistoryFiber inspect h ψ))
  unfold MarkedReplyPorts.circuit
  have hOff (x : Qubits (arenaWidth n N extra)) (y : Qubits (n + A.secondPorts.tapeWidth + A.second.outW.length)) :
      inspect (Steane.replaceBits (A.secondPorts.placement N) x y) = inspect x := by
    apply congrArg read
    funext j
    exact Steane.replaceBits_outside _ _ _ _ (hSecond j)
  rw [embed_historyFiber inspect h _ _ hOff, beforeSecond_historyFiber A i wire read h hFirst hKeep hFormat ψ]

/-- The branch amplitude from projecting the actual attempt readout
immediately after each native operation. The requested history is
fixed on both sides of a later density term. -/
noncomputable def measuredHistoryState {n N extra : ℕ} {H : Type*} [DecidableEq H]
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (read : ℕ → Qubits (arenaWidth n N extra) → H) (record : ℕ → H) :
    ℕ → QState (arenaWidth n N extra)
  | 0 => prefixState A prepass 0
  | i+1 => if hi : i < N then markedHistoryFiber (read i) (record i)
      (runLayered ((A ⟨i,hi⟩).circuit ⟨i,hi⟩) (measuredHistoryState A prepass read record i))
    else 0

/-- When each physical stage preserves older measured fibers, iterative
projection and deferred measurement of the complete protected transcript have the
same physical state. This equality includes every live quantum wire. -/
theorem measuredHistoryState_eq_fiber_of_commutation {n N extra : ℕ} {H : Type*} [DecidableEq H]
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (read : ℕ → Qubits (arenaWidth n N extra) → H) (record : ℕ → H)
    (hStage : ∀ (i : Fin N) k, k < i.val → ∀ φ,
      markedHistoryFiber (read k) (record k) (runLayered ((A i).circuit i) φ) =
        runLayered ((A i).circuit i) (markedHistoryFiber (read k) (record k) φ))
    (count : ℕ) (hCount : count ≤ N) :
    measuredHistoryState A prepass read record count =
      markedHistoryFiber (fun x => (List.range count).map (fun k => read k x)) ((List.range count).map record)
        (prefixState A prepass count) := by
  induction count with
  | zero =>
    funext x
    simp only [measuredHistoryState,markedHistoryFiber,List.range_zero,List.map_nil,if_true]
  | succ count ih =>
    have hi : count < N := Nat.lt_of_succ_le hCount
    let i : Fin N := ⟨count,hi⟩
    have hOld := ih hi.le
    let earlier (x : Qubits (arenaWidth n N extra)) := (List.range count).map (fun k => read k x)
    let old := (List.range count).map record
    let C := (A i).circuit i
    have hInter (ks : List ℕ) (hks : ∀ k ∈ ks, k < i.val) (φ : QState (arenaWidth n N extra)) :
        markedHistoryFiber (fun x => ks.map (fun k => read k x)) (ks.map record) (runLayered C φ) =
          runLayered C (markedHistoryFiber (fun x => ks.map (fun k => read k x)) (ks.map record) φ) := by
      induction ks generalizing φ with
      | nil =>
        have hEmpty (χ : QState (arenaWidth n N extra)) :
            markedHistoryFiber (fun _ => ([] : List H)) [] χ = χ := by
          funext x
          simp [markedHistoryFiber]
        simp only [List.map_nil,hEmpty]
      | cons k ks ih =>
        have hTail : ∀ j ∈ ks, j < i.val := fun j hj => hks j (List.mem_cons_of_mem _ hj)
        have hHead := hStage i k (hks k (List.mem_cons_self ..))
        have hCons (χ : QState (arenaWidth n N extra)) :
            markedHistoryFiber (fun x => (k::ks).map (fun j => read j x)) ((k::ks).map record) χ =
              markedHistoryFiber (read k) (record k)
                (markedHistoryFiber (fun x => ks.map (fun j => read j x)) (ks.map record) χ) := by
          funext x
          simp only [markedHistoryFiber,List.map_cons,List.cons.injEq,ite_and]
        rw [hCons, ih hTail, hHead, ← hCons]
    simp only [measuredHistoryState,dif_pos hi]
    rw [hOld, ← hInter (List.range count) (fun _ hk => List.mem_range.mp hk),
      prefixState_succ A prepass count hi]
    funext x
    simp only [markedHistoryFiber,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    have hLists : earlier x ++ [read count x] = old ++ [record count] ↔
        earlier x = old ∧ read count x = record count := by
      constructor
      · intro eq
        have rev := congrArg List.reverse eq
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.cons.injEq] at rev
        exact ⟨List.reverse_inj.mp rev.2,rev.1⟩
      · rintro ⟨hp,hr⟩
        rw [hp,hr]
    change (if read count x = record count then if earlier x = old then _ else 0 else 0) =
      if earlier x ++ [read count x] = old ++ [record count] then _ else 0
    simp only [hLists,ite_and]
    by_cases hp : earlier x = old <;> by_cases hr : read count x = record count <;> simp [C,i,hp,hr]


/-- On the checked record-isolated arena, iterative raw projection and
deferred measurement of the complete protected transcript have the
same physical state. This equality includes every live quantum wire. -/
theorem measuredHistoryState_eq_fiber {n N extra : ℕ} {H : Type*} [DecidableEq H]
    (A : Fin N → MarkedRuntimeAttempt n N extra) (prepass : Layered (arenaWidth n N extra))
    (read : ℕ → Qubits (arenaWidth n N extra) → H) (record : ℕ → H)
    (hStage : ∀ (i : Fin N) k, k < i.val → ∀ l ∈ (A i).circuit i, ∀ g ∈ l, ∀ j,
      historyMixingWire g = some j → ∀ x b, read k (Function.update x j b) = read k x)
    (count : ℕ) (hCount : count ≤ N) :
    measuredHistoryState A prepass read record count =
      markedHistoryFiber (fun x => (List.range count).map (fun k => read k x)) ((List.range count).map record)
        (prefixState A prepass count) := by
  apply measuredHistoryState_eq_fiber_of_commutation A prepass read record _ count hCount
  intro i k hk φ
  exact runLayered_historyFiber (read k) (record k) _ (hStage i k hk) φ

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt
