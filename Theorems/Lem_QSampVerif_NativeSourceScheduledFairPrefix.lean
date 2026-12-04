import Theorems.Lem_QSampVerif_NativeSourceScheduledPrepass
import Theorems.Lem_QSampVerif_RSPNativeMarkedScheduledSlot

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open MarkedRuntimeAttempt SourceMarkNativeTicket Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def placedFairCoins (n original rounds K bits diagnosis continuation policy reserved : ℕ) :
    Fin (protectedWidth original rounds bits + K*(bits+bits)) ↪
      Fin (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy+reserved)) :=
  (fairCoins original rounds K bits).trans (initialPlace n original rounds K bits diagnosis continuation policy reserved)

noncomputable def scheduledAfterFair {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let base := baseWidth original rounds modes.length bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    Layered (arenaWidth P.n rounds (base+reserved)) :=
  let base := baseWidth original rounds modes.length bits diagnosis continuation policy
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  Steane.embedCircuit (initialPlace P.n original rounds modes.length bits diagnosis continuation policy reserved)
      (markedTicketTapeCircuit (ticketBank original rounds modes.length bits) d) ++
    programListCircuit M cap time (scheduledMessageLayout (time := time) P rounds base M hWidth)
      (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes)

theorem scheduledCircuit_eq_fair_append {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let e := placedFairCoins P.n original rounds modes.length bits diagnosis continuation policy reserved
    scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth =
      fairTapeCircuit e ++
        scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth := by
  intro reserved e
  simp only [scheduledCircuit,placedCircuit,circuit,scheduledAfterFair,native_embedCircuit_append,
    fairTapeCircuit_embed,placedFairCoins,e,List.append_assoc]
  rfl

/-- With fixed fair input bits, the actual ticket and original message
prepass returns a basis state carrying the same protected assignment. -/
theorem scheduledAfterFair_basis {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let e := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    ∀ a : Qubits (protectedWidth original rounds bits + K*(bits+bits)),
    let input := Steane.replaceBits e (fun _ => false) a
    ∃ y, runLayered (scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy
      C₀ d κ L modes M hWidth) (basisAmplitudes input) = basisAmplitudes y ∧ y ∘ e = a := by
  intro K reserved e a input
  let base := baseWidth original rounds K bits diagnosis continuation policy
  let extra := base+reserved
  let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
  let localFair := fairCoins original rounds K bits
  let localInput := Steane.replaceBits localFair (fun _ => false) a
  let bank := ticketBank original rounds K bits
  let program := scheduledMessageLayout (time := time) P rounds base M hWidth
  have hInput : input ∘ place = localInput := by
    funext k
    by_cases hk : k ∈ Set.range localFair
    · obtain ⟨j,rfl⟩ := hk
      change Steane.replaceBits e (fun _ => false) a (e j) =
        Steane.replaceBits localFair (fun _ => false) a (localFair j)
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
    · have hOff : place k ∉ Set.range e := fun ⟨j,hj⟩ => hk ⟨j,place.injective hj⟩
      exact (Steane.replaceBits_outside e (fun _ => false) a _ hOff).trans
        (Steane.replaceBits_outside localFair (fun _ => false) a k hk).symm
  obtain ⟨sample,hs,hRead⟩ := markedSourceFairArray_basis bank (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits) d hd a
  let sampler := Steane.embedCircuit place (markedTicketTapeCircuit bank d)
  let sampled := Steane.replaceBits place input sample
  have hSample : runLayered sampler (basisAmplitudes input) = basisAmplitudes sampled :=
    Steane.runEmbedded_basis place _ input sample (by rw [hInput]; exact hs)
  have hProtected (j : Fin (width original rounds K bits)) : place j ∉ Set.range program.workspace := by
    rintro ⟨v,hv⟩
    exact program.disjoint (initialInBase original rounds K bits diagnosis continuation policy j) v hv.symm
  have hBlank (i j : _) : sampled ((program.slot i).work j) = false := by
    have hOff : (program.slot i).work j ∉ Set.range place := fun ⟨k,hk⟩ => hProtected k ⟨(i,j),hk.symm⟩
    rw [show sampled ((program.slot i).work j) = input ((program.slot i).work j) from
      Steane.replaceBits_outside place input sample _ hOff]
    exact Steane.replaceBits_outside e (fun _ => false) a _ (fun ⟨k,hk⟩ => hOff ⟨localFair k,hk⟩)
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  obtain ⟨y,hy,hSame,_⟩ := scheduledMessageLayout_basis P rounds base M hWidth words sampled hBlank hTime hCap
  refine ⟨y,?_,?_⟩
  · change runLayered (sampler ++ programListCircuit M cap time program words) (basisAmplitudes input) = _
    rw [show ∀ u v : Layered (arenaWidth P.n rounds extra), runLayered (u++v) (basisAmplitudes input) =
      runLayered v (runLayered u (basisAmplitudes input)) from fun _ _ => List.foldl_append ..,hSample,hy]
  · funext j
    change y (place (localFair j)) = a j
    rw [hSame _ (hProtected (localFair j)),show sampled (place (localFair j)) = sample (localFair j) from
      Steane.replaceBits_inside place input sample (localFair j)]
    exact congrFun hRead j

/-- Every individual prepared fair history is in the actual coherent
prepass, with its original amplitude. The protected fair bits make all
of the initialized workspaces disjoint. -/
theorem scheduledAfterFair_basisFamily {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)
    let e := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    let t := protectedWidth original rounds bits + K*(bits+bits)
    let post := scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∃ record : Qubits t → Qubits area,
      (∀ a, runLayered post (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) = basisAmplitudes (record a)) ∧
      (∀ a, record a ∘ e = a) ∧
      (runLayered prepass (zeroState area) = ∑ a : Qubits t, (uniformFactor ^ t) • basisAmplitudes (record a)) ∧
      ∀ a, runLayered prepass (zeroState area) (record a) = uniformFactor ^ t := by
  intro K reserved area e t post prepass
  classical
  have hPrepare (a : Qubits t) := scheduledAfterFair_basis P original rounds bits diagnosis continuation policy C₀ d κ L
    modes M hWidth hd hTime hCap a
  choose record hRun hRead using hPrepare
  have hAppend : prepass = fairTapeCircuit e ++ post :=
    scheduledCircuit_eq_fair_append P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
  have hCoh : runLayered prepass (zeroState area) = ∑ a : Qubits t, (uniformFactor ^ t) • basisAmplitudes (record a) := by
    calc
      _ = nativeCircuitLinear post (runLayered (fairTapeCircuit e) (zeroState area)) := by
        rw [hAppend, nativeCircuitLinear_apply]
        exact List.foldl_append ..
      _ = ∑ a : Qubits t, nativeCircuitLinear post ((uniformFactor ^ t) • basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) := by
        rw [fairTapeCircuit_basis_sum,map_sum]
      _ = _ := Finset.sum_congr rfl (fun a _ => by rw [map_smul,nativeCircuitLinear_apply,hRun a])
  refine ⟨record,hRun,hRead,hCoh,fun a => ?_⟩
  rw [hCoh, Finset.sum_apply,Finset.sum_eq_single a]
  · simp [basisAmplitudes]
  · intro b _ hb
    have h : record a ≠ record b := fun he => hb ((hRead b).symm.trans ((congrArg (fun z => z ∘ e) he).symm.trans (hRead a)))
    simp [basisAmplitudes,h]
  · simp

/-- The Born mass of any event on an actual scheduled prefix is the
uniform average over its literal independent fair input assignments.
All earlier original reports and the extractor may remain coherent. -/
theorem scheduledPrefix_fair_expectation {cap time privateWidth : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) (t : ℕ) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let fairInBase := (fairCoins original rounds K bits).trans
      (initialInBase original rounds K bits diagnosis continuation policy)
    ∀ (work : Fin rounds → Fin privateWidth ↪ Fin base)
      (_hOff : ∀ i j, fairInBase j ∉ Set.range (work i))
      (formats : ∀ i : Fin rounds, PlacedMarkedFormat i ((work i).trans baseWire))
      (anchors : Fin rounds → Fin 9) (event : Qubits area → Bool),
    let A := fun i => scheduledMarkedAttempt (time := time) P base M hWidth i (formats i).circuit (anchors i)
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let after := scheduledAfterFair (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    let e := placedFairCoins P.n original rounds K bits diagnosis continuation policy reserved
    let ψ := prefixState A prepass t
    (∑ y : Qubits area, if event y then ‖ψ y‖^2 else 0) =
      (2^(protectedWidth original rounds bits + K*(bits+bits)) : ℝ)⁻¹ *
        ∑ a : Qubits (protectedWidth original rounds bits + K*(bits+bits)),
          ∑ y : Qubits area, if event y then ‖runLayered (prefixCircuit A after t)
            (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) y‖^2 else 0 := by
  intro K base W reserved area baseWire fairInBase work hOff formats anchors event A prepass after e ψ
  have hStage (φ : QState area) : runLayered (prefixCircuit A after t) φ =
      runLayered (prefixCircuit A [] t) (runLayered after φ) := by
    rw [prefixCircuit_run_from,prefixCircuit_run_from]
    rfl
  have hPreserve (a : Qubits (protectedWidth original rounds bits + K*(bits+bits))) (y : Qubits area)
      (hy : runLayered (prefixCircuit A after t) (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) y ≠ 0) :
      y ∘ e = a := by
    let input := basisAmplitudes (Steane.replaceBits e (fun _ => false) a)
    let initial := runLayered after input
    obtain ⟨z,hz,hRead⟩ := scheduledAfterFair_basis P original rounds bits diagnosis continuation policy C₀ d κ L
      modes M hWidth hd hTime hCap a
    have hInitial (x : Qubits area) (hx : initial x ≠ 0) : x ∘ e = a := by
      have he : x = z := by
        by_contra hne
        change runLayered after input x ≠ 0 at hx
        rw [show runLayered after input = basisAmplitudes z from hz] at hx
        exact hx (by simp [basisAmplitudes,hne])
      exact he.symm ▸ hRead
    have hComm (b : Qubits (protectedWidth original rounds bits + K*(bits+bits))) :
        markedHistoryFiber (fun x => x ∘ e) b (runLayered (prefixCircuit A [] t) initial) =
        runLayered (prefixCircuit A [] t) (markedHistoryFiber (fun x => x ∘ e) b initial) :=
      scheduledPrefix_baseFiber (time := time) P base M hWidth work fairInBase hOff id b t formats anchors initial
    rw [hStage] at hy
    exact historySupport_of_commutes (prefixCircuit A [] t) (fun x => x ∘ e) (fun a' => a' = a)
      initial hComm hInitial y hy
  have hRun : ψ = runLayered (prefixCircuit A after t) (runLayered (fairTapeCircuit e) (zeroState area)) := by
    change prefixState A prepass t = _
    rw [← prefixCircuit_run A prepass t,prefixCircuit_run_from,prefixCircuit_run_from]
    have hPrepass : prepass = fairTapeCircuit e ++ after :=
      scheduledCircuit_eq_fair_append P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    rw [hPrepass]
    exact congrArg (fun φ => ((List.finRange rounds).take t).foldl (fun ψ i => runLayered ((A i).circuit i) ψ) φ)
      (List.foldl_append ..)
  rw [hRun]
  exact fairTapeCircuit_event e (prefixCircuit A after t) (fun y => y ∘ e) event hPreserve

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
