import Theorems.Lem_QSampVerif_NativeSourcePrepassLayout
import Theorems.Lem_QSampVerif_RSPIndependentMarkedMessagePrepass

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The literal first and second scheduled messages read the same
protected coin and ticket addresses used by the later formatter. -/
def scheduledWords (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ)
    (modes : List RSPComputationMode) :
    Fin (2*rounds) → Template (baseWidth original rounds modes.length bits diagnosis continuation policy) :=
  let K := modes.length
  let e := initialInBase original rounds K bits diagnosis continuation policy
  independentMarkedScheduledWords ((originalCoins original rounds K bits).trans e) C₀ d κ L bits modes
    ((marks original rounds K bits).trans e) ((families original rounds K bits).trans e)
    (fun i => (diagnosisCoins original rounds K bits i).trans e)

noncomputable def scheduledCircuit {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let base := baseWidth original rounds modes.length bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    Layered (arenaWidth P.n rounds (base+reserved)) :=
  let base := baseWidth original rounds modes.length bits diagnosis continuation policy
  let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
  placedCircuit P.n original rounds modes.length bits diagnosis continuation policy reserved d ++
    programListCircuit M cap time (scheduledMessageLayout (time := time) P rounds base M hWidth)
      (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes)

private theorem scheduledCircuit_workspace_ready {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds K bits diagnosis continuation policy d : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let A := scheduledMessageLayout (time := time) P rounds base M hWidth
    ∀ x : Qubits area, runLayered (placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d)
      (zeroState area) x ≠ 0 → ∀ i j, x ((A.slot i).work j) = false := by
  intro base reserved area A x hx i j
  apply placedCircuit_blank P.n original rounds K bits diagnosis continuation policy reserved d x _ hx
  rintro ⟨k,hk⟩
  exact A.disjoint (initialInBase original rounds K bits diagnosis continuation policy k) (i,j) hk

/-- Putting the actual message programs after the physical fair sampler
leaves every protected seed and prepass ticket address unchanged. -/
theorem scheduledCircuit_occupied {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base + reserved
    let area := arenaWidth P.n rounds extra
    let init := placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ y : Qubits area, runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy
      C₀ d κ L modes M hWidth) (zeroState area) y ≠ 0 →
    ∃ x, runLayered init (zeroState area) x ≠ 0 ∧ y ∘ place = x ∘ place := by
  intro K base reserved extra area init place y hy
  let A := scheduledMessageLayout (time := time) P rounds base M hWidth
  let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
  have hInput (j : Fin (width original rounds K bits)) : place j = A.source (initialInBase original rounds K bits diagnosis continuation policy j) := rfl
  have hBlank := scheduledCircuit_workspace_ready (time := time) P original rounds K bits diagnosis continuation policy d M hWidth
  have hRun : runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth)
      (zeroState area) = runLayered (programListCircuit M cap time A words) (runLayered init (zeroState area)) :=
    List.foldl_append ..
  rw [hRun] at hy
  obtain ⟨x,hx,hSame,_⟩ := scheduledMessageLayout_support P rounds base M hWidth words
    (runLayered init (zeroState area)) hBlank hTime hCap y hy
  refine ⟨x,hx,funext fun j => ?_⟩
  apply hSame
  rintro ⟨k,hk⟩
  exact A.disjoint (initialInBase original rounds K bits diagnosis continuation policy j) k ((hInput j).symm.trans hk.symm)

/-- After the actual message prepass, every occupied branch still reads
the original fair mark and family tape on its physical banks. -/
theorem scheduledCircuit_records {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let area := arenaWidth P.n rounds (base+reserved)
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    ∀ y : Qubits area, runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy
      C₀ d κ L modes M hWidth) (zeroState area) y ≠ 0 →
    let v := y ∘ place
    let tape := (tapeLayout original rounds K bits).read v
    (∀ i, v (marks original rounds K bits i) = tape.marks i) ∧
      ∀ i j, v (families original rounds K bits (i,j)) = decide (sourceDefectFamilyIndex (tape.families i) = j) := by
  intro K base reserved area place y hy v tape
  obtain ⟨x,hx,hSame⟩ := scheduledCircuit_occupied P original rounds bits diagnosis continuation policy C₀ d κ L
    modes M hWidth hTime hCap y hy
  change v = x ∘ place at hSame
  let HasRecords (u : Qubits (width original rounds K bits)) : Prop :=
    let records := (tapeLayout original rounds K bits).read u
    (∀ i, u (marks original rounds K bits i) = records.marks i) ∧
      ∀ i j, u (families original rounds K bits (i,j)) = decide (sourceDefectFamilyIndex (records.families i) = j)
  have h : HasRecords (x ∘ place) :=
    placedCircuit_records P.n original rounds K bits diagnosis continuation policy reserved d hd x hx
  exact (congrArg HasRecords hSame).mpr h

/-- The physical fair sampler and the literal original message programs
install the correct first and second input packets on every occupied branch. -/
theorem scheduledCircuit_messages {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, ∃ M : TM2ComputableInPolyTime (id : Str → Str) id f,
    ∃ alphabet : ∀ r, Fintype (M.tm.Γ r),
    letI := alphabet
    ∀ (P : Prover) (original rounds bits diagnosis continuation policy C₀ d κ L cap time : ℕ)
      (modes : List RSPComputationMode) (hWidth : P.size ≤ 2*cap),
    1 ≤ C₀ → 0 < d → d ≤ modes.length →
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let words := scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes
    (∀ i, M.time.eval (words i).length ≤ time) → (∀ i, (words i).length + time * pushMax M.tm.m ≤ cap) →
    ∀ y : Qubits area, runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy
      C₀ d κ L modes M hWidth) (zeroState area) y ≠ 0 →
    let v := y ∘ place
    let tape := (tapeLayout original rounds K bits).read v
    ∀ (i : Fin rounds) (b : Bool),
    let ports := scheduledPorts (time := time) P base M hWidth i b
    let msg := independentMarkedStaticMessage S κ L bits C₀ d (2*i.val+b.toNat) modes
      (List.ofFn (v ∘ originalCoins original rounds K bits)) reference tape (v ∘ diagnosisCoins original rounds K bits i)
    ∀ j, (y ∘ arenaTail P.n rounds extra ∘ ports.tape) (ports.bank.input j) = (padEnc msg).getD j.val false := by
  obtain ⟨f,M,alphabet,hM⟩ := independentMarkedMessagePrepass hS reference
  letI := alphabet
  refine ⟨f,M,alphabet,?_⟩
  intro P original rounds bits diagnosis continuation policy C₀ d κ L cap time modes hWidth hC hd hK
    K base W reserved extra area place words hTime hCap y hy v tape i b ports msg j
  let seed := initialInBase original rounds K bits diagnosis continuation policy
  let A := scheduledMessageLayout (time := time) P rounds base M hWidth
  let init := placedCircuit P.n original rounds K bits diagnosis continuation policy reserved d
  have hRecords := scheduledCircuit_records P original rounds bits diagnosis continuation policy C₀ d κ L
    modes M hWidth hK hTime hCap y hy
  have hReady := scheduledCircuit_workspace_ready (time := time) P original rounds K bits diagnosis continuation policy d M hWidth
  have hRun : runLayered (scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth)
      (zeroState area) = runLayered (programListCircuit M cap time A words) (runLayered init (zeroState area)) :=
    List.foldl_append ..
  rw [hRun] at hy
  exact hM P rounds cap time original base hWidth C₀ d κ L bits modes ((originalCoins original rounds K bits).trans seed)
    ((marks original rounds K bits).trans seed) ((families original rounds K bits).trans seed)
    (fun i => (diagnosisCoins original rounds K bits i).trans seed) hC hd hK hTime hCap
    (runLayered init (zeroState area)) hReady y hy tape hRecords.1 hRecords.2 i b j

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
