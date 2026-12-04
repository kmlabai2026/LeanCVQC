import Theorems.Lem_QSampVerif_NativeSourceScheduledClean
import Theorems.Lem_QSampVerif_NativeReplySpectatorAmplitude
import Theorems.Lem_QSampVerif_NativeSourceFormatWords

set_option autoImplicit false
set_option maxRecDepth 7700
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Each basis in the actual message prepass has a valid seed and
the initialized geometry needed by the entire chronological replay. -/
theorem scheduledCircuit_initialHistory {cap time : ℕ} {f : Str → Str} (P : Prover)
    (original rounds bits diagnosis continuation policy C₀ d κ L : ℕ) (modes : List RSPComputationMode)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)] (hWidth : P.size ≤ 2*cap)
    (hd : d ≤ modes.length)
    (hTime : ∀ i, M.time.eval (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length ≤ time)
    (hCap : ∀ i, (scheduledWords original rounds bits diagnosis continuation policy C₀ d κ L modes i).length +
      time * pushMax M.tm.m ≤ cap) :
    let K := modes.length
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let W := Padded.width M.toTM2ComputableAux cap time
    let reserved := (2*rounds)*(W+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let tail := arenaTail P.n rounds extra
    let place := initialPlace P.n original rounds K bits diagnosis continuation policy reserved
    let bank := formatPlace P.n original rounds K bits diagnosis continuation policy reserved
    let prepass := scheduledCircuit (time := time) P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
    ∀ (x : Qubits area) (msg : Fin rounds → Bool → Str),
    runLayered prepass (zeroState area) x ≠ 0 →
    (∀ (i : Fin rounds) (b : Bool), let ports := scheduledPorts (time := time) P base M hWidth i b
      ∀ j, x (tail (ports.tape (ports.bank.input j))) = (padEnc (msg i b)).getD j.val false) →
    validTape (original := original) (rounds := rounds) (K := K) (bits := bits) (x ∘ place) ∧
      (∀ j, x (arenaCore P.n rounds extra j) = false) ∧
      (∀ i j, x (bank i j) = false) ∧
      (∀ i j, x (attemptPlacement P.n rounds extra i j) = false) ∧
      ∀ (i : Fin rounds) (b : Bool), (scheduledPorts (time := time) P base M hWidth i b).Prepared rounds (msg i b) x := by
  intro K base W reserved extra area tail place bank prepass x msg hx hInput
  let layout := scheduledMessageLayout (time := time) P rounds base M hWidth
  let baseWire := markedFormatterBaseWire P.n rounds base reserved
  have hBlank (j : Fin area) (hj : j ∉ Set.range place) (hWork : j ∉ Set.range layout.workspace) : x j = false := by
    by_contra h
    exact hx (scheduledCircuit_blank P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth
      j hj hWork x (Bool.eq_true_of_not_eq_false h))
  have hWorkTail : ∀ j : Fin (2*rounds) × Fin W, layout.workspace j ∈ Set.range tail := by
    rintro ⟨i,j⟩
    exact ⟨_,rfl⟩
  have hSeedTail (j : Fin (width original rounds K bits)) : place j ∈ Set.range tail :=
    ⟨coreWire base reserved (initialInBase original rounds K bits diagnosis continuation policy j),rfl⟩
  have hNoTail (j : Fin area) (h : ∀ k, tail k ≠ j) : x j = false := by
    apply hBlank j
    · rintro ⟨u,hu⟩
      obtain ⟨v,hv⟩ := hSeedTail u
      exact h v (hv.trans hu)
    · rintro ⟨u,hu⟩
      obtain ⟨v,hv⟩ := hWorkTail u
      exact h v (hv.trans hu)
  have hBase (u : Fin base) (hu : u ∉ Set.range (initialInBase original rounds K bits diagnosis continuation policy)) :
      x (baseWire u) = false := hBlank _ (fun ⟨v,hv⟩ => hu ⟨v,baseWire.injective hv⟩)
        (fun ⟨v,hv⟩ => layout.disjoint u v hv.symm)
  have hReserved (i : Fin rounds) (b : Bool)
      (u : Fin (programSlotWidth (markedOriginalStep P (2*i.val+b.toNat)) W)) (hu : W ≤ u.val) :
      x (tail (scheduledProgramSlot P base W i b u)) = false := by
    apply hBlank _ _ (scheduledSlot_afterWork_off_workspace (time := time) P rounds base M hWidth i b u hu)
    rintro ⟨j,hj⟩
    have he := congrArg Fin.val (tail.injective hj)
    change (initialInBase original rounds K bits diagnosis continuation policy j).val = (scheduledProgramSlot P base W i b u).val at he
    have hLarge := scheduledProgramSlot_afterPrefix P base W i b u
    have hSmall := (initialInBase original rounds K bits diagnosis continuation policy j).isLt
    change base ≤ (scheduledProgramSlot P base W i b u).val at hLarge
    change (initialInBase original rounds K bits diagnosis continuation policy j).val < base at hSmall
    omega
  refine ⟨scheduledCircuit_records P original rounds bits diagnosis continuation policy C₀ d κ L modes M hWidth hd hTime hCap x hx,
    ?_,?_,?_,?_⟩
  · intro j
    apply hNoTail
    intro u hu
    have hv : P.n+326*rounds+u.val = j.val := congrArg Fin.val hu
    omega
  · intro i j
    exact hBase (formatInBase original rounds K bits diagnosis continuation policy i j)
      (fun ⟨u,hu⟩ => initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy i u ⟨j,hu.symm⟩)
  · intro i j
    exact hNoTail _ (fun u hu => arenaTail_off_attempt P.n rounds extra i u ⟨j,hu.symm⟩)
  · intro i b
    refine ⟨hInput i b,fun j => ?_,fun j => ?_⟩
    · let s := markedOriginalStep P (2*i.val+b.toNat)
      let u := coreWire (W+(s.inW.length+4)) s.outW.length (packetWire W (s.inW.length+4) j)
      exact hReserved i b u (show W ≤ W+j.val by omega)
    · let s := markedOriginalStep P (2*i.val+b.toNat)
      let u := packetWire (W+(s.inW.length+4)) s.outW.length j
      exact hReserved i b u (show W ≤ W+(s.inW.length+4)+j.val by omega)

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
