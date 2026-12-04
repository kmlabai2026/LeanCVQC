import Theorems.Lem_QSampVerif_RSPNativeMarkedFormatterComposition

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout
open MarkedRuntimeAttempt Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Agreement outside a current scheduled attempt preserves the seed
and all earlier raw replies, signed outcomes, and compiled counter wires. -/
theorem scheduledPriorReadouts_agree {rounds cap time privateWidth : ℕ} {f : Str → Str} {U : Type*}
    (P : Prover) (base : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ r, Fintype (M.tm.Γ r)]
    (hWidth : P.size ≤ 2*cap) (i : Fin rounds) (work : Fin privateWidth ↪ Fin base)
    (seed : U → Fin base) (hSeed : ∀ j, seed j ∉ Set.range work) (clip : ℕ) :
    let reserved := (2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    let extra := base+reserved
    let area := arenaWidth P.n rounds extra
    let baseWire := markedFormatterBaseWire P.n rounds base reserved
    let bank := work.trans baseWire
    let e := attemptPlacement P.n rounds extra i
    ∀ (formats : Fin rounds → Layered area) (anchor : Fin rounds → Fin 9),
    let A := fun j => scheduledMarkedAttempt (time := time) P base M hWidth j (formats j) (anchor j)
    ∀ x y : Qubits area,
    (∀ j, j ∉ Set.range e → j ∉ Set.range bank → j ∉ Set.range ((A i).firstPorts.placement rounds) →
      j ∉ Set.range ((A i).secondPorts.placement rounds) → y j = x j) →
    y ∘ baseWire ∘ seed = x ∘ baseWire ∘ seed ∧
      ∀ t < i.val, rawReply A clip y t = rawReply A clip x t ∧ goodHistoryRead y t = goodHistoryRead x t ∧
        ∀ w : NativeMarkedOutcome.Wire, w ≠ .good → outcomeRead y w t = outcomeRead x w t := by
  intro reserved extra area baseWire bank e formats anchor A x y hSame
  have hReadSeed : y ∘ baseWire ∘ seed = x ∘ baseWire ∘ seed := by
    funext j
    apply hSame
    · exact arenaTail_off_attempt P.n rounds extra i (coreWire base reserved (seed j))
    · rintro ⟨k,hk⟩
      exact hSeed j ⟨k,baseWire.injective hk⟩
    · exact scheduledPorts_off_formatterBase (time := time) P base M hWidth i false (seed j)
    · exact scheduledPorts_off_formatterBase (time := time) P base M hWidth i true (seed j)
  refine ⟨hReadSeed,fun t ht => ?_⟩
  have hRound : t < rounds := ht.trans i.isLt
  let old : Fin rounds := ⟨t,hRound⟩
  have hBefore : old < i := ht
  have hDifferent : old ≠ i := hBefore.ne
  have hReadAux (w : Fin (NativeMarkedKeepLayout.width P.n)) (hw : w ∉ Set.range (proverCore P.n)) :
      y (attemptPlacement P.n rounds extra old w) = x (attemptPlacement P.n rounds extra old w) := by
    apply hSame
    · exact attemptPlacement_aux_off_other hDifferent.symm w hw
    · rintro ⟨k,hk⟩
      exact arenaTail_off_attempt P.n rounds extra old (coreWire base reserved (work k)) ⟨w,hk.symm⟩
    · exact (A i).firstPorts.placement_off_aux old w hw
    · exact (A i).secondPorts.placement_off_aux old w hw
  have hReadReply (b : Bool) (j : Fin (markedOriginalStep P (2*old.val+b.toNat)).outW.length) :
      let ports := scheduledPorts (time := time) P base M hWidth old b
      y (arenaTail P.n rounds extra (ports.report j)) = x (arenaTail P.n rounds extra (ports.report j)) := by
    intro ports
    apply hSame
    · exact arenaTail_off_attempt P.n rounds extra i (ports.report j)
    · rintro ⟨k,hk⟩
      exact scheduledReport_off_formatterBase (time := time) P base M hWidth old b j ⟨work k,hk⟩
    · exact scheduledRawReport_off_placedReply (time := time) P base M hWidth old i b false
        (fun h => hDifferent (congrArg Prod.fst h)) j
    · exact scheduledRawReport_off_placedReply (time := time) P base M hWidth old i b true
        (fun h => hDifferent (congrArg Prod.fst h)) j
  refine ⟨?_,?_,fun w hw => ?_⟩
  · simp only [rawReply,dif_pos hRound]
    apply Prod.ext
    · exact congrArg (fun bits => (List.ofFn bits).take clip) (funext (hReadReply false))
    · exact congrArg (fun bits => (List.ofFn bits).take clip) (funext (hReadReply true))
  · simp only [goodHistoryRead,dif_pos hRound]
    exact hReadAux (kept P.n).history (fun ⟨k,hk⟩ => (kept P.n).historyOffData ⟨regularTagInputWire P.n k,hk⟩)
  · simp only [outcomeRead,dif_pos hRound]
    exact hReadAux (outcome P.n w) (fun ⟨k,hk⟩ => (kept P.n).outcomeOff w hw ⟨regularTagInputWire P.n k,hk⟩)

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
