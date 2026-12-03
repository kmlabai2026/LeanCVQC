import Theorems.Lem_QSampVerif_ProtocolTargetNativeSchedule

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

private theorem targetLiveLookup_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧
      ∀ (request : Str) (live : List Str) (i : ℕ) (hi : i < live.length),
        f request = unary i → g (tup [request,tup live]) = tup [unary i,live[i]] := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  let index := f ∘ field 0
  have hIndex : PolyTimeComputable index := hf.comp (hField 0)
  let packet (w : Str) := lookup (tup [index w,field 1 w])
  have hPacket : PolyTimeComputable packet := hLookup.comp (hIndex.tup2 (hField 1))
  refine ⟨fun w => tup [index w,packet w],hIndex.tup2 hPacket,?_⟩
  intro request live i hi hRequest
  let w := tup [request,tup live]
  have hIndex' : index w = unary i := (congrArg f (hF 0 ![request,tup live])).trans hRequest
  change tup [index w,lookup (tup [index w,field 1 w])] = _
  rw [hIndex',show field 1 w = tup live from hF 1 ![request,tup live],hl _ _ hi]

/-- Select the current H operand from the changing logical packet table.
Its logical index stays fixed even when its physical endpoint changes. -/
theorem targetHadamardLiveLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
      (live : List Str) (hLive : q.val < live.length), (compiledTargetWord lam C)[i] = .h q →
      f (tup [tup [commonInput lam C,unary i.val],tup live]) = tup [unary q.val,live[q.val]] := by
  obtain ⟨schedule,hSchedule,hs⟩ := targetHadamardSchedule_polytime
  obtain ⟨wire,hWire,hw⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨f,hf,h⟩ := targetLiveLookup_polytime (hWire.comp hSchedule)
  refine ⟨f,hf,?_⟩
  intro lam C i q live hLive hGate
  apply h _ _ _ hLive
  change wire (schedule (tup [commonInput lam C,unary i.val])) = _
  rw [hs lam C i q hGate]
  exact hw ![unary q.val,unary (targetInstructionRosterBase lam C i.val)]

/-- Select the current terminal packet by its original output ordinal,
including permutations and omissions in the target output list. -/
theorem targetTerminalLiveLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C (i : Fin (targetTerminalWires lam C).length) (live : List Str)
      (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
      f (tup [tup [commonInput lam C,unary i.val],tup live]) =
        tup [unary ((targetTerminalWires lam C)[i]).val,live[((targetTerminalWires lam C)[i]).val]] := by
  obtain ⟨outputs,hOutputs,ho⟩ := targetTerminalWires_polytime
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let wire (w : Str) := lookup (tup [pair 1 w,outputs (pair 0 w)])
  have hWire : PolyTimeComputable wire := hLookup.comp ((hPair 1).tup2 (hOutputs.comp (hPair 0)))
  obtain ⟨f,hf,h⟩ := targetLiveLookup_polytime hWire
  refine ⟨f,hf,?_⟩
  intro lam C i live hLive
  let x := commonInput lam C
  let w := tup [x,unary i.val]
  refine h w live ((targetTerminalWires lam C)[i]).val hLive ?_
  change lookup (tup [pair 1 w,outputs (pair 0 w)]) = _
  rw [show pair 1 w = unary i.val from hP 1 ![x,unary i.val],show pair 0 w = x from hP 0 ![x,unary i.val],
    ho,wireList,hl _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
  rfl

end QSampVerif
