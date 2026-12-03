import Theorems.Lem_QSampVerif_ProtocolCCZTypedUseSteps

set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity TrapCode PauliBinary HonestSourceEval UnaryTupleArithmetic

private theorem nativeCCZApplyStaticPatch_polytime {reads writes : ℕ} {check : Str → Str}
    (hCheck : PolyTimeComputable check) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)
      (s : NativeCCZKeyState v) (context : Str) (patch : Option (RegisterKeys v writes)), s.pads.length = ambient →
      check (tup [context,nativePacketKeys (P.readKeys s)]) = encOpt (patch.map nativePacketKeys) →
      f (P.input context s) = encOpt ((P.applyPatch s patch).map
        (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let adapted (w : Str) := check (tup [field 0 w,field 1 w])
  have hAdapted : PolyTimeComputable adapted := hCheck.comp ((hField 0).tup2 (hField 1))
  obtain ⟨f,hf,h⟩ := nativeCCZApplyTypedPatch_polytime (reads := reads) (writes := writes) hAdapted
  refine ⟨f,hf,?_⟩
  intro v ambient roster P s context patch hLen hAt
  let keys := nativePacketKeys (P.readKeys s)
  let output := nativePacketKeys (P.writeKeys s)
  have hAdaptedAt : adapted (tup [context,keys,output]) = encOpt (patch.map nativePacketKeys) := by
    let w := tup [context,keys,output]
    change check (tup [field 0 w,field 1 w]) = _
    rw [show field 0 w = context from hF 0 ![context,keys,output],show field 1 w = keys from hF 1 ![context,keys,output]]
    exact hAt
  have hRun := h P.read P.readOrigin P.write P.writeOrigin s context patch hLen hAdaptedAt
  change f (P.input context s) = _ at hRun
  rw [hRun]
  simp only [NativeCCZPlacedUse.applyPatch,Option.map_map,Function.comp_def]

/-- The outer encoder and decoder transport the actual physical packet
keys. Their gate-only command returns no bits used by the verifier. -/
theorem nativeCCZStaticCliffordStep_polytime {update : ∀ v, RegisterKeys v 42 → RegisterKeys v 42}
    (hUpdate : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ {v : ℕ} (keys : RegisterKeys v 42),
      f (tup [unary (3*7^v),nativePacketKeys keys]) = nativePacketKeys (update v keys)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 42 42 ambient roster)
        (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str), s.pads.length = ambient →
        f (P.input (cczStaticReplyContext π raw) s) =
          encOpt ((P.applyPatch s (some (update v (P.readKeys s)))).map
            (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := @nativeCCZStaticCliffordReply_polytime update hUpdate
  obtain ⟨f,hf,h⟩ := nativeCCZApplyStaticPatch_polytime (reads := 42) (writes := 42) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw hLen
  let newKeys := update v (P.readKeys s)
  let context := cczStaticReplyContext π raw
  have hc' : check (tup [context,nativePacketKeys (P.readKeys s)]) = encOpt ((some newKeys).map nativePacketKeys) :=
    hc π (P.readKeys s) raw
  exact h P s context (some newKeys) hLen hc'

open Classical in
noncomputable def nativeCCZAuthenticatedSyndromeKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 78) (raw : Str) : Option (RegisterKeys v 42) :=
  if 36*(3*7^v) ≤ raw.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys))
      (syndromeRawPackets (fun i => raw.getD i.val false)) then some (syndromeDataKeys (runSyndromeKeys keys)) else none

/-- Check all original syndrome ancillas and keep the post-CNOT masks
for the 42 surviving data packets on acceptance. -/
theorem nativeCCZStaticSyndromeStep_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 78 42 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str), s.pads.length = ambient →
      f (P.input (cczStaticReplyContext π raw) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (P.readKeys s) raw)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZStaticSyndromeReply_polytime
  obtain ⟨f,hf,h⟩ := nativeCCZApplyStaticPatch_polytime (reads := 78) (writes := 42) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw hLen
  refine h P s (cczStaticReplyContext π raw) _ hLen ?_
  rw [hc]
  unfold nativeCCZAuthenticatedSyndromeKeys
  split <;> rfl

/-- A decoder H has two measured input packets and one actual surviving
resource packet. Only that recipient's pad changes on acceptance. -/
theorem nativeCCZStaticHadamardStep_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v 3 1 ambient roster)
      (π : Equiv.Perm (Positions v)) (s : NativeCCZKeyState v) (raw : Str), s.pads.length = ambient →
      f (P.input (cczStaticReplyContext π raw) s) =
        encOpt ((P.applyPatch s (nativeCCZAuthenticatedHKeys π (P.readKeys s) 0 1 (P.readKeys s 2) raw)).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
  obtain ⟨check,hCheck,hc⟩ := nativeCCZStaticHadamardReply_polytime
  obtain ⟨f,hf,h⟩ := nativeCCZApplyStaticPatch_polytime (reads := 3) (writes := 1) hCheck
  refine ⟨f,hf,?_⟩
  intro v ambient roster P π s raw hLen
  refine h P s (cczStaticReplyContext π raw) _ hLen ?_
  rw [hc]
  unfold nativeCCZAuthenticatedHKeys
  split
  · rw [Option.map_map]
    rfl
  · rfl

end QSampVerif.TriorthogonalCCZ
