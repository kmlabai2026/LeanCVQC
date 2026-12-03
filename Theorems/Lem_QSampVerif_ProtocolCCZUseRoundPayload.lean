import Theorems.Lem_QSampVerif_ProtocolCCZPreludeState
import Theorems.Lem_QSampVerif_ProtocolCCZTypedUseSteps

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

namespace NativeCCZPlacedUse

variable {v reads writes ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)

def payload (context : Str) (controlCell : ℕ) : Str :=
  tup [unary (3*7^v),tup roster,P.code,context,unary controlCell]

end NativeCCZPlacedUse

/-- The per-use input keeps the immutable physical context apart from the
current state. All native checks use this payload through the same adapter. -/
theorem nativeCCZUseReplyArgs_polytime (control : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v reads writes ambient : ℕ} {roster : List Str} (P : NativeCCZPlacedUse v reads writes ambient roster)
      (context : Str) (cell : ℕ) (state : NativeCCZKeyState v),
      f (tup [P.payload context cell,state.verifierState.code]) =
        if control then P.controlInput context state cell else P.input context state := by
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let payload (j : Fin 5) := field j ∘ pair 0
  have hPayload (j : Fin 5) : PolyTimeComputable (payload j) := (hField j).comp (hPair 0)
  let core := [payload 0,payload 1,payload 2,payload 3,pair 1]
  have hCore (f : Str → Str) (hf : f ∈ core) : PolyTimeComputable f := by
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPayload 0
    · exact hPayload 1
    · exact hPayload 2
    · exact hPayload 3
    · exact hPair 1
  let fs := core ++ if control then [payload 4] else []
  refine ⟨fun w => tup (fs.map fun f => f w),tuple_polytime fs ?_,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hCore f hf
    · cases control <;> simp [payload] at hf
      subst f
      exact hPayload 4
  intro v reads writes ambient roster P context cell state
  let a : Fin 5 → Str := ![unary (3*7^v),tup roster,P.code,context,unary cell]
  let w := tup [P.payload context cell,state.verifierState.code]
  have h0 : pair 0 w = tup (List.ofFn a) := hp 0 ![P.payload context cell,state.verifierState.code]
  have h1 : pair 1 w = state.verifierState.code := hp 1 ![P.payload context cell,state.verifierState.code]
  have hA (j : Fin 5) : payload j w = a j := (congrArg (field j) h0).trans (hF j a)
  change tup (fs.map fun f => f w) = _
  cases control <;> simp only [fs,core,Bool.false_eq_true,if_false,if_true,List.map_append,List.map_cons,
    List.map_nil,List.append_nil,hA,h1] <;> rfl

noncomputable def NativeCCZPlacedUse.prelude {v writes ambient : ℕ} {roster : List Str} (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster) (s : NativeCCZKeyState v) : NativeCCZKeyState v :=
  s.writePads (packetKeyAddress P.read (by positivity)) (runAddressedCnotKeys id (cczUsePreludeKeyWord stage) (P.readKeys s))

/-- Use the first or second literal CNOT prelude before the subsequent
feedback check, while preserving the original immutable request. -/
theorem nativeCCZUsePreludedStep_polytime (stage : Fin 10) {reply : Str → Str} (hReply : PolyTimeComputable reply) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {v writes ambient : ℕ} {roster : List Str}
        (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster)
        (context : Str) (cell : ℕ) (s : NativeCCZKeyState v), s.pads.length = ambient →
        f (tup [P.payload context cell,s.verifierState.code]) =
          reply (tup [P.payload context cell,(P.prelude stage s).verifierState.code]) := by
  obtain ⟨args,hArgs,hA⟩ := nativeCCZUseReplyArgs_polytime false
  obtain ⟨prelude,hPrelude,hP⟩ := nativeCCZUsePreludeState_polytime stage
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hReply
  obtain ⟨payload,hPayload,hp⟩ := tupField_polytime (0 : Fin 2)
  let init := prelude ∘ args
  have hInit : PolyTimeComputable init := hPrelude.comp hArgs
  refine ⟨fun w => bind (tup [payload w,init w]),hBind.comp (hPayload.tup2 hInit),?_⟩
  intro v writes ambient roster P context cell s hLen
  let p := P.payload context cell
  let w := tup [p,s.verifierState.code]
  have hPayload' : payload w = p := hp ![p,s.verifierState.code]
  have hArgs' : args w = P.input context s := hA P context cell s
  have hLength : s.verifierState.pads.length = ambient := by simpa [NativeCCZKeyState.verifierState] using hLen
  have hInit' : init w = encOpt (some (P.prelude stage s).verifierState.code) := by
    change prelude (args w) = _
    rw [hArgs']
    have he := hP P.read P.readOrigin P.write P.writeOrigin s.verifierState context (P.readKeys s)
      hLength (s.live_verifierState P.read P.readOrigin)
    change prelude (P.input context s) = _ at he
    rw [he]
    simp only [NativeCCZPlacedUse.prelude,NativeCCZKeyState.writePads_verifierState]
  change bind (tup [payload w,init w]) = _
  rw [hPayload',hInit',hb]

end QSampVerif.TriorthogonalCCZ
