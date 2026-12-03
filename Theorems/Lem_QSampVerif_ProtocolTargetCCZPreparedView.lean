import Theorems.Lem_QSampVerif_ProtocolTargetCCZViewRuntime
import Theorems.Lem_QSampVerif_ProtocolTargetPrefixStable

set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode

attribute [local irreducible] protocolScale

/-- The assembled CCZ request reads the chart of this very CCZ tree
from the completed Section 10 state. Its other data rows come from the
current logical table, and its secret switches use the original job tape. -/
theorem targetCCZPrepareOnTypedView {context bank roots offset prepare : Str → Str} {start : Str → ℕ}
    (hContext : TargetFrontContextSpec start bank context) (hRoots : TargetCCZRootFromViewSpec roots)
    (hPrepare : TargetCCZPrepareRequestSpec roots offset prepare)
    {ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (first offsetBits : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2))
    (live : List Str) (hLive : ∀ r, (operands r).val < live.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    ∀ (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth)
      (s : NativeCCZKeyState v),
      let k := targetCCZRootOrdinal lam C i.val
      let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
        (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operands hGate)).choose
      let root := R.rootAt ⟨k,hk⟩
      R.stateAt split tracks first (V.msgBound x) tr = some s →
      offset x = unary offsetBits →
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] →
      let retained := encOpt (some s.verifierState.code)
      let place := targetCCZRootPlacement root.layout hDepth (k*cczDistillationNodes depth) s
      let origin := targetCCZRootOrigin root.layout hDepth (k*cczDistillationNodes depth) s root.keyDigits
      let magic := targetRetainedPackets place origin s
      let origins := tup (List.ofFn fun r => (origin r).code)
      let data := List.ofFn fun r => live[(operands r).val]'(hLive r)
      let header := tup [unary (3*7^v),unary (4^depth),unary (targetInstructionRosterBase lam C i.val),tup root.layout.roster]
      let incoming := tup (magic++data)
      let fallback := origins++origins
      let order := targetCCZSecretOrder (targetInstructionRosterBase lam C i.val) (protocolDistillationOrderTable lam C offsetBits tape)
      let replay := targetCCZReplayRequestContext header incoming fallback (unary (7^v))
        (wireList (List.ofFn (flatTrapPermutation R.π))) (tup (List.ofFn fun g => [order g]))
      let finish := tup [header,incoming,fallback,wireList (List.ofFn operands),tup live]
      prepare (tup [context view,unary i.val,retained,tup live]) =
        encOpt (some (tup [view,unary i.val,unary (3*7^v),incoming,replay,finish,unary (start x)])) := by
  intro x μ v depth view R hJobs hDepth s k hk root hs hOffset hb retained place origin magic origins data header incoming fallback order replay finish
  let perm := wireList (List.ofFn (flatTrapPermutation R.π))
  let c := tup [view,unary (7^v),unary (3*7^v),unary (4^depth),perm,tup R.roster,unary (start x)]
  have hContext' : context view = c := hContext V lam C tape tr perm R.roster hb
  have hRoot := hRoots V lam C tape tr (start x) first split tracks i operands hGate R hJobs hDepth
  change roots (tup [c,unary i.val,encOpt ((R.stateAt split tracks first (V.msgBound x) tr).map
    (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
      encOpt ((R.stateAt split tracks first (V.msgBound x) tr).map fun q =>
        let place := targetCCZRootPlacement root.layout hDepth (k*cczDistillationNodes depth) q
        let origin := targetCCZRootOrigin root.layout hDepth (k*cczDistillationNodes depth) q root.keyDigits
        tup [tup (targetRetainedPackets place origin q),tup (List.ofFn fun r => (origin r).code)]) at hRoot
  rw [hs] at hRoot
  have hRoots' : roots (tup [c,unary i.val,retained]) = encOpt ((some (tup magic,origins)).map fun p => tup [p.1,p.2]) := hRoot
  let base := targetInstructionRosterBase lam C i.val
  have hAt : (cczRootJobIndices R.jobs)[k]? = some base := by
    rw [hJobs]
    exact targetCCZRootOrdinal_at lam C i operands hGate
  rw [List.getElem?_eq_getElem hk,Option.some.injEq] at hAt
  have hBase : root.before.length = base := root.prefixLength.trans hAt
  have hFits (g : Fin 3) : base+(5+g.val) < (protocolDistillationOrderTable lam C offsetBits tape).length := by
    simp only [protocolDistillationOrderTable,List.length_map,protocolPreparationRunTapes_length]
    have hRoster : (protocolPreparationJobs lam C).length = (cczGlobalJobs depth root.before root.after).length :=
      (congrArg List.length hJobs.symm).trans (congrArg List.length root.jobsEq)
    rw [hRoster,cczGlobalJobs,gatePreparationJobs,List.length_append,List.length_append,List.length_append,← hBase]
    have hEval : cczEvaluationJobs.length = 14 := rfl
    have := g.isLt
    omega
  have hResult := hPrepare V lam C tape tr i operands live hLive retained perm R.roster (7^v) (3*7^v)
    (4^depth) (start x) offsetBits (some (tup magic,origins)) hGate hOffset hFits hRoots'
  rw [hContext']
  change prepare (tup [c,unary i.val,retained,tup live]) = _
  rw [hResult]
  have hIncoming : tup magic++tup data = incoming := List.flatMap_append.symm
  have hHeader : tup [unary (3*7^v),unary (4^depth),unary base,tup R.roster] = header := by
    change tup [unary (3*7^v),unary (4^depth),unary base,tup R.roster] =
      tup [unary (3*7^v),unary (4^depth),unary base,tup root.layout.roster]
    rw [root.rosterEq]
  change encOpt (some (tup [view,unary i.val,unary (3*7^v),tup magic++tup data,
    targetCCZReplayRequestContext (tup [unary (3*7^v),unary (4^depth),unary base,tup R.roster]) (tup magic++tup data)
      fallback (unary (7^v)) perm (tup (List.ofFn fun g => [order g])),
    tup [tup [unary (3*7^v),unary (4^depth),unary base,tup R.roster],tup magic++tup data,fallback,wireList (List.ofFn operands),tup live],
    unary (start x)])) = _
  rw [hIncoming,hHeader]

end QSampVerif
