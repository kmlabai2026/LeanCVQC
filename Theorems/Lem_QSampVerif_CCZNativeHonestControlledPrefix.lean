import Theorems.Lem_QSampVerif_CCZNativePlacedUseRawRecord
import Theorems.Lem_QSampVerif_CCZNativeProtectedReports

set_option autoImplicit false
set_option maxRecDepth 5100
set_option maxHeartbeats 2600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection GardenHose

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)

/-- The accepted physical controlled command factors on its own raw report,
retaining both literal lower-track output amplitudes. -/
theorem honestControlledCommand_guarded {Ref : Type*} (g : Fin 3) (raw : UseBankReports v)
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Ref → ℂ)
    (hKeys : packetData left right ∘ controlledInputSites split tracks = keys ∘ nativeUseControlledWorkingSite g)
    (label : Fin 8 → BellLabel) :
    let s := cczUseControlCut g
    let p := P.useControlledBellPlace node member split tracks i g
    let site := nativeUseControlledWorkingSite g
    let chart := P.useControlledSpectators node member split tracks i g memory
    let c := member node i g
    let b := (useBankRawRecord raw).2.1 g
    let priorState := ambientHonestControlledState p site chart split tracks π left right out c (encodeRegister v _ π keys ψ)
    let nextState : QState ambient := fun x =>
      let z := chart (ambientPacketBasis p x).2
      let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ nativeUseControlledNext g
      let down := fun j => z.1 (tracks.symm (true,j))
      controlledCNOTRawScalar split tracks π left right out c b label down *
        encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
          (if c then logicalCNOTAt site ψ else ψ) a z.2.2
    decodeBellPairs v 8 π left right b = some label →
    ∀ x, P.useActualReports node member split tracks i s x = raw s →
      P.runUseGroup node member split tracks i s priorState x = nextState x := by
  intro s p site chart c b priorState nextState hDecode x hx
  let E := packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node member split tracks i s)
  let w := HonestSourceEval.evalReport E (16*(3*7^v)) x
  let r := nativeBellRawPair (v := v) (pairs := 8) w
  have hPacket (j : Fin 8) (z : Bool) : nativeRawPacket w (finProdFinEquiv (j,finTwoEquiv.symm z)) =
      raw s (nativeControlledUseReportIndex g (j,z)) := by
    have hr := P.useActualReports_eval node member split tracks i s x (nativeControlledUseReportIndex g (j,z))
    have hh := congrFun hx (nativeControlledUseReportIndex g (j,z))
    have hParsed : nativeRawPacket w (finProdFinEquiv (j,finTwoEquiv.symm z)) =
        P.useActualReports node member split tracks i s x (nativeControlledUseReportIndex g (j,z)) := by
      fin_cases g <;> exact hr
    exact hParsed.trans hh
  have hRaw : r = b := by
    funext j
    exact Prod.ext (hPacket j false) (hPacket j true)
  have h := P.useControlledCommand_honestFactor node member split tracks i g memory π left right out keys ψ hKeys x
  dsimp only at h
  let z := chart (ambientPacketBasis p x).2
  let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ nativeUseControlledNext g
  let down := fun j => z.1 (tracks.symm (true,j))
  change P.runUseGroup node member split tracks i s priorState x =
    (match decodeBellPairs v 8 π left right r with
    | none => 0
    | some label => controlledCNOTRawScalar split tracks π left right out c r label down *
        encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
          (if c then logicalCNOTAt site ψ else ψ) a z.2.2) at h
  rw [hRaw,hDecode] at h
  exact h

/-- Carry a fixed original prefix through any of its three honest controlled
calls. The branch scalar depends on the retained physical lower tracks,
so those coordinates remain in the complete next-state amplitude. -/
theorem honestControlledPrefix_factor {Ref : Type*} (g : Fin 3) (raw : UseBankReports v)
    (input : QState ambient) (previous : ℂ)
    (memory : AmbientPacketReference (P.useControlledBellPlace node member split tracks i g) → Ref)
    (π : Equiv.Perm (Positions v)) (left right : Fin 8 → Pad (Positions v))
    (out : Fin 4 → Pad (Positions v)) (keys : RegisterKeys v (nativeUseWorkingCount (cczUseControlCut g).castSucc))
    (ψ : Qubits (nativeUseWorkingCount (cczUseControlCut g).castSucc) → Ref → ℂ)
    (hKeys : packetData left right ∘ controlledInputSites split tracks = keys ∘ nativeUseControlledWorkingSite g)
    (label : Fin 8 → BellLabel) :
    let s := cczUseControlCut g
    let p := P.useControlledBellPlace node member split tracks i g
    let site := nativeUseControlledWorkingSite g
    let chart := P.useControlledSpectators node member split tracks i g memory
    let c := member node i g
    let b := (useBankRawRecord raw).2.1 g
    let priorState := ambientHonestControlledState p site chart split tracks π left right out c (encodeRegister v _ π keys ψ)
    let nextState : QState ambient := fun x =>
      let z := chart (ambientPacketBasis p x).2
      let a := (ambientPacketBasis (P.useWorkingPlace node member i s.succ) x).1 ∘ nativeUseControlledNext g
      let down := fun j => z.1 (tracks.symm (true,j))
      controlledCNOTRawScalar split tracks π left right out c b label down *
        encodeRegister v _ π (controlledRegisterKeys site split tracks π keys out c label)
          (if c then logicalCNOTAt site ψ else ψ) a z.2.2
    decodeBellPairs v 8 π left right b = some label →
    P.useProjectedPrefix node member split tracks i raw input s.castSucc =
      P.useHistoryPrefix node member split tracks i raw s.castSucc (previous • priorState) →
    P.useProjectedPrefix node member split tracks i raw input s.succ =
      P.useHistoryPrefix node member split tracks i raw s.succ (previous • nextState) := by
  intro s p site chart c b priorState nextState hDecode hPrefix
  have hAdvance := P.useProjectedPrefix_factor_next node member split tracks i raw s input priorState nextState previous 1 hPrefix
  rw [mul_one] at hAdvance
  refine hAdvance ?_
  intro x hx
  rw [one_mul]
  exact P.honestControlledCommand_guarded node member split tracks i g raw memory π left right out keys ψ hKeys label hDecode x hx

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ
