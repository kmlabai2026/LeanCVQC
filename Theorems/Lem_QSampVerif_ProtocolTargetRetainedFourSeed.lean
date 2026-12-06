import Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourBank
import Theorems.Lem_QSampVerif_ProtocolTargetSeedFromRoster

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation
open HNTest.NativeMeasurement NativeFixedTranscript
open scoped Classical
attribute [local irreducible] protocolScale

private abbrev ZeroPads (v lam : ℕ) (C : TargetCircuit) :=
  RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))

/-- The initial target live table reads the zero-root pad of each
original job and the actual position of that root. -/
theorem TargetAcceptedLayout.targetSeed_fromRetainedZeroPads
    {context bank seed : Str → Str} (V prior : ClassicalVerifier)
    (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed) (lam : ℕ) (C : TargetCircuit) {ambient : ℕ} :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ B : TargetAcceptedLayout v depth ambient lam C,
    ∃ pads : ZeroPads v lam C,
      (∀ (tape : Str) (tr : Transcript),
        let view := V.view x tape tr
        bank view = tup [wireList (List.ofFn B.perm),tup B.roster] →
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place pads)) ∧
      ∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
        let j := (targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩).1
        pads q = nativePreparedPacketKeys .zero v (B.originalPreparationBank j) 0 depth ⟨0,by decide⟩ := by
  intro x μ v depth B
  obtain ⟨pads,hInit,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v depth B.bits B.base ambient B.sourceRounds
    lam C V (prior.rounds x) B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  refine ⟨pads,?_,?_⟩
  · intro tape tr view hBank
    exact hInit tape tr (hContext V lam C tape tr _ _ hBank)
  · intro q j
    obtain ⟨L,_,hRow,_,hPad⟩ := hZero q
    have hIdx : j.val = q.val := targetInitialPreparedAddress_job v depth lam C q _
    have hRow' : B.roster[j.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) := by
      rw [hIdx]
      exact hRow
    have hBank : L.distillationBank B.keys = B.originalPreparationBank j :=
      distillationKeyRecords_injective (Option.some.inj (hRow'.symm.trans (B.originalPreparationBank_at j)))
    rw [hPad,hBank]
    rfl

/-- Equal retained Four banks give identical initial zero pads in the
two original target live tables. -/
theorem TargetAcceptedLayout.RetainedFourBankEq.initialZeroPads {v depth ambient lam : ℕ} {C : TargetCircuit}
    {B D : TargetAcceptedLayout v depth ambient lam C} (h : B.RetainedFourBankEq D)
    (left right : ZeroPads v lam C)
    (hL : ∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
      let j := (targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩).1
      left q = nativePreparedPacketKeys .zero v (B.originalPreparationBank j) 0 depth ⟨0,by decide⟩)
    (hR : ∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
      let j := (targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩).1
      right q = nativePreparedPacketKeys .zero v (D.originalPreparationBank j) 0 depth ⟨0,by decide⟩) :
    left = right := by
  funext q
  let j := (targetInitialPreparedAddress v depth lam C q ⟨0,by positivity⟩).1
  have hKind : (protocolPreparationJobs lam C)[j] = .zero :=
    (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
  have hP := h.rootPacketKeys j .zero hKind (by decide)
  exact (hL q).trans ((congrFun hP ⟨0,by decide⟩).trans (hR q).symm)

end QSampVerif
