import Theorems.Lem_QSampVerif_NativeSourcePrepassLayout

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate NativeMarkedKeepLayout MarkedReplyPorts
open Turing BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

def formatPlace (n original rounds K bits diagnosis continuation policy reserved : ℕ) (i : Fin rounds) :
    Fin (formatWidth diagnosis continuation policy) ↪
      Fin (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)) :=
  (formatInBase original rounds K bits diagnosis continuation policy i).trans
    (markedFormatterBaseWire n rounds (baseWidth original rounds K bits diagnosis continuation policy) reserved)

theorem initialPlace_off_formatPlace (n original rounds K bits diagnosis continuation policy reserved : ℕ)
    (i : Fin rounds) (j : Fin (width original rounds K bits)) :
    initialPlace n original rounds K bits diagnosis continuation policy reserved j ∉
      Set.range (formatPlace n original rounds K bits diagnosis continuation policy reserved i) := by
  rintro ⟨k,hk⟩
  exact initialInBase_off_formatInBase original rounds K bits diagnosis continuation policy i j
    ⟨k,(markedFormatterBaseWire n rounds (baseWidth original rounds K bits diagnosis continuation policy) reserved).injective hk⟩

def diagnosisWork (diagnosis continuation policy : ℕ) : Fin diagnosis ↪ Fin (formatWidth diagnosis continuation policy) :=
  (coreWire diagnosis continuation).trans (coreWire _ policy)

def continuationWork (diagnosis continuation policy : ℕ) : Fin continuation ↪ Fin (formatWidth diagnosis continuation policy) :=
  (packetWire diagnosis continuation).trans (coreWire _ policy)

def policyWork (diagnosis continuation policy : ℕ) : Fin policy ↪ Fin (formatWidth diagnosis continuation policy) :=
  packetWire _ policy

theorem diagnosisWork_ne_continuationWork (diagnosis continuation policy : ℕ) (a : Fin diagnosis) (b : Fin continuation) :
    diagnosisWork diagnosis continuation policy a ≠ continuationWork diagnosis continuation policy b := by
  intro h
  have he := congrArg Fin.val h
  change a.val = diagnosis+b.val at he
  have ha := a.isLt
  omega

theorem diagnosisWork_ne_policyWork (diagnosis continuation policy : ℕ) (a : Fin diagnosis) (b : Fin policy) :
    diagnosisWork diagnosis continuation policy a ≠ policyWork diagnosis continuation policy b := by
  intro h
  have he := congrArg Fin.val h
  change a.val = diagnosis+continuation+b.val at he
  have ha := a.isLt
  omega

theorem continuationWork_ne_policyWork (diagnosis continuation policy : ℕ) (a : Fin continuation) (b : Fin policy) :
    continuationWork diagnosis continuation policy a ≠ policyWork diagnosis continuation policy b := by
  intro h
  have he := congrArg Fin.val h
  change diagnosis+a.val = diagnosis+continuation+b.val at he
  have ha := a.isLt
  omega

/-- Only the diagnosis loader receives the current ordered raw reply.
The continuation and policy loaders use the immutable initial tape. -/
def diagnosisSource {p r m : ℕ} (initial : Fin p ↪ Fin m) (raw : Fin r ↪ Fin m)
    (hOff : ∀ i j, initial i ≠ raw j) : Fin (p+r) ↪ Fin m :=
  finSumFinEquiv.symm.toEmbedding.trans
    { toFun := Sum.elim initial raw
      inj' := by
        intro a b h
        cases a <;> cases b
        · exact congrArg Sum.inl (initial.injective h)
        · exact (hOff _ _ h).elim
        · exact (hOff _ _ h.symm).elim
        · exact congrArg Sum.inr (raw.injective h) }

theorem diagnosisSource_initial {p r m : ℕ} (initial : Fin p ↪ Fin m) (raw : Fin r ↪ Fin m)
    (hOff : ∀ i j, initial i ≠ raw j) (j : Fin p) :
    diagnosisSource initial raw hOff (coreWire p r j) = initial j := by
  change Sum.elim initial raw (finSumFinEquiv.symm (Fin.castAdd r j)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem diagnosisSource_raw {p r m : ℕ} (initial : Fin p ↪ Fin m) (raw : Fin r ↪ Fin m)
    (hOff : ∀ i j, initial i ≠ raw j) (j : Fin r) :
    diagnosisSource initial raw hOff (packetWire p r j) = raw j := by
  change Sum.elim initial raw (finSumFinEquiv.symm (Fin.natAdd p j)) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Apply the actual formatter programs on one private slot, whose
ordered source word contains the original clipped raw first reply. -/
def formatProgramLayout {n original rounds K bits diagnosis continuation policy reserved : ℕ}
    (i : Fin rounds) {k : ℕ} (work : Fin k ↪ Fin (formatWidth diagnosis continuation policy)) :
    let area := arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)
    ProgramLayout area (width original rounds K bits) k where
  source := initialPlace n original rounds K bits diagnosis continuation policy reserved
  work := work.trans (formatPlace n original rounds K bits diagnosis continuation policy reserved i)
  disjoint j a h := initialPlace_off_formatPlace n original rounds K bits diagnosis continuation policy reserved i j ⟨work a,h.symm⟩

def diagnosisProgramLayout {n original rounds K bits diagnosis continuation policy reserved rawWidth : ℕ}
    (i : Fin rounds)
    (raw : Fin rawWidth ↪ Fin (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy+reserved)))
    (hRaw : ∀ j, raw j ∉ Set.range (markedFormatterBaseWire n rounds
      (baseWidth original rounds K bits diagnosis continuation policy) reserved)) :
    let area := arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)
    ProgramLayout area (width original rounds K bits + rawWidth) diagnosis where
  source := diagnosisSource (initialPlace n original rounds K bits diagnosis continuation policy reserved) raw
    (fun j k h => hRaw k ⟨initialInBase original rounds K bits diagnosis continuation policy j,h⟩)
  work := (diagnosisWork diagnosis continuation policy).trans (formatPlace n original rounds K bits diagnosis continuation policy reserved i)
  disjoint j a h := by
    rcases hJ : finSumFinEquiv.symm j with j₀ | j₁
    · have r : j = coreWire _ _ j₀ := by
        change j = finSumFinEquiv (.inl j₀)
        rw [← hJ,Equiv.apply_symm_apply]
      rw [r,diagnosisSource_initial] at h
      exact initialPlace_off_formatPlace n original rounds K bits diagnosis continuation policy reserved i j₀
        ⟨diagnosisWork diagnosis continuation policy a,h.symm⟩
    · have r : j = packetWire _ _ j₁ := by
        change j = finSumFinEquiv (.inr j₁)
        rw [← hJ,Equiv.apply_symm_apply]
      rw [r,diagnosisSource_raw] at h
      exact hRaw j₁ ⟨formatInBase original rounds K bits diagnosis continuation policy i
        (diagnosisWork diagnosis continuation policy a),h.symm⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
