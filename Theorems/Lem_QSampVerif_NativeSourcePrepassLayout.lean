import Theorems.Lem_QSampVerif_NativeSourceTicketFairLaw
import Theorems.Lem_QSampVerif_RSPNativeScheduledFormatter

set_option autoImplicit false
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativePacket SourceMarkNativeTicket NativeMarkedKeepLayout
open NativeTapeTemplate

abbrev protectedWidth (original rounds bits : ℕ) := original + rounds * (tagSampleBits bits + (19 + 1))

/-- The verifier's original tape and the independent diagnosis and
continuation coins fit before the retained mark/family work and zero wire. -/
abbrev width (original rounds K bits : ℕ) := protectedWidth original rounds bits + K * MarkFamilySlot.width bits + 1

def protectedCoins (original rounds K bits : ℕ) :
    Fin (protectedWidth original rounds bits) ↪ Fin (width original rounds K bits) :=
  (coreWire _ _).trans (coreWire _ 1)

def originalCoins (original rounds K bits : ℕ) : Fin original ↪ Fin (width original rounds K bits) :=
  (coreWire _ _).trans (protectedCoins original rounds K bits)

def ticketBank (original rounds K bits : ℕ) :
    Fin K × Fin (MarkFamilySlot.width bits) ↪ Fin (width original rounds K bits) :=
  (finProdFinEquiv.toEmbedding.trans (packetWire _ _)).trans (coreWire _ 1)

theorem protectedCoins_off_ticketBank (original rounds K bits : ℕ) (j : Fin (protectedWidth original rounds bits)) :
    protectedCoins original rounds K bits j ∉ Set.range (ticketBank original rounds K bits) := by
  rintro ⟨k,hk⟩
  have h := congrArg Fin.val hk
  change protectedWidth original rounds bits + (finProdFinEquiv k).val = j.val at h
  omega

def attemptCoins (original rounds K bits : ℕ) (i : Fin rounds) :
    Fin (tagSampleBits bits + (19 + 1)) ↪ Fin (width original rounds K bits) :=
  let row : Fin (tagSampleBits bits + (19 + 1)) ↪ Fin rounds × Fin (tagSampleBits bits + (19 + 1)) :=
    ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
  (row.trans (finProdFinEquiv.toEmbedding.trans (packetWire _ _))).trans (protectedCoins original rounds K bits)

def diagnosisCoins (original rounds K bits : ℕ) (i : Fin rounds) :
    Fin (tagSampleBits bits) ↪ Fin (width original rounds K bits) :=
  (coreWire _ _).trans (attemptCoins original rounds K bits i)

def twirlCoins (original rounds K bits : ℕ) (i : Fin rounds) :
    Fin 19 ↪ Fin (width original rounds K bits) :=
  ((coreWire 19 1).trans (packetWire _ (19+1))).trans (attemptCoins original rounds K bits i)

def phaseCoin (original rounds K bits : ℕ) (i : Fin rounds) : Fin (width original rounds K bits) :=
  attemptCoins original rounds K bits i (packetWire _ (19+1) (packetWire 19 1 0))

def zeroWire (original rounds K bits : ℕ) : Fin (width original rounds K bits) :=
  packetWire _ 1 0

def tapeLayout (original rounds K bits : ℕ) : NativeMarkedTapeLayout original K (width original rounds K bits) :=
  markedTicketTapeLayout (ticketBank original rounds K bits) (originalCoins original rounds K bits)

def marks (original rounds K bits : ℕ) : Fin K ↪ Fin (width original rounds K bits) :=
  markedTicketMarkBank (ticketBank original rounds K bits)

def families (original rounds K bits : ℕ) : Fin K × Fin 121 ↪ Fin (width original rounds K bits) :=
  markedTicketFamilyBank (ticketBank original rounds K bits)

def fairCoins (original rounds K bits : ℕ) :
    Fin (protectedWidth original rounds bits + K * (bits + bits)) ↪ Fin (width original rounds K bits) :=
  markedSourceFairArray (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits)

/-- The fair source seed and independent native mark draws are installed
before the original scheduled message compilation reads any address. -/
noncomputable def circuit (original rounds K bits d : ℕ) : Layered (width original rounds K bits) :=
  fairTapeCircuit (fairCoins original rounds K bits) ++ markedTicketTapeCircuit (ticketBank original rounds K bits) d

theorem circuit_mass (original rounds K bits d : ℕ) (hd : d ≤ K)
    (seed : Qubits (protectedWidth original rounds bits)) (target : Fin K → Bool × Option SourceDefectFamily) :
    let A := markedTicketTapeLayout (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    let ψ := runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits))
    (∑ x : Qubits (width original rounds K bits), if decide (x ∘ protectedCoins original rounds K bits = seed ∧
        ∀ i, ((A.read x).marks i,(A.read x).families i) = target i) then ‖ψ x‖^2 else 0) =
      (2^protectedWidth original rounds bits : ℝ)⁻¹ * ∏ i,
        FiniteDyadicRounding.law (2^bits) (sourceMarkCoin ((d : ℝ)/(2*K))) false (target i).1 *
        ((sourceDefectFamilyTicketCount (2^bits) (target i).2 : ℝ)/(2^bits : ℕ)) := by
  classical
  have h := markedSourceFairArray_mass (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits) d hd seed target
  dsimp only at h ⊢
  simpa only [circuit,List.foldl_append,runLayered,fairCoins] using h

/-- All formatter work banks sit after the initial protected tape and
before the scheduled original message and raw-reply banks. -/
abbrev formatWidth (diagnosis continuation policy : ℕ) := diagnosis + continuation + policy

abbrev baseWidth (original rounds K bits diagnosis continuation policy : ℕ) :=
  width original rounds K bits + rounds * formatWidth diagnosis continuation policy

def initialInBase (original rounds K bits diagnosis continuation policy : ℕ) :
    Fin (width original rounds K bits) ↪ Fin (baseWidth original rounds K bits diagnosis continuation policy) :=
  coreWire _ _

def formatInBase (original rounds K bits diagnosis continuation policy : ℕ) (i : Fin rounds) :
    Fin (formatWidth diagnosis continuation policy) ↪ Fin (baseWidth original rounds K bits diagnosis continuation policy) :=
  let row : Fin (formatWidth diagnosis continuation policy) ↪ Fin rounds × Fin (formatWidth diagnosis continuation policy) :=
    ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
  row.trans (finProdFinEquiv.toEmbedding.trans (packetWire _ _))

theorem initialInBase_off_formatInBase (original rounds K bits diagnosis continuation policy : ℕ) (i : Fin rounds)
    (j : Fin (width original rounds K bits)) :
    initialInBase original rounds K bits diagnosis continuation policy j ∉
      Set.range (formatInBase original rounds K bits diagnosis continuation policy i) := by
  rintro ⟨k,hk⟩
  have h := congrArg Fin.val hk
  change width original rounds K bits + (finProdFinEquiv (i,k)).val = j.val at h
  omega

theorem formatInBase_disjoint (original rounds K bits diagnosis continuation policy : ℕ) (i j : Fin rounds) (h : i ≠ j) :
    Disjoint (Set.range (formatInBase original rounds K bits diagnosis continuation policy i))
      (Set.range (formatInBase original rounds K bits diagnosis continuation policy j)) := by
  apply Set.disjoint_left.mpr
  rintro k ⟨a,ha⟩ ⟨b,hb⟩
  let base := width original rounds K bits
  let W := formatWidth diagnosis continuation policy
  have e : packetWire base (rounds*W) (finProdFinEquiv (i,a)) =
      packetWire base (rounds*W) (finProdFinEquiv (j,b)) := ha.trans hb.symm
  exact h (congrArg Prod.fst (finProdFinEquiv.injective ((packetWire base (rounds*W)).injective e)))

/-- The complete initial state is placed before both the formatter work
and the literal scheduled messages. The live prover core starts blank. -/
def initialPlace (n original rounds K bits diagnosis continuation policy reserved : ℕ) :
    Fin (width original rounds K bits) ↪
      Fin (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)) :=
  (initialInBase original rounds K bits diagnosis continuation policy).trans
    (markedFormatterBaseWire n rounds (baseWidth original rounds K bits diagnosis continuation policy) reserved)

noncomputable def placedCircuit (n original rounds K bits diagnosis continuation policy reserved d : ℕ) :
    Layered (arenaWidth n rounds (baseWidth original rounds K bits diagnosis continuation policy + reserved)) :=
  Steane.embedCircuit (initialPlace n original rounds K bits diagnosis continuation policy reserved)
    (circuit original rounds K bits d)

theorem placedCircuit_run (n original rounds K bits diagnosis continuation policy reserved d : ℕ) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
        (zeroState (arenaWidth n rounds (base+reserved))) =
      Steane.onRegister place (runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits))) := by
  intro base place
  have hZero : zeroState (arenaWidth n rounds (base+reserved)) =
      Steane.onRegister place (zeroState (width original rounds K bits)) := (Steane.onRegister_zero place).symm
  rw [hZero,placedCircuit]
  exact Steane.run_onRegister place _ _

theorem placedCircuit_blank (n original rounds K bits diagnosis continuation policy reserved d : ℕ) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    ∀ (x : Qubits (arenaWidth n rounds (base+reserved))) (j : Fin (arenaWidth n rounds (base+reserved))),
      runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
          (zeroState (arenaWidth n rounds (base+reserved))) x ≠ 0 →
      j ∉ Set.range place → x j = false := by
  intro base place x j hx hj
  rw [placedCircuit_run] at hx
  change Steane.onRegister place _ x ≠ 0 at hx
  by_contra h
  have hOutside : ¬Steane.outsideZero place x := fun hz => h (hz j hj)
  exact hx (by simp only [Steane.onRegister,if_neg hOutside])

/-- The dedicated zero carry is initialized outside every fair tape and
ticket comparator in the actual source prepass. -/
theorem placedCircuit_zeroWire (n original rounds K bits diagnosis continuation policy reserved d : ℕ) (hd : d ≤ K) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    ∀ x : Qubits (arenaWidth n rounds (base+reserved)),
      runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
        (zeroState (arenaWidth n rounds (base+reserved))) x ≠ 0 → x (place (zeroWire original rounds K bits)) = false := by
  intro base place x hx
  have hRun (a b : Layered (width original rounds K bits)) (ψ : QState (width original rounds K bits)) :
      runLayered (a++b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..
  have hLocal : runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) (x ∘ place) ≠ 0 := by
    intro h
    rw [placedCircuit_run] at hx
    change Steane.onRegister place (runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits))) x ≠ 0 at hx
    exact hx (by simp [Steane.onRegister,h])
  rw [circuit,hRun] at hLocal
  obtain ⟨_,_,hBlank⟩ := markedSourceFairArray_occupied (ticketBank original rounds K bits) (protectedCoins original rounds K bits)
    (protectedCoins_off_ticketBank original rounds K bits) d hd (x ∘ place) hLocal
  apply hBlank
  · rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change protectedWidth original rounds bits + (finProdFinEquiv j).val = protectedWidth original rounds bits + K*MarkFamilySlot.width bits at h
    have hj' := (finProdFinEquiv j).isLt
    omega
  · rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change j.val = protectedWidth original rounds bits + K*MarkFamilySlot.width bits at h
    omega

/-- The initial occupied branches give the literal mark and one-hot
family readouts on the same placed private tape. -/
theorem placedCircuit_records (n original rounds K bits diagnosis continuation policy reserved d : ℕ) (hd : d ≤ K) :
    let base := baseWidth original rounds K bits diagnosis continuation policy
    let place := initialPlace n original rounds K bits diagnosis continuation policy reserved
    let A := tapeLayout original rounds K bits
    ∀ x : Qubits (arenaWidth n rounds (base+reserved)),
    let v := x ∘ place
    let tape := A.read v
    runLayered (placedCircuit n original rounds K bits diagnosis continuation policy reserved d)
      (zeroState (arenaWidth n rounds (base+reserved))) x ≠ 0 →
      (∀ i, v (marks original rounds K bits i) = tape.marks i) ∧
      ∀ i j, v (families original rounds K bits (i,j)) = decide (sourceDefectFamilyIndex (tape.families i) = j) := by
  intro base place A x v tape hx
  rw [placedCircuit_run] at hx
  have h : runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) v ≠ 0 := by
    intro hZero
    apply hx
    unfold Steane.onRegister
    split
    · exact hZero
    · rfl
  have hRun : runLayered (circuit original rounds K bits d) (zeroState (width original rounds K bits)) =
      runLayered (markedTicketTapeCircuit (ticketBank original rounds K bits) d)
        (runLayered (fairTapeCircuit (fairCoins original rounds K bits)) (zeroState (width original rounds K bits))) :=
    List.foldl_append ..
  rw [hRun] at h
  obtain ⟨hMarks,hFamilies,_⟩ := markedSourceFairArray_occupied (ticketBank original rounds K bits)
    (protectedCoins original rounds K bits) (protectedCoins_off_ticketBank original rounds K bits) d hd v h
  exact ⟨hMarks,hFamilies⟩

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass
