import Theorems.Lem_QSampVerif_RSPNativeMarkedRun

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped BigOperators Classical Matrix

/-- The original message workspace and raw response are separate basis
registers next to the arbitrary live prover state. -/
def runtimeReplyBasis {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    Qubits (n+tape+report) := Fin.addCases (Fin.addCases v a) r

theorem runtimeReplyBasis_core {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    runtimeReplyBasis v a r ∘ coreWire (n+tape) report ∘ coreWire n tape = v := by
  funext j
  change Fin.addCases (Fin.addCases v a) r (Fin.castAdd report (Fin.castAdd tape j)) = v j
  rw [Fin.addCases_left,Fin.addCases_left]

theorem runtimeReplyBasis_tape {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    runtimeReplyBasis v a r ∘ coreWire (n+tape) report ∘ packetWire n tape = a := by
  funext j
  change Fin.addCases (Fin.addCases v a) r (Fin.castAdd report (Fin.natAdd n j)) = a j
  rw [Fin.addCases_left,Fin.addCases_right]

theorem runtimeReplyBasis_report {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    runtimeReplyBasis v a r ∘ packetWire (n+tape) report = r := by
  funext j
  change Fin.addCases (Fin.addCases v a) r (Fin.natAdd (n+tape) j) = r j
  rw [Fin.addCases_right]

theorem runtimeReplyBasis_restrict {n tape report : ℕ} (x : Qubits (n+tape+report)) :
    runtimeReplyBasis (x ∘ coreWire (n+tape) report ∘ coreWire n tape)
      (x ∘ coreWire (n+tape) report ∘ packetWire n tape) (x ∘ packetWire (n+tape) report) = x := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simp only [runtimeReplyBasis,Function.comp_apply,coreWire,Fin.coe_castAddEmb,Fin.addCases_left]
    · simp only [runtimeReplyBasis,Function.comp_apply,coreWire,Fin.coe_castAddEmb,Fin.addCases_left,Fin.addCases_right]
      rfl
  · simp only [runtimeReplyBasis,Function.comp_apply,Fin.addCases_right]
    rfl

/-- A coherently calculated message may leave arbitrary private machine
workspace. Conditioning on its actual workspace assignment gives the
original linear raw reply on the corresponding live input amplitude. -/
theorem runtimeRecord_slices {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) (msg : Str)
    (ψ : QState (n+tape+s.outW.length))
    (hReady : ∀ x, ψ x ≠ 0 →
      let a := x ∘ coreWire (n+tape) s.outW.length ∘ packetWire n tape
      (∀ j, a (bank.input j) = (padEnc msg).getD j.val false) ∧
      (∀ j, a (bank.scratch j) = false) ∧ x ∘ packetWire (n+tape) s.outW.length = (fun _ => false))
    (x : Qubits (n+tape+s.outW.length)) :
    let core := x ∘ coreWire (n+tape) s.outW.length
    let a := core ∘ packetWire n tape
    let raw := x ∘ packetWire (n+tape) s.outW.length
    let φ : QState n := fun v => ψ (runtimeReplyBasis v a (fun _ : Fin s.outW.length => false))
    runLayered (runtimeRecord s bank) ψ x = response (some s) msg φ raw (core ∘ coreWire n tape) := by
  intro core a raw φ
  let slice (b : Qubits tape) : QState n := fun v => ψ (runtimeReplyBasis v b (fun _ : Fin s.outW.length => false))
  let input (b : Qubits tape) : QState (n+tape+s.outW.length) := withPacket (withPacket (slice b) b) (fun _ => false)
  have hSplit : ψ = ∑ b : Qubits tape, input b := by
    funext y
    simp only [Finset.sum_apply,input,withPacket]
    by_cases hy : y ∘ packetWire (n+tape) s.outW.length = (fun _ => false)
    · simp only [hy,if_true]
      let b := y ∘ coreWire (n+tape) s.outW.length ∘ packetWire n tape
      rw [Finset.sum_eq_single b]
      · change ψ y = if b = b then ψ (runtimeReplyBasis (y ∘ coreWire (n+tape) s.outW.length ∘ coreWire n tape)
          b (fun _ => false)) else 0
        rw [if_pos rfl,← hy,runtimeReplyBasis_restrict]
      · intro k _ hk
        exact if_neg (Ne.symm hk)
      · simp
    · simp only [hy,if_false,Finset.sum_const_zero]
      by_contra hn
      exact hy (hReady y hn).2.2
  have hBranch (b : Qubits tape) : runLayered (runtimeRecord s bank) (input b) x =
      withPacket (response (some s) msg (slice b) raw) b core := by
    by_cases hb : ∃ v, slice b v ≠ 0
    · obtain ⟨v,hv⟩ := hb
      have hv' : ψ (runtimeReplyBasis v b (fun _ : Fin s.outW.length => false)) ≠ 0 := hv
      have h := hReady _ hv'
      rw [runtimeReplyBasis_tape v b (fun _ : Fin s.outW.length => false)] at h
      exact runtimeRecord_fiber s bank msg b (slice b) h.1 h.2.1 x
    · push Not at hb
      have hZero : slice b = 0 := funext hb
      have hInputZero : input b = 0 := by funext y; simp [input,hZero,withPacket]
      have hRunZero : runLayered (runtimeRecord s bank) (input b) x = 0 :=
        (congrArg (fun state => runLayered (runtimeRecord s bank) state x) hInputZero).trans
          (congrFun (Steane.runLayered_zero (runtimeRecord s bank)) x)
      have hResponseZero : response (some s) msg (slice b) raw = 0 := by
        have hPayload : runLayered s.circ (loadX s.inW (padEnc msg) (slice b)) = 0 := by
          rw [← s.responseMatrix_mulVec,hZero,Matrix.mulVec_zero]
        change project s.outW raw (runLayered s.circ (loadX s.inW (padEnc msg) (slice b))) = 0
        rw [hPayload]
        funext y
        simp [project]
      rw [hRunZero,hResponseZero]
      simp [withPacket]
  calc
    runLayered (runtimeRecord s bank) ψ x = runLayered (runtimeRecord s bank) (∑ b, input b) x :=
      congrArg (fun state => runLayered (runtimeRecord s bank) state x) hSplit
    _ = ∑ b : Qubits tape, withPacket (response (some s) msg (slice b) raw) b core := by
      rw [← nativeCircuitLinear_apply,map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun b _ => by simpa only [nativeCircuitLinear_apply] using hBranch b
    _ = response (some s) msg φ raw (core ∘ coreWire n tape) := by
      rw [Finset.sum_eq_single a]
      · simp only [withPacket,a,if_true]
        rfl
      · intro b _ hb
        exact if_neg (Ne.symm hb)
      · simp

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMarkedKeepLayout

theorem replaceBits_placement_basis {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (x : Qubits (arenaWidth n rounds extra)) (v : Qubits n) (raw : Qubits s.outW.length) :
    let report := L.report.trans (arenaTail n rounds extra)
    let tape := x ∘ arenaTail n rounds extra ∘ L.tape
    Steane.replaceBits (L.placement rounds) x (runtimeReplyBasis v tape raw) =
      Steane.replaceBits (arenaCore n rounds extra) (Steane.replaceBits report x raw) v := by
  intro report tape
  let e := L.placement rounds
  let point := runtimeReplyBasis v tape raw
  let core := arenaCore n rounds extra
  have hCoreTail (u : Fin n) (j : Fin extra) : core u ≠ arenaTail n rounds extra j := by
    intro h
    have hv := congrArg Fin.val h
    change u.val = n+326*rounds+j.val at hv
    omega
  funext j
  by_cases hCore : j ∈ Set.range core
  · obtain ⟨u,rfl⟩ := hCore
    rw [Steane.replaceBits_inside core]
    change Steane.replaceBits e x point (core u) = v u
    rw [← L.placement_core rounds u,Steane.replaceBits_inside]
    exact congrFun (runtimeReplyBasis_core v tape raw) u
  · rw [Steane.replaceBits_outside _ _ _ _ hCore]
    by_cases hRaw : j ∈ Set.range report
    · obtain ⟨u,rfl⟩ := hRaw
      rw [Steane.replaceBits_inside report]
      change Steane.replaceBits e x point (arenaTail n rounds extra (L.report u)) = raw u
      rw [← L.placement_report rounds u,Steane.replaceBits_inside]
      exact congrFun (runtimeReplyBasis_report v tape raw) u
    · rw [Steane.replaceBits_outside _ _ _ _ hRaw]
      by_cases hTape : j ∈ Set.range (fun u => arenaTail n rounds extra (L.tape u))
      · obtain ⟨u,rfl⟩ := hTape
        change Steane.replaceBits e x point (arenaTail n rounds extra (L.tape u)) = tape u
        rw [← L.placement_tape rounds u,Steane.replaceBits_inside]
        exact congrFun (runtimeReplyBasis_tape v tape raw) u
      · apply Steane.replaceBits_outside
        rintro ⟨u,hu⟩
        rcases L.placement_mem_core_or_bank rounds u with h | h | h
        · exact hCore (hu ▸ h)
        · exact hTape (hu ▸ h)
        · exact hRaw (hu ▸ h)

/-- A literal reply on a placed prepared slot is the original projected
response for the current tape assignment and untouched spectator history. -/
theorem circuit_prepared_fiber {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (msg : Str) (ψ : QState (arenaWidth n rounds extra)) (x : Qubits (arenaWidth n rounds extra)) :
    let e := L.placement rounds
    let tape (v : Qubits (arenaWidth n rounds extra)) := v ∘ arenaTail n rounds extra ∘ L.tape
    let report (v : Qubits (arenaWidth n rounds extra)) := v ∘ arenaTail n rounds extra ∘ L.report
    (∀ y, let q := Steane.replaceBits e x y
      ψ q ≠ 0 → (∀ j, tape q (L.bank.input j) = (padEnc msg).getD j.val false) ∧
        (∀ j, tape q (L.bank.scratch j) = false) ∧ report q = (fun _ => false)) →
    let φ : QState n := fun v => ψ (Steane.replaceBits e x (runtimeReplyBasis v (tape x) (fun _ : Fin s.outW.length => false)))
    runLayered (L.circuit rounds) ψ x = response (some s) msg φ (report x) (x ∘ arenaCore n rounds extra) := by
  intro e tape report hReady φ
  let point := x ∘ e
  let localState : QState (n+L.tapeWidth+s.outW.length) := fun y => ψ (Steane.replaceBits e x y)
  have hTape (y : Qubits (n+L.tapeWidth+s.outW.length)) : tape (Steane.replaceBits e x y) =
      y ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ packetWire n L.tapeWidth := by
    funext j
    change Steane.replaceBits e x y (arenaTail n rounds extra (L.tape j)) = _
    rw [← L.placement_tape rounds j]
    exact Steane.replaceBits_inside e x y _
  have hReport (y : Qubits (n+L.tapeWidth+s.outW.length)) : report (Steane.replaceBits e x y) =
      y ∘ packetWire (n+L.tapeWidth) s.outW.length := by
    funext j
    change Steane.replaceBits e x y (arenaTail n rounds extra (L.report j)) = _
    rw [← L.placement_report rounds j]
    exact Steane.replaceBits_inside e x y _
  have hLocal (y : Qubits (n+L.tapeWidth+s.outW.length)) (hy : localState y ≠ 0) := by
    have h := hReady y hy
    rw [hTape,hReport] at h
    exact h
  have hTapePoint : point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ packetWire n L.tapeWidth = tape x := by
    funext j
    change x (e (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth j))) = x (arenaTail n rounds extra (L.tape j))
    rw [L.placement_tape]
  have hRawPoint : point ∘ packetWire (n+L.tapeWidth) s.outW.length = report x := by
    funext j
    change x (e (packetWire (n+L.tapeWidth) s.outW.length j)) = x (arenaTail n rounds extra (L.report j))
    rw [L.placement_report]
  have hCorePoint : point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth = x ∘ arenaCore n rounds extra := by
    funext j
    change x (e (coreWire (n+L.tapeWidth) s.outW.length (coreWire n L.tapeWidth j))) = x (arenaCore n rounds extra j)
    rw [L.placement_core]
  rw [circuit,Steane.runEmbedded_apply]
  change runLayered (runtimeRecord s L.bank) localState point = _
  have hPhi : (fun v => localState (runtimeReplyBasis v
      (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ packetWire n L.tapeWidth) (fun _ : Fin s.outW.length => false))) = φ := by
    rw [hTapePoint]
  calc
    _ = response (some s) msg _ (point ∘ packetWire (n+L.tapeWidth) s.outW.length)
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth) :=
      runtimeRecord_slices s L.bank msg localState hLocal point
    _ = response (some s) msg φ (point ∘ packetWire (n+L.tapeWidth) s.outW.length)
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth) :=
      congrArg (fun state => response (some s) msg state (point ∘ packetWire (n+L.tapeWidth) s.outW.length)
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth)) hPhi
    _ = response (some s) msg φ (report x) (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth) :=
      congrArg (fun r : Qubits s.outW.length => response (some s) msg φ r
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth)) hRawPoint
    _ = _ := congrArg (response (some s) msg φ (report x)) hCorePoint

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts
