import Theorems.Lem_QSampVerif_NativePublicResidualSavedLabel
import Theorems.Lem_QSampVerif_NativePublicResidualBudget

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- Embedding the physical continuation uses only its declared wires.
In particular it cannot mix the saved original raw records. -/
theorem embeddedSuffix_mixing_mem {m d : ℕ} (e : Fin d ↪ Fin m) (G : Layered d)
    (l : List (Instr m)) (hl : l ∈ Steane.embedCircuit e G) (g : Instr m) (hg : g ∈ l)
    (j : Fin m) (hj : historyMixingWire g = some j) : j ∈ Set.range e := by
  unfold Steane.embedCircuit at hl
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨gate,_,rfl⟩ := List.mem_map.mp hg
  cases gate with
  | h i => exact ⟨i,Option.some.inj hj⟩
  | x i => exact ⟨i,Option.some.inj hj⟩
  | cnot i k hk => exact ⟨k,Option.some.inj hj⟩
  | s i => cases hj
  | t i => cases hj

/-- The same protected continuation works for all twenty signed queries
of a selected residual. Wires carrying the copied raw reply and saved
label stay outside the physical continuation's layout. -/
theorem nativePublicSourceResidual_placedSuffix_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    {d : ℕ} (e : Fin d ↪ Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (G : Layered d) (readout : Fin d) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (k : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn k)).length ≤ C)
    (hBudget : (nativePublicResidualAdversaryBudget first B prep anchor K C (9+numInstr G) : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hRaw : ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
      coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
        ((nativePublicRetainedBase first prep).packetSize K C)
        (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ∉ Set.range e)
    (hSaved : ∀ i, publicResidualSavedLabelBank first prep K C i ∉ Set.range e)
    (test : NativeSourcePublicRecord → Matrix (RetainedBasis n) (RetainedBasis n) ℂ →ₗ[ℝ] ℝ) :
    let ψ := runLayered prep (zeroState n)
    let body := publicResidualCopyLabel first prep K C ++ Steane.embedCircuit e G
    let finish := publicResidualProtectedFinish first prep K C body (e readout)
    let ρ (packet : Str × Str) (v : Qubits 9) := nativeSourceFilteredResidualMap S κ L first B anchor axes reference
      (nativeSourcePublicSelection S κ L first packet) (Matrix.vecMulVec ψ (star ψ)) v
    (∀ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∀ v : Qubits 9,
      finish (packet.1,packet.2,v) (ρ packet v) = test (packet.1,packet.2,v) (ρ packet v)) →
    |∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      test (packet.1,packet.2,v) (ρ packet v)| ≤ 20*η := by
  intro ψ body finish ρ hMatch
  have hGates : numInstr body ≤ 9+numInstr G := by
    have hAppend {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    simp only [body,hAppend,NativeRoutedLookup.embedCircuit_numInstr]
    exact Nat.add_le_add_right (publicResidualCopyLabel_size first prep K C) _
  have hSize (w : PublicSourceResidualWord) (q p : Question 9) (hq : q.jointSize ≤ 3) (hp : p.jointSize ≤ 3) :
      ((nativePublicResidualAdversary first B prep anchor axes K C body (e readout) w q p).size : ℝ) ≤ σ := by
    have h := nativePublicResidualAdversary_size_le first B prep anchor axes K C body (e readout) w q p hq hp
    have he : nativePublicResidualAdversaryBudget first B prep anchor K C (numInstr body) ≤
      nativePublicResidualAdversaryBudget first B prep anchor K C (9+numInstr G) := by
      unfold nativePublicResidualAdversaryBudget
      exact Nat.add_le_add_left hGates _
    exact (by exact_mod_cast h.trans he : _ ≤ _).trans hBudget
  have hOffRaw (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C)))
      (hl : l ∈ Steane.embedCircuit e G) (g : Instr ((nativePublicRetainedBase first prep).dataSize K C))
      (hg : g ∈ l) (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (r : Fin (first.outW.map (regularTagInputWire n)).length) :
      coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
        ((nativePublicRetainedBase first prep).packetSize K C)
        (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ j := by
    intro he
    exact hRaw r (he ▸ embeddedSuffix_mixing_mem e G l hl g hg j hj)
  have hOffSaved (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C)))
      (hl : l ∈ Steane.embedCircuit e G) (g : Instr ((nativePublicRetainedBase first prep).dataSize K C))
      (hg : g ∈ l) (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (i : Fin 9) : publicResidualSavedLabelBank first prep K C i ≠ j := by
    intro he
    exact hSaved i (he ▸ embeddedSuffix_mixing_mem e G l hl g hg j hj)
  have hBound := nativePublicSourceResidual_savedLabel_filteredSum_abs_le S κ L K C first B prep anchor axes reference hRef
    (Steane.embedCircuit e G) (e readout) σ η hCap hSize hSecure hOffRaw hOffSaved
  have hEq : (∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      finish (packet.1,packet.2,v) (ρ packet v)) =
    ∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      test (packet.1,packet.2,v) (ρ packet v) := by
    apply Finset.sum_congr rfl
    intro packet hp
    exact Finset.sum_congr rfl (fun v _ => hMatch packet hp v)
  change |(∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
      finish (packet.1,packet.2,v) (ρ packet v))| ≤ 20*η at hBound
  exact hEq ▸ hBound

end QSampVerif.HNTest.NativeLabel
