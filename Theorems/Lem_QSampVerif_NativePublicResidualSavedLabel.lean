import Theorems.Lem_QSampVerif_NativePublicResidualProtectedReadout

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket HonestSourceEval
open scoped Matrix Classical

/-- Move the history projection through a physical copy and preserve the
saved record through the downstream readout. The original record can
subsequently be reset or reused. -/
theorem nativeWordReadout_historyFiber_sum_copy {m : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
    (copy body : Layered m) (answer : Fin m) (before saved : Qubits m → H) (ψ : QState m)
    (hCopy : ∀ h, markedHistoryFiber saved h (runLayered copy ψ) = runLayered copy (markedHistoryFiber before h ψ))
    (hRead : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ x b, saved (Function.update x j b) = saved x) :
    nativeWordReadout (copy ++ body) answer (Matrix.vecMulVec ψ (star ψ)) =
      ∑ h : H, nativeWordReadout (copy ++ body) answer
        (Matrix.vecMulVec (markedHistoryFiber before h ψ) (star (markedHistoryFiber before h ψ))) := by
  simp only [nativeWordReadout_append,LinearMap.comp_apply,nativeWordChannel_dyad]
  rw [nativeWordReadout_historyFiber_sum body answer saved hRead]
  simp only [hCopy]

private theorem nativeGather_historyFiber_copy {m k : ℕ} (L : NativeWireGather.Layout m k k)
    (hRoute : ∀ i, L.route i = some i) (ψ : QState m)
    (hFresh : ∀ x, ψ x ≠ 0 → x ∘ L.output = (fun _ => false)) (v : Qubits k) :
    markedHistoryFiber (fun x => x ∘ L.output) v (runLayered (NativeWireGather.circuit L) ψ) =
      runLayered (NativeWireGather.circuit L) (markedHistoryFiber (fun x => x ∘ L.input) v ψ) := by
  funext x
  simp only [markedHistoryFiber,NativeWireGather.run_circuit]
  let y := NativeWireGather.gatherBasis L x
  change (if x ∘ L.output = v then ψ y else 0) = if y ∘ L.input = v then ψ y else 0
  by_cases hy : ψ y = 0
  · simp [hy]
  · have hInput : y ∘ L.input = x ∘ L.input := by
      funext i
      exact NativeWireGather.gatherBasis_outside _ _ _ (fun ⟨j, h⟩ => L.disjoint i j h.symm)
    have hCopy : x ∘ L.output = y ∘ L.input := by
      funext i
      have hBit := NativeWireGather.gatherBasis_output L x i
      have hZero := congrFun (hFresh y hy) i
      simp [NativeWireGather.gathered,hRoute] at hBit
      have hX := hBit.symm.trans hZero
      have hEq : x (L.output i) = x (L.input i) := by
        cases hO : x (L.output i) <;> cases hI : x (L.input i) <;> simp [hO,hI] at hX ⊢
      exact hEq.trans (congrFun hInput i).symm
    rw [hCopy]

/-- Use nine clean interpreter scratch slots in the physical CPA packet
bank. The proof uses only the exact initialized packet state. -/
def publicResidualSavedLabelBank {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    Fin 9 ↪ Fin ((nativePublicRetainedBase first prep).dataSize K C) :=
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let T := nativePublicRetainedBase first prep
  let out := T.first.inW.length
  let p := T.packetSize K C
  let work : Fin 9 ↪ Fin p := ⟨fun j => ⟨inputs K C + out + out*5 + j.val, by
    change inputs K C + out + out*5 + j.val < inputs K C + NativeProgramInterpreter.width out out 5
    unfold NativeProgramInterpreter.width
    omega⟩,fun i j h => Fin.ext (by have hs := congrArg Fin.val h; dsimp only at hs; omega)⟩
  work.trans (packetWire (m+r) p)

private theorem publicResidualRecordKet_savedLabel_blank {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (ek ct : Str) (a : Qubits first.outW.length) (ψ : QState (regularTagWidth n))
    (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C))
    (hx : publicResidualRecordKet first prep K C ek ct a ψ x ≠ 0) :
    x ∘ publicResidualSavedLabelBank first prep K C = (fun _ => false) := by
  let m := regularTagWidth n
  let r := (first.outW.map (regularTagInputWire n)).length
  let T := nativePublicRetainedBase first prep
  let out := T.first.inW.length
  let p := T.packetSize K C
  let raw : Qubits r := placedFirstReplyEquiv first.outW (regularTagInputWire n) a
  let tape := Steane.replaceBits (outputWire K C out) (initial K C out ek ct)
    (fun j => (padEnc (tup [ek,ct])).getD j.val false)
  let y : Qubits (m+r+p) := x
  have hTape : y ∘ packetWire (m+r) p = tape := by
    by_contra hn
    apply hx
    change withPacket (withPacket ψ raw) tape y = 0
    exact if_neg hn
  funext i
  let slot : Fin p := ⟨inputs K C + out + out*5 + i.val, by
    change inputs K C + out + out*5 + i.val < inputs K C + NativeProgramInterpreter.width out out 5
    unfold NativeProgramInterpreter.width
    omega⟩
  change (y ∘ packetWire (m+r) p) slot = false
  rw [hTape]
  have hData : slot ∉ Set.range (outputWire K C out) := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change inputs K C + j.val = inputs K C + out + out*5 + i.val at h
    omega
  have hInput : slot ∉ Set.range (inputWire K C out) := by
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change j.val = inputs K C + out + out*5 + i.val at h
    omega
  unfold tape initial
  rw [Steane.replaceBits_outside _ _ _ _ hData,Steane.replaceBits_outside _ _ _ _ hInput]

private def residualSavedLabelLayout {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    NativeWireGather.Layout ((nativePublicRetainedBase first prep).dataSize K C) 9 9 where
  input := (retainedLabelLayout n).report.trans ⟨protectedSourceChartWire first prep K C,by
    intro i j h
    exact (coreWire _ _).injective ((coreWire _ _).injective (show coreWire _ _ (coreWire _ _ i) =
      coreWire _ _ (coreWire _ _ j) from h))⟩
  output := publicResidualSavedLabelBank first prep K C
  disjoint := by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := ((retainedLabelLayout n).report i).isLt
    change ((retainedLabelLayout n).report i).val = regularTagWidth n +
      (first.outW.map (regularTagInputWire n)).length +
      (inputs K C + (nativePublicRetainedBase first prep).first.inW.length +
       (nativePublicRetainedBase first prep).first.inW.length * 5 + j.val) at hv
    omega
  route := some

/-- Copy the reconstructed answer before any later circuit can recycle
its old wires. The saved copy is in the original public experiment's
clean work bank, with no expansion of its address space. -/
def publicResidualCopyLabel {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    Layered ((nativePublicRetainedBase first prep).dataSize K C) :=
  NativeWireGather.circuit (residualSavedLabelLayout first prep K C)

theorem publicResidualCopyLabel_size {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ) :
    numInstr (publicResidualCopyLabel first prep K C) ≤ 9 := NativeWireGather.circuit_numInstr_le _

/-- The copied label supports the same residual identity while allowing
the original work wires to be reset, reused, or returned to the core. -/
theorem publicResidualSuffixMatches_of_savedLabel {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C))
    (hOff : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, publicResidualSavedLabelBank first prep K C i ≠ j)
    (w : PublicSourceResidualWord) (q : Question 9) :
    let complete := publicResidualCopyLabel first prep K C ++ body
    PublicResidualSuffixMatches S κ L K C first B prep anchor axes complete answer w q
      (publicResidualProtectedFinish first prep K C complete answer) := by
  intro complete r keys ct ψ state packed
  let L := residualSavedLabelLayout first prep K C
  let before (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) := x ∘ L.input
  let saved (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) := x ∘ L.output
  have hCopy (v : Qubits 9) : markedHistoryFiber saved v (runLayered (publicResidualCopyLabel first prep K C) packed) =
      runLayered (publicResidualCopyLabel first prep K C) (markedHistoryFiber before v packed) :=
    nativeGather_historyFiber_copy L (fun _ => rfl) packed
      (publicResidualRecordKet_savedLabel_blank first prep K C keys.2 ct r.2.2 state) v
  have hSaved (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C))) (hl : l ∈ body)
      (g : Instr ((nativePublicRetainedBase first prep).dataSize K C)) (hg : g ∈ l)
      (j : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hj : historyMixingWire g = some j)
      (x : Qubits ((nativePublicRetainedBase first prep).dataSize K C)) (b : Bool) :
      saved (Function.update x j b) = saved x := by
    funext i
    exact Function.update_of_ne (hOff l hl g hg j hj i) b x
  have hSum := nativeWordReadout_historyFiber_sum_copy (publicResidualCopyLabel first prep K C) body answer before saved packed hCopy hSaved
  rw [hSum]
  apply Finset.sum_congr rfl
  intro v _
  have hFiber : markedHistoryFiber before v packed = publicResidualRecordKet first prep K C keys.2 ct r.2.2
      (markedHistoryFiber (fun x => x ∘ (retainedLabelLayout n).report) v state) :=
    publicRecordKet_labelFiber first prep K C keys.2 ct r.2.2 v state
  rw [hFiber]
  exact (publicResidualProtectedFinish_branch first prep K C complete answer keys.2 ct r.2.2 v state).symm

private theorem publicResidualCopyLabel_preserves_raw {n : ℕ} (first : RoundStep n) (prep : Layered n) (K C : ℕ)
    (l : List (Instr ((nativePublicRetainedBase first prep).dataSize K C))) (hl : l ∈ publicResidualCopyLabel first prep K C)
    (g : Instr ((nativePublicRetainedBase first prep).dataSize K C)) (hg : g ∈ l)
    (u : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (hMix : historyMixingWire g = some u)
    (i : Fin (first.outW.map (regularTagInputWire n)).length) :
    coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
      ((nativePublicRetainedBase first prep).packetSize K C)
      (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length i) ≠ u := by
  let L := residualSavedLabelLayout first prep K C
  change l ∈ NativeWireGather.circuit L at hl
  rw [NativeWireGather.circuit_eq_templates] at hl
  rcases List.mem_flatMap.mp hl with ⟨j,_,hj⟩
  simp only [show L.route j = some j from rfl, NativeWireGather.copyTemplate_embed,List.mem_singleton] at hj
  subst l
  have hG := List.mem_singleton.mp hg
  subst g
  have hU : L.output j = u := Option.some.inj hMix
  rw [← hU]
  intro hEq
  have hVal := congrArg Fin.val hEq
  change regularTagWidth n + i.val = regularTagWidth n + (first.outW.map (regularTagInputWire n)).length +
    (inputs K C + (nativePublicRetainedBase first prep).first.inW.length +
      (nativePublicRetainedBase first prep).first.inW.length * 5 + j.val) at hVal
  omega

/-- The actual protected-copy continuation realizes the literal signed
residual bound and can reuse the chart's old report wires after copying. -/
theorem nativePublicSourceResidual_savedLabel_filteredSum_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hSize : ∀ (word : PublicSourceResidualWord) (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      ((nativePublicResidualAdversary first B prep anchor axes K C (publicResidualCopyLabel first prep K C ++ body)
        answer word q p).size : ℝ) ≤ σ)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η)
    (hProtectedRaw : ∀ l ∈ body, ∀ g ∈ l, ∀ u, historyMixingWire g = some u →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ u)
    (hSaved : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ i, publicResidualSavedLabelBank first prep K C i ≠ j) :
    let ψ := runLayered prep (zeroState n)
    let complete := publicResidualCopyLabel first prep K C ++ body
    let finish := publicResidualProtectedFinish first prep K C complete answer
    |∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9, finish (packet.1,packet.2,v)
      (nativeSourceFilteredResidualMap S κ L first B anchor axes reference (nativeSourcePublicSelection S κ L first packet)
        (Matrix.vecMulVec ψ (star ψ)) v)| ≤ 20 * η := by
  intro ψ complete finish
  rw [← nativePublicSourceResidual_eq_filteredSum S κ L K C first B prep anchor axes complete answer reference finish
    (fun word q _ => publicResidualSuffixMatches_of_savedLabel S κ L K C first B prep anchor axes body answer hSaved word q)]
  apply nativePublicSourceResidual_abs_le S κ L K C first B prep anchor axes reference hRef complete answer σ η hCap hSize hSecure
  intro l hl g hg u hu i
  rcases List.mem_append.mp hl with hl | hl
  · exact publicResidualCopyLabel_preserves_raw first prep K C l hl g hg u hu i
  · exact hProtectedRaw l hl g hg u hu i

end QSampVerif.HNTest.NativeLabel
