import Theorems.Lem_QSampVerif_NativePublicResidualSavedLabel
import Theorems.Lem_QSampVerif_NativePublicReplyInstrument

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

/-- The literal signed residual has the security bound when the
continuation reads protected raw and label bits as controls. It uses
the provided advantages of the same concrete native experiments. -/
theorem nativePublicSourceResidual_controls_abs_le {n : ℕ} (S : QFHEScheme) (κ L K C : ℕ)
    (first B : RoundStep n) (prep : Layered n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (hRef : reference.jointSize ≤ 3)
    (body : Layered ((nativePublicRetainedBase first prep).dataSize K C))
    (answer : Fin ((nativePublicRetainedBase first prep).dataSize K C)) (η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ C)
    (hAdv : ∀ (word : PublicSourceResidualWord) (q p : Question 9), q.jointSize ≤ 3 → p.jointSize ≤ 3 →
      indcpaAdvantage S κ L (nativePublicResidualAdversary first B prep anchor axes K C
        (publicResidualCopyLabel first prep K C ++ body) answer word q p) ≤ η)
    (hProtectedRaw : ∀ l ∈ body, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ j)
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
  apply publicSourceResidualScore_abs_le _ axes reference η hRef
  intro word q p hq hp
  let choose (b : Bool) := if b then p else q
  have hc (b : Bool) : (choose b).jointSize ≤ 3 := by cases b <;> assumption
  have hFits (b : Bool) (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) :
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ K ∧ (S.enc κ keys.1 ((choose b).fixedCode (Question.frameWidth 9)) (List.ofFn e)).length ≤ C :=
    hCap g e _ (sourceQuestion_frame_length (choose b) (hc b))
  have hProtected : ∀ l ∈ complete, ∀ g ∈ l, ∀ j, historyMixingWire g = some j →
      ∀ r : Fin (first.outW.map (regularTagInputWire n)).length,
        coreWire (regularTagWidth n + (first.outW.map (regularTagInputWire n)).length)
          ((nativePublicRetainedBase first prep).packetSize K C)
          (packetWire (regularTagWidth n) (first.outW.map (regularTagInputWire n)).length r) ≠ j := by
    intro l hl g hg j hj r
    rcases List.mem_append.mp hl with hl | hl
    · exact publicResidualCopyLabel_preserves_raw first prep K C l hl g hg j hj r
    · exact hProtectedRaw l hl g hg j hj r
  let circuit := nativePublicResidualBody first B prep anchor axes K C complete word
  have he := nativePublicSourceBranchValue_eq_indcpa S κ L K C first prep (regularTagInputWire n) (retainedFlagWire n)
    circuit answer choose hc hFits
    (publicSourceChartBody_protected first prep K C (nativeMarkedExtraction B anchor ++ word.circuit n axes) complete hProtected)
  change |nativePublicResidualWordValue S κ L K C first B prep anchor axes complete answer word q -
    nativePublicResidualWordValue S κ L K C first B prep anchor axes complete answer word p| =
    indcpaAdvantage S κ L (nativePublicResidualAdversary first B prep anchor axes K C complete answer word q p) at he
  exact he.trans_le (hAdv word q p hq hp)

end QSampVerif.HNTest.NativeLabel
