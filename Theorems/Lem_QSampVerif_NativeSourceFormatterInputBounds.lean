import Theorems.Lem_QSampVerif_NativeSourceFormatterBudget
import Theorems.Lem_QSampVerif_NativeSourceTapeCanonicalAttempt
import Theorems.Lem_QSampVerif_NativeSourceCanonicalPhase
import Theorems.Lem_QSampVerif_HNChshCpaResources

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativeTapeTemplate
open scoped Classical

private theorem sourceAttemptPair_length (a b : Str) : (tup [a,b]).length = 2*(a.length+b.length)+2 := by
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length]
  omega

private theorem sourceAttemptFirstTemplate_length (r s : ℕ) :
    (nativeSourceAttemptFirstTemplate r s).length = r := by
  simp [nativeSourceAttemptFirstTemplate]

private theorem sourceAttemptSecondTemplate_length (r s : ℕ) :
    (nativeSourceAttemptSecondTemplate r s).length = s := by
  simp [nativeSourceAttemptSecondTemplate]

/-- The actual fixed vote and diagnosis inputs are bounded by one
polynomial in the raw reply widths, public setup and original code.
The bound applies to every private ciphertext and forced setting. -/
theorem nativeSourceFormatterInput_polynomial {S : QFHEScheme} (hS : S.Efficient) :
    ∃ poly : Polynomial ℕ,
      ∀ {κ L bits : ℕ} (r s : ℕ) (coins : RSPAttemptCoins S κ L bits) (code : Str) (axes : SourceAxisRequest),
        let m := κ+L+bits+r+s+code.length
        (nativeSourceCanonicalVoteTemplate r s coins code).length ≤ poly.eval m ∧
        (nativeSourceCanonicalDiagnosisTemplate r s axes coins code).length ≤ poly.eval m := by
  obtain ⟨key,cipher,hPacket⟩ := sourcePacketLengths_polynomial hS
  obtain ⟨secret,hSecret⟩ := hS.key_lengths_polynomial
  let poly := 6*(Polynomial.X+key+cipher+secret)+300
  refine ⟨poly,?_⟩
  intro κ L bits r s coins code axes m
  let k := S.gen κ L (List.ofFn coins.keygen)
  have hSk : k.1.length ≤ secret.eval m := by
    have h := hSecret κ L (List.ofFn coins.keygen) List.length_ofFn
    exact (Nat.le_add_right _ _).trans (h.trans (evalNat_monotone secret (by unfold m; omega)))
  have hFrame (q : RSPAttemptRequest)
      (h : (q.first.fixedCode (Question.frameWidth 9)).length = Question.frameWidth 9) :
      (rspAttemptFirstPacket q coins).length ≤ 2*(key.eval m+cipher.eval m)+2 := by
    let msg := q.first.fixedCode (Question.frameWidth 9)
    obtain ⟨hKey,hCipher⟩ := hPacket κ L coins.keygen coins.encrypt msg h
    have hM : κ+L ≤ m := by unfold m; omega
    change (tup [k.2,S.enc κ k.1 msg (List.ofFn coins.encrypt)]).length ≤ _
    rw [sourceAttemptPair_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.add_le_add (hKey.trans (evalNat_monotone key hM)) (hCipher.trans (evalNat_monotone cipher hM)))) 2
  have hPoly : poly.eval m = 6*(m+key.eval m+cipher.eval m+secret.eval m)+300 := by
    simp [poly]
  have hTrial := hFrame (.test (sourceTrial (sampleSourceCoins (bits+120) coins.test)))
    (sourceTest_first_code_length (sampleSourceCoins (bits+120) coins.test))
  have hPrep := hFrame (.prepare axes) (sourcePrepare_code_length axes)
  have hBase : bits+code.length+r+s ≤ m := by unfold m; omega
  constructor
  · unfold nativeSourceCanonicalVoteTemplate
    rw [nativeSourceVoteTemplate_length,List.length_ofFn,sourceAttemptFirstTemplate_length,sourceAttemptSecondTemplate_length,hPoly]
    change 2*(bits+120+k.1.length+
      code.length+(rspAttemptFirstPacket (.test (sourceTrial (sampleSourceCoins (bits+120) coins.test))) coins).length+r+s)+6 ≤ _
    omega
  · unfold nativeSourceCanonicalDiagnosisTemplate
    rw [nativeSourceDiagnosisTemplate_length,sourceAttemptFirstTemplate_length,hPoly]
    have hAxes : (markedDefectAxesCode axes).length = 27 := List.length_ofFn
    change 2*((markedDefectAxesCode axes).length+k.1.length+code.length+(rspAttemptFirstPacket (.prepare axes) coins).length+r)+5 ≤ _
    omega

end QSampVerif.HNTest.NativeLabel
