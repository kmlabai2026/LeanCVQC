import Theorems.Lem_QSampVerif_RSPAttemptReplay

set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity
open HonestSourceEval UnaryTupleArithmetic

/-- Reconstruct the original two-field encrypted question and its private
secret key from the original keygen/encryption coin fields. -/
theorem rspEncryptedPacketWithKey_polytime {S : QFHEScheme} (hS : S.Efficient) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (κ L : ℕ) (g question e : Str),
      let keys := S.gen κ L g
      f (tup [unary κ, unary L, g, question, e]) =
        tup [keys.1, tup [keys.2, S.enc κ keys.1 question e]] := by
  obtain ⟨_, _, _, _, ⟨gen, hGen, hg⟩, ⟨enc, hEnc, he⟩, _⟩ := hS
  choose field hField hF using (fun i : Fin 5 => tupField_polytime i)
  choose key hKey hK using (fun i : Fin 2 => tupField_polytime i)
  let genInput (w : Str) := tup [field 0 w, field 1 w, field 2 w]
  have hGenInput : PolyTimeComputable genInput := by
    apply tuple_polytime [field 0, field 1, field 2]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    all_goals apply hField
  let keys := gen ∘ genInput
  have hKeys : PolyTimeComputable keys := hGen.comp hGenInput
  let sk := key 0 ∘ keys
  let ek := key 1 ∘ keys
  have hSk : PolyTimeComputable sk := (hKey 0).comp hKeys
  have hEk : PolyTimeComputable ek := (hKey 1).comp hKeys
  let encInput (w : Str) := tup [field 0 w, sk w, field 3 w, field 4 w]
  have hEncInput : PolyTimeComputable encInput := by
    apply tuple_polytime [field 0, sk, field 3, field 4]
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hSk
    · exact hField 3
    · exact hField 4
  refine ⟨fun w => tup [sk w, tup [ek w, enc (encInput w)]],
    hSk.tup2 (hEk.tup2 (hEnc.comp hEncInput)), ?_⟩
  intro κ L g question e
  let w := tup [unary κ, unary L, g, question, e]
  have hw : w = tup (List.ofFn (![unary κ, unary L, g, question, e] : Fin 5 → Str)) := rfl
  have hRun : keys w = tup [(S.gen κ L g).1, (S.gen κ L g).2] := by
    dsimp only [keys, genInput, Function.comp_apply]
    rw [hw, hF, hF, hF]
    exact hg κ L g
  have hSecret : sk w = (S.gen κ L g).1 := by
    dsimp only [sk, Function.comp_apply]
    rw [hRun]
    exact hK 0 ![(S.gen κ L g).1, (S.gen κ L g).2]
  have hEval : ek w = (S.gen κ L g).2 := by
    dsimp only [ek, Function.comp_apply]
    rw [hRun]
    exact hK 1 ![(S.gen κ L g).1, (S.gen κ L g).2]
  have hCipher : enc (encInput w) = S.enc κ (S.gen κ L g).1 question e := by
    dsimp only [encInput]
    rw [hSecret, hw, hF, hF, hF]
    exact he κ (S.gen κ L g).1 question e
  change tup [sk w, tup [ek w, enc (encInput w)]] = _
  rw [hSecret, hEval, hCipher]

end QSampVerif.HNTest
