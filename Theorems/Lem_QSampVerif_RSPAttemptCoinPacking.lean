import Theorems.Lem_QSampVerif_RSPAttemptCoinSplit

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity

/-- Unframed private coin cells in the original verifier order. -/
def RSPAttemptCoins.rawWord {S : QFHEScheme} {κ L bits : ℕ} (c : RSPAttemptCoins S κ L bits) : Str :=
  List.ofFn c.keep++List.ofFn c.test++List.ofFn c.tags++List.ofFn c.equatorial++
    List.ofFn c.keygen++List.ofFn c.encrypt

theorem RSPAttemptCoins.rawWord_length {S : QFHEScheme} {κ L bits : ℕ} (c : RSPAttemptCoins S κ L bits) :
    c.rawWord.length = rspAttemptCoinWidth S κ L bits := by
  simp only [RSPAttemptCoins.rawWord,List.length_append,List.length_ofFn,rspAttemptCoinWidth]

private theorem getD_block {n : ℕ} (before after : Str) (w : Qubits n) (j : Fin n) :
    (before++List.ofFn w++after).getD (before.length+j.val) false = w j := by
  have hBefore : before.length ≤ before.length+j.val := Nat.le_add_right ..
  have hBlock : j.val < (List.ofFn w).length := by simpa only [List.length_ofFn] using j.isLt
  rw [List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right hBefore,Nat.add_sub_cancel_left,
    List.getElem?_append_left hBlock,List.getElem?_ofFn,dif_pos j.isLt]
  rfl

/-- The verifier reads a complete packed coin row at its original block
address, even with arbitrary earlier and later bytes. -/
theorem rspAttemptCoinsAt_rawWord {S : QFHEScheme} {κ L bits : ℕ} (i : ℕ)
    (c : RSPAttemptCoins S κ L bits) (before after : Str)
    (hBefore : before.length = i*rspAttemptCoinWidth S κ L bits) :
    rspAttemptCoinsAt S κ L bits i (before++c.rawWord++after) = c := by
  let k := List.ofFn c.keep
  let t := List.ofFn c.test
  let g := List.ofFn c.tags
  let θ := List.ofFn c.equatorial
  let f := List.ofFn c.keygen
  let e := List.ofFn c.encrypt
  have h1 : before++c.rawWord++after = before++k++(t++g++θ++f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h2 : before++c.rawWord++after = (before++k)++t++(g++θ++f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h3 : before++c.rawWord++after = (before++k++t)++g++(θ++f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h4 : before++c.rawWord++after = (before++k++t++g)++θ++(f++e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h5 : before++c.rawWord++after = (before++k++t++g++θ)++f++(e++after) := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  have h6 : before++c.rawWord++after = (before++k++t++g++θ++f)++e++after := by
    simp only [RSPAttemptCoins.rawWord,k,t,g,θ,f,e,List.append_assoc]
  apply RSPAttemptCoins.ext
  · funext j
    change (before++c.rawWord++after).getD (i*rspAttemptCoinWidth S κ L bits+j.val) false = _
    rw [h1,← hBefore]
    exact getD_block before _ c.keep j
  · funext j
    change (before++c.rawWord++after).getD (i*rspAttemptCoinWidth S κ L bits+bits+j.val) false = _
    rw [h2,← hBefore,← show (before++k).length = before.length+bits by simp only [List.length_append,List.length_ofFn,k]]
    exact getD_block (before++k) _ c.test j
  · funext j
    change (before++c.rawWord++after).getD (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+j.val) false = _
    rw [h3,← hBefore,← show (before++k++t).length = before.length+bits+(bits+120) by simp only [List.length_append,List.length_ofFn,k,t]]
    exact getD_block (before++k++t) _ c.tags j
  · funext j
    change (before++c.rawWord++after).getD
      (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+tagSampleBits bits+j.val) false = _
    rw [h4,← hBefore,← show (before++k++t++g).length = before.length+bits+(bits+120)+tagSampleBits bits by simp only [List.length_append,List.length_ofFn,k,t,g]]
    exact getD_block (before++k++t++g) _ c.equatorial j
  · funext j
    change (before++c.rawWord++after).getD
      (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+tagSampleBits bits+2+j.val) false = _
    rw [h5,← hBefore,← show (before++k++t++g++θ).length = before.length+bits+(bits+120)+tagSampleBits bits+2 by simp only [List.length_append,List.length_ofFn,k,t,g,θ]]
    exact getD_block (before++k++t++g++θ) _ c.keygen j
  · funext j
    change (before++c.rawWord++after).getD
      (i*rspAttemptCoinWidth S κ L bits+bits+(bits+120)+tagSampleBits bits+2+S.genCoins κ L+j.val) false = _
    rw [h6,← hBefore,← show (before++k++t++g++θ++f).length =
      before.length+bits+(bits+120)+tagSampleBits bits+2+S.genCoins κ L by simp only [List.length_append,List.length_ofFn,k,t,g,θ,f]]
    exact getD_block (before++k++t++g++θ++f) _ c.encrypt j

/-- Concatenating the encoded attempt rows uses precisely the verifier
clock's private tape interval. -/
theorem rspAttemptCoins_rawWords_length {S : QFHEScheme} {κ L bits : ℕ} (rows : List (RSPAttemptCoins S κ L bits)) :
    (rows.flatMap RSPAttemptCoins.rawWord).length = rows.length*rspAttemptCoinWidth S κ L bits := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.length_append,RSPAttemptCoins.rawWord_length,ih,List.length_cons,Nat.succ_mul]
    ac_rfl

theorem rspAttemptCoinsAt_rawWords {S : QFHEScheme} {κ L bits : ℕ} (rows : List (RSPAttemptCoins S κ L bits))
    (later : Str) (i : Fin rows.length) :
    rspAttemptCoinsAt S κ L bits i.val (rows.flatMap RSPAttemptCoins.rawWord++later) = rows[i] := by
  let pre := rows.take i.val
  let post := rows.drop (i.val+1)
  have hSplit : rows = pre++rows[i]::post := by
    change rows = rows.take i.val ++ rows[i.val] :: rows.drop (i.val+1)
    rw [← List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
  have hBefore : (pre.flatMap RSPAttemptCoins.rawWord).length = i.val*rspAttemptCoinWidth S κ L bits := by
    simp only [rspAttemptCoins_rawWords_length,pre,List.length_take,Nat.min_eq_left i.isLt.le]
  have hTape : rows.flatMap RSPAttemptCoins.rawWord++later =
      pre.flatMap RSPAttemptCoins.rawWord++rows[i].rawWord++(post.flatMap RSPAttemptCoins.rawWord++later) := by
    conv_lhs => rw [hSplit]
    simp only [List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw [hTape]
  exact rspAttemptCoinsAt_rawWord i.val rows[i] _ _ hBefore

end QSampVerif.HNTest
