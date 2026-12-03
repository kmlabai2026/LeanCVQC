import Theorems.Lem_QSampVerif_PriorityShuffleProgram
import Theorems.Lem_QSampVerif_RSPTapeField

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

noncomputable def priorityWordEquiv (width : ℕ) : Fin (2^width) ≃ Qubits width :=
  Equiv.ofBijective (fun p i => p.val.testBit i.val) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    apply Fin.ext
    have hWords : thresholdBits width a.val = thresholdBits width b.val := congrArg List.ofFn h
    exact (thresholdNumber_thresholdBits _ _ a.isLt).symm.trans
      ((congrArg thresholdNumber hWords).trans (thresholdNumber_thresholdBits _ _ b.isLt)),by simp⟩)

/-- Consecutive tape blocks have independent fair priorities under the
uniform law on the entire bit tape. The order within a word is little-endian. -/
noncomputable def priorityTapeEquiv (n width : ℕ) : Qubits (n*width) ≃ (Fin n → Fin (2^width)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.curry (Fin n) (Fin width) Bool).trans (Equiv.piCongrRight fun _ => (priorityWordEquiv width).symm))

def priorityWordBank (tape : Str) (start width n : ℕ) : Str :=
  tup (List.ofFn fun i : Fin n => List.ofFn fun j : Fin width => tape.getD (start+i.val*width+j.val) false)

/-- Cut a private fair tape into fixed-width word fields with public offsets. -/
theorem priorityWordBank_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (tape : Str) (start width n : ℕ), f (tup [tup [tape,unary start,unary width],unary n]) =
      priorityWordBank tape start width n := by
  obtain ⟨read,hRead,hr⟩ := RSPTapeField.read_polytime
  obtain ⟨offset,hOffset,ho⟩ := add (argument (0 : Fin 3))
    (mul (argument 1) (argument 2))
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  choose data hData hD using (fun j : Fin 3 => tupField_polytime j)
  let param (j : Fin 3) := data j ∘ field 0
  have hParam (j : Fin 3) : PolyTimeComputable (param j) := (hData j).comp (hField 0)
  let address (w : Str) := tup [param 1 w,field 1 w,param 2 w]
  have hAddress : PolyTimeComputable address := by
    apply tuple_polytime [param 1,field 1,param 2]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact hParam 1
    · exact hField 1
    · exact hParam 2
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let packet (w : Str) := close (offset (address w)) ++ (close (param 2 w) ++ param 0 w)
  have hPacket : PolyTimeComputable packet :=
    (hClose.comp (hOffset.comp hAddress)).append ((hClose.comp (hParam 2)).append (hParam 0))
  let emit := selfDelim ∘ read ∘ packet
  have hEmit : PolyTimeComputable emit := StringTransducers.selfDelim_polytime.comp (hRead.comp hPacket)
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedRows_polytime hEmit
  refine ⟨f,hf,?_⟩
  intro tape start width n
  let a : Fin 3 → Str := ![tape,unary start,unary width]
  let header := tup (List.ofFn a)
  have hEmitEq (i : ℕ) : emit (tup [header,unary i]) = selfDelim (List.ofFn fun j : Fin width =>
      tape.getD (start+i*width+j.val) false) := by
    let w := tup [header,unary i]
    have h0 : field 0 w = header := hF 0 ![header,unary i]
    have h1 : field 1 w = unary i := hF 1 ![header,unary i]
    have hParamEq (j : Fin 3) : param j w = a j := by
      change data j (field 0 w) = _
      rw [h0]
      exact hD j a
    have hOff : offset (address w) = unary (start+i*width) := by
      dsimp only [address]
      rw [hParamEq 1,h1,hParamEq 2]
      exact ho ![start,i,width]
    have hCloseEq (r : ℕ) : close (unary r) = encNat r := by simp [close,StringTransducers.rewriteBits,encNat,unary]
    change selfDelim (read (close (offset (address w)) ++ (close (param 2 w) ++ param 0 w))) = _
    rw [hOff,show param 2 w = unary width from hParamEq 2,show param 0 w = tape from hParamEq 0,hCloseEq,hCloseEq,hr]
  change f (tup [header,unary n]) = _
  rw [hs,List.flatMap_congr (fun i _ => hEmitEq i)]
  unfold priorityWordBank
  rw [List.ofFn_eq_map]
  simp only [tup,List.flatMap_map]
  have hIndices : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range]
      rfl
  rw [← hIndices,List.flatMap_map]

theorem priorityWordBank_fromFairTape (n width : ℕ) (bits : Qubits (n*width)) :
    priorityWordBank (List.ofFn bits) 0 width n =
      tup (List.ofFn fun i => thresholdBits width (priorityTapeEquiv n width bits i).val) := by
  unfold priorityWordBank
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold thresholdBits
  apply congrArg List.ofFn
  funext j
  have hDecode : priorityWordEquiv width (priorityTapeEquiv n width bits i) j = bits (finProdFinEquiv (i,j)) := by
    change priorityWordEquiv width ((priorityWordEquiv width).symm _) j = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hIndex : (finProdFinEquiv (i,j)).val = 0+i.val*width+j.val := by
    change j.val+width*i.val = 0+i.val*width+j.val
    simp only [Nat.zero_add]
    ac_rfl
  have hj : 0+i.val*width+j.val < (List.ofFn bits).length := by
    rw [List.length_ofFn]
    rw [← hIndex]
    exact (finProdFinEquiv (i,j)).isLt
  rw [List.getD_eq_getElem _ _ hj,List.getElem_ofFn]
  have hSame : (⟨0+i.val*width+j.val,by simpa only [List.length_ofFn] using hj⟩ : Fin (n*width)) =
      finProdFinEquiv (i,j) := Fin.ext hIndex.symm
  rw [hSame]
  exact hDecode.symm

/-- Compile the approximate shuffle from the actual fair-tape bits. -/
theorem priorityShuffleFromTape_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (n width : ℕ) (bits : Qubits (n*width)),
      f (tup [tup [List.ofFn bits,unary 0,unary width],unary n]) =
        tup (List.ofFn fun i => unary (priorityOrder (priorityTapeEquiv n width bits) i).val) := by
  obtain ⟨bank,hBank,hb⟩ := priorityWordBank_polytime
  obtain ⟨rank,hRank,hr⟩ := priorityRanks_polytime
  obtain ⟨size,hSize,hs⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => rank (tup [bank w,size w]),hRank.comp (hBank.tup2 hSize),?_⟩
  intro n width bits
  let header := tup [List.ofFn bits,unary 0,unary width]
  let w := tup [header,unary n]
  change rank (tup [bank w,size w]) = _
  rw [show size w = unary n from hs ![header,unary n],hb (List.ofFn bits) 0 width n,priorityWordBank_fromFairTape]
  exact hr width n _

/-- The permutation read by the executable fair-tape program is within
`n² / 2^width` total variation of the paper's exact uniform draw. -/
theorem priorityShuffleFromTape_tv_le (n width : ℕ) :
    finiteTvDist (fun π : Equiv.Perm (Fin n) =>
      (Fintype.card {b : Qubits (n*width) // priorityOrder (priorityTapeEquiv n width b) = π} : ℝ) /
        Fintype.card (Qubits (n*width)))
      (fun _ => 1/(n.factorial : ℝ)) ≤ (n : ℝ)^2 / (2 : ℝ)^width := by
  classical
  let e := priorityTapeEquiv n width
  have hLaw (π : Equiv.Perm (Fin n)) :
      (Fintype.card {b : Qubits (n*width) // priorityOrder (e b) = π} : ℝ) /
        Fintype.card (Qubits (n*width)) = priorityLaw (Fin (2^width)) n π := by
    unfold priorityLaw
    have hCard : Fintype.card {b : Qubits (n*width) // priorityOrder (e b) = π} =
        Fintype.card {a : Fin n → Fin (2^width) // priorityOrder a = π} :=
      Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
    rw [hCard,Fintype.card_subtype,Fintype.card_congr e]
  have hTV := (priorityLaw_tv_le (α := Fin (2^width)) (n := n)).trans
    (priorityCollision_le (α := Fin (2^width)) (n := n))
  rw [show (fun π : Equiv.Perm (Fin n) =>
    (Fintype.card {b : Qubits (n*width) // priorityOrder (e b) = π} : ℝ) /
      Fintype.card (Qubits (n*width))) = priorityLaw (Fin (2^width)) n from funext hLaw]
  simpa only [Fintype.card_perm,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using hTV

/-- A linear word width leaves at most `2⁻ᵖ` statistical error even
after allowing for every pair of positions in the priority table. -/
theorem priorityTapeWidth_error (n precision : ℕ) :
    (n : ℝ)^2 / (2 : ℝ)^(2*n+precision) ≤ ((2 : ℝ)^precision)⁻¹ := by
  have hn : n ≤ 2^n := by simpa only [Nat.choose_one_right] using Nat.choose_le_two_pow n 1
  have hR : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast hn
  have hs : (n : ℝ)^2 ≤ (2 : ℝ)^(2*n) := by
    rw [Nat.mul_comm 2 n,pow_mul]
    gcongr
  calc
    _ ≤ (2 : ℝ)^(2*n)/(2 : ℝ)^(2*n+precision) := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by rw [pow_add]; field_simp

end QSampVerif
