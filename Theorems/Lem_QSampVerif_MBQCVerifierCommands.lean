import Theorems.Lem_QSampVerif_MBQCHorizontalKeyRuntime

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic MBQCPadWord

namespace MBQCCopyLayout

def runtimeInput (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (maskTape view : Str) (row col : ℕ) : Str :=
  tup [input (![L.rows,row,col,L.firstVertex,L.firstMask,L.firstRound] : Fin 6 → ℕ),
    tup (keys.map word),maskTape,view,[choice.isReal]]

end MBQCCopyLayout

/-- Emit the actual horizontal measurement instruction from the verifier's
transcript, private MBQC keys and the compiled mode of this vertex. -/
theorem mbqcHorizontalMessageView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row col : ℕ)
      (modes : List Str) (hModeIndex : MBQCCopyLayout.vertexIndex L.rows row col L.firstVertex < modes.length),
      modes[MBQCCopyLayout.vertexIndex L.rows row col L.firstVertex] = List.ofFn (choice.mode row col).bits →
      row < L.rows → col+1 < L.columns →
      L.firstVertex + L.columns * L.rows ≤ keys.length →
      (∀ r < L.rows, ∀ before < col, L.firstRound + brickworkHorizontalRound L.rows r before < tr.length) →
      f (tup [L.runtimeInput choice keys maskTape (V.view x tape tr) row col,tup modes]) =
        List.ofFn (phaseBits ((L.replay choice keys maskTape V x tr).horizontalMessage row col)) := by
  obtain ⟨working,hWorking,hw⟩ := mbqcHorizontalKeyView_polytime
  obtain ⟨initial,hInitial,hi⟩ := MBQCCopyLayout.initialKeyAt_polytime
  obtain ⟨mode,hMode,hm⟩ := MBQCCopyLayout.vertexFieldAt_polytime
  obtain ⟨mask,hMask,hr⟩ := MBQCCopyLayout.maskAt_polytime
  obtain ⟨command,hCommand,hc⟩ := mbqcHorizontalCommand_polytime
  choose outer hOuter hO using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose param hParam hP using (fun j : Fin 6 => tupField_polytime j)
  let live := outer 0
  let data (j : Fin 5) := field j ∘ live
  let number (j : Fin 6) := param j ∘ data 0
  have hData (j : Fin 5) : PolyTimeComputable (data j) := (hField j).comp (hOuter 0)
  have hNumber (j : Fin 6) : PolyTimeComputable (number j) := (hParam j).comp (hData 0)
  let succ := StringTransducers.rewriteBits [true] [] (fun b => [b])
  have hSucc : PolyTimeComputable succ := StringTransducers.rewriteBits_polytime ..
  let coordinate (col : Str → Str) (off : Fin 6) (w : Str) := tup [number 0 w,number 1 w,col w,number off w]
  have hCoordinate (col : Str → Str) (hCol : PolyTimeComputable col) (off : Fin 6) :
      PolyTimeComputable (coordinate col off) := by
    apply tuple_polytime [number 0,number 1,col,number off]
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hNumber 0
    · exact hNumber 1
    · exact hCol
    · exact hNumber off
  let ownMode (w : Str) := mode (tup [coordinate (number 2) 3 w,outer 1 w])
  let fresh (w : Str) := initial (tup [coordinate (succ ∘ number 2) 3 w,data 1 w])
  let coin (w : Str) := mask (tup [coordinate (number 2) 4 w,data 2 w])
  have hOwnMode : PolyTimeComputable ownMode := hMode.comp ((hCoordinate _ (hNumber 2) 3).tup2 (hOuter 1))
  have hFresh : PolyTimeComputable fresh := hInitial.comp ((hCoordinate _ (hSucc.comp (hNumber 2)) 3).tup2 (hData 1))
  have hCoin : PolyTimeComputable coin := hMask.comp ((hCoordinate _ (hNumber 2) 4).tup2 (hData 2))
  let close := StringTransducers.rewriteBits [] [false] (fun b => [b])
  have hClose : PolyTimeComputable close := StringTransducers.rewriteBits_polytime ..
  let packet (w : Str) := close (ownMode w ++ working (live w) ++ fresh w ++ coin w)
  have hPacket : PolyTimeComputable packet := hClose.comp
    (((hOwnMode.append (hWorking.comp (hOuter 0))).append hFresh).append hCoin)
  refine ⟨command ∘ packet,hCommand.comp hPacket,?_⟩
  intro L choice keys maskTape V x tape tr row col modes hModeIndex hModeEq hRow hCol hK hPast
  let B := L.replay choice keys maskTape V x tr
  let params : Fin 6 → ℕ := ![L.rows,row,col,L.firstVertex,L.firstMask,L.firstRound]
  let fields : Fin 5 → Str := ![input params,tup (keys.map word),maskTape,V.view x tape tr,[choice.isReal]]
  let v := L.runtimeInput choice keys maskTape (V.view x tape tr) row col
  let w := tup [v,tup modes]
  have hv : live w = v := hO 0 ![v,tup modes]
  have hModes : outer 1 w = tup modes := hO 1 ![v,tup modes]
  have hD (j : Fin 5) : data j w = fields j := by
    change field j (live w) = _
    rw [hv]
    exact hF j fields
  have hN (j : Fin 6) : number j w = unary (params j) := by
    change param j (data 0 w) = _
    rw [show data 0 w = input params from hD 0]
    exact hP j (fun i => unary (params i))
  have hn : coordinate (number 2) 3 w = input (![L.rows,row,col,L.firstVertex] : Fin 4 → ℕ) := by
    dsimp only [coordinate]
    rw [hN 0,hN 1,hN 2,hN 3]
    rfl
  have hm' : ownMode w = List.ofFn (choice.mode row col).bits := by
    change mode (tup [coordinate (number 2) 3 w,outer 1 w]) = _
    rw [hn,hModes,hm modes L.rows row col L.firstVertex hModeIndex,hModeEq]
  have hFresh' : fresh w = word (B.initial row (col+1)) := by
    have hs : (succ ∘ number 2) w = unary (col+1) := by
      change succ (number 2 w) = _
      rw [show number 2 w = unary col from hN 2]
      simp [succ,StringTransducers.rewriteBits,unary,List.replicate_succ]
    have hNew : coordinate (succ ∘ number 2) 3 w = input (![L.rows,row,col+1,L.firstVertex] : Fin 4 → ℕ) := by
      dsimp only [coordinate]
      rw [hN 0,hN 1,hs,hN 3]
      rfl
    have hI : MBQCCopyLayout.vertexIndex L.rows row (col+1) L.firstVertex < keys.length :=
      (MBQCCopyLayout.vertexIndex_lt hRow hCol).trans_le hK
    change initial (tup [coordinate (succ ∘ number 2) 3 w,data 1 w]) = _
    rw [hNew,show data 1 w = tup (keys.map word) from hD 1,hi _ _ _ _ _ hI]
    change word keys[_] = word (keys.getD _ (0,0))
    rw [List.getD_eq_getElem _ _ hI]
  have hCoin' : coin w = [B.mask row col] := by
    have hAt : coordinate (number 2) 4 w = input (![L.rows,row,col,L.firstMask] : Fin 4 → ℕ) := by
      dsimp only [coordinate]
      rw [hN 0,hN 1,hN 2,hN 4]
      rfl
    change mask (tup [coordinate (number 2) 4 w,data 2 w]) = _
    rw [hAt,show data 2 w = maskTape from hD 2,hr]
    rfl
  have hLeft : working v = word (B.horizontalKey row col) :=
    hw L choice keys maskTape V x tape tr row col hRow (by omega) hK hPast
  change command (packet w) = _
  dsimp only [packet]
  rw [hv,hLeft,hm',hFresh',hCoin']
  have hWord := mbqcHorizontalBits_word (choice.mode row col) (B.horizontalKey row col)
    (B.initial row (col+1)) (B.mask row col) false
  have hCloseEq (s : Str) : close s = s ++ [false] := by simp [close,StringTransducers.rewriteBits]
  rw [hCloseEq]
  change command (List.ofFn (choice.mode row col).bits ++ word (B.horizontalKey row col) ++
    word (B.initial row (col+1)) ++ [B.mask row col] ++ [false]) = _
  rw [List.append_assoc _ [B.mask row col] [false]]
  simp only [List.cons_append,List.nil_append]
  rw [← hWord,hc]
  rfl

/-- Compute the terminal two-bit downgrade command along with the retained
Pauli key, from the same view used for the horizontal instructions. -/
theorem mbqcDowngradeView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key) (maskTape : Str)
      (V : ClassicalVerifier) (x tape : Str) (tr : List (Str × Str)) (row : ℕ),
      0 < L.columns → row < L.rows → L.firstVertex + L.columns * L.rows ≤ keys.length →
      (∀ r < L.rows, ∀ past < L.columns-1, L.firstRound + brickworkHorizontalRound L.rows r past < tr.length) →
      let k := (L.replay choice keys maskTape V x tr).outputKey L.columns row
      f (L.runtimeInput choice keys maskTape (V.view x tape tr) row (L.columns-1)) =
        List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))) ++
          [decide (k.1 = 1),decide (downgradePhase k.1 k.2 = 1)] := by
  obtain ⟨working,hWorking,hw⟩ := mbqcHorizontalKeyView_polytime
  obtain ⟨downgrade,hDowngrade,hd⟩ := mbqcDowngrade_polytime
  refine ⟨downgrade ∘ working,hDowngrade.comp hWorking,?_⟩
  intro L choice keys maskTape V x tape tr row hCols hRow hK hPast
  let B := L.replay choice keys maskTape V x tr
  let v := L.runtimeInput choice keys maskTape (V.view x tape tr) row (L.columns-1)
  change downgrade (working v) = _
  have hWork : working v = word (B.outputKey L.columns row) :=
    hw L choice keys maskTape V x tape tr row (L.columns-1) hRow (by omega) hK hPast
  rw [hWork,hd]

end QSampVerif
