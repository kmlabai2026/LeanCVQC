import Theorems.Lem_QSampVerif_NativeMBQCCarriedRound
import Theorems.Lem_QSampVerif_MBQCCopyReplayPrefix
import Theorems.Lem_QSampVerif_MBQCMeasuredKeyReindex

set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

private theorem nativeMBQCRawWord_eq {n : ℕ} (s : RoundStep n) (y : Qubits n) :
    s.outW.map y = List.ofFn (fun i : Fin s.outW.length => y s.outW[i]) := by
  change s.outW.map y = List.ofFn (y ∘ s.outW.get)
  rw [← List.map_ofFn, show List.ofFn s.outW.get = s.outW from List.ofFn_getElem]

/-- Appending any literal prover reply at the horizontal edge leaves its
published command and pre-edge key fixed. The same clipped bit used by
the native Pauli branch drives the exact successor key and trap check. -/
theorem mbqcReplay_append_nativeHorizontal {n : ℕ} (s : RoundStep n) (L : MBQCCopyLayout)
    (choice : MBQCCopyChoice) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (history : Transcript) (row c : ℕ) (hr : row < L.rows)
    (hHistory : history.length = L.firstRound + brickworkHorizontalRound L.rows row c)
    (y : Qubits n) :
    let before := L.replay choice keys mask V x history
    let msg := List.ofFn (phaseBits (before.horizontalMessage row c))
    let raw := s.outW.map y
    let after := L.replay choice keys mask V x (history ++ [(msg,raw)])
    let result := mbqcHorizontalResult (choice.mode row c) (before.horizontalKey row c)
      (before.initial row (c+1)) (before.mask row c) (after.report row c)
    List.ofFn (phaseBits (after.horizontalMessage row c)) = msg ∧
    ((after.report row c).toNat : ZMod 2) = (nativeMBQCReportCopy s (V.msgBound x) y).1 0 ∧
    after.enteringKey row (c+1) = result.1 ∧
    (mbqcHorizontalResult (choice.mode row c) (after.horizontalKey row c)
      (after.initial row (c+1)) (after.mask row c) (after.report row c)).2 = result.2 := by
  intro before msg raw after result
  let full := history ++ [(msg,raw)]
  have hTake : full.take (L.firstRound + brickworkHorizontalRound L.rows row c) = history := by
    rw [← hHistory]
    simp [full]
  have hPast (r : ℕ) (hR : r < L.rows) (j : ℕ) (hj : j < c) :
      L.firstRound + brickworkHorizontalRound L.rows r j <
        L.firstRound + brickworkHorizontalRound L.rows row c := by
    have hRound := brickworkHorizontalRound_before hR hj
    unfold brickworkHorizontalRound at *
    omega
  have hKey : after.horizontalKey row c = before.horizontalKey row c := by
    have h := L.horizontalKey_take choice keys mask V x full _ row c hr hPast
    rw [hTake] at h
    exact h.symm
  have hCmd : List.ofFn (phaseBits (after.horizontalMessage row c)) = msg := by
    have h := L.horizontalMessage_take_round choice keys mask V x full row c hr
    change (L.replay choice keys mask V x (full.take _)).horizontalMessage row c =
      (L.replay choice keys mask V x full).horizontalMessage row c at h
    rw [hTake] at h
    exact congrArg (fun t => List.ofFn (phaseBits t)) h.symm
  refine ⟨hCmd,?_,?_,?_⟩
  · have hRead : after.report row c = ((raw.take (V.msgBound x)).getD 0 false) := by
      change ((((history ++ [(msg,raw)]).getD _ ([],[])).2.take _).getD 0 false) = _
      rw [← hHistory,List.getD_append_right _ _ _ _ (le_refl _),Nat.sub_self]
      rfl
    change ((after.report row c).toNat : ZMod 2) = _
    rw [hRead]
    change Nat.cast (((s.outW.map y).take (V.msgBound x)).getD 0 false).toNat = _
    rw [nativeMBQCRawWord_eq]
    rfl
  · rw [MBQCCopyReplay.enteringKey_horizontal,hKey]
    rfl
  · rw [hKey]
    rfl

private theorem decodedTeleportBit_add_raw (b m : Bool) :
    decodedTeleportBit b (m.toNat : ZMod 2) = (b.toNat : ZMod 2) + (m.toNat : ZMod 2) := by
  revert b m
  decide

/-- The exact original-key reindexing uses the published command of this
edge, the successor key in the actual verifier log, and the clipped
decoded report recorded by that edge. -/
theorem mbqcReplay_append_nativeMeasuredKey {n : ℕ} (s : RoundStep n) (L : MBQCCopyLayout)
    (choice : MBQCCopyChoice) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (history : Transcript) (row c : ℕ) (hr : row < L.rows)
    (hHistory : history.length = L.firstRound + brickworkHorizontalRound L.rows row c) (y : Qubits n) :
    let before := L.replay choice keys mask V x history
    let msg := List.ofFn (phaseBits (before.horizontalMessage row c))
    let raw := s.outW.map y
    let after := L.replay choice keys mask V x (history ++ [(msg,raw)])
    let left := before.horizontalKey row c
    let right := before.initial row (c+1)
    let r : ZMod 2 := (before.mask row c).toNat
    let opening := mbqcMeasuredKeyEquiv (choice.mode row c).angle choice.isReal
      (((left.1,left.2,right.1,right.2),r),after.report row c)
    opening.2.2.2.2.1 = before.horizontalMessage row c ∧
    (opening.2.2.1,opening.2.2.2.1) = after.enteringKey row (c+1) ∧
    opening.2.2.2.2.2 = (nativeMBQCReportCopy s (V.msgBound x) y).1 0 + r := by
  intro before msg raw after left right r opening
  have h := mbqcReplay_append_nativeHorizontal s L choice keys mask V x history row c hr hHistory y
  dsimp only at h
  refine ⟨rfl,?_,?_⟩
  · rw [h.2.2.1]
    dsimp only [opening,before,msg,raw,after,left,right,r]
    cases hChoice : choice <;> rfl
  · change decodedTeleportBit (after.report row c) r = _
    rw [show r = (before.mask row c).toNat from rfl,decodedTeleportBit_add_raw]
    rw [h.2.1]


end QSampVerif.NativeFixedTranscript
