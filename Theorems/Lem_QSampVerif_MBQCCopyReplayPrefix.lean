import Theorems.Lem_QSampVerif_MBQCCopyDispatch
import Theorems.Lem_QSampVerif_MBQCLocalKeyReplay

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity MBQCPadWord MBQCCopyReplay

namespace MBQCCopyLayout

private theorem report_take (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row c : ℕ)
    (h : L.firstRound + brickworkHorizontalRound L.rows row c < time) :
    (L.replay choice keys mask V x (tr.take time)).report row c = (L.replay choice keys mask V x tr).report row c := by
  have hr : (tr.take time).getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[]) =
      tr.getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[]) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h]
  simp only [replay,hr]

private theorem enteringKey_take (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row c : ℕ)
    (hPast : ∀ j < c, L.firstRound + brickworkHorizontalRound L.rows row j < time) :
    (L.replay choice keys mask V x (tr.take time)).enteringKey row c =
      (L.replay choice keys mask V x tr).enteringKey row c := by
  cases c with
  | zero => rfl
  | succ c =>
    have h₁ := report_take L choice keys mask V x tr time row (c+1-1) (hPast _ (by omega))
    have h₂ := report_take L choice keys mask V x tr time row (c+1-2) (hPast _ (by omega))
    simp only [MBQCCopyReplay.enteringKey_local,h₁,h₂]
    rfl

private theorem mate_inBounds {rows row column mate : ℕ} (hr : row < rows)
    (h : verticalMate rows row column = some mate) : mate < rows := by
  unfold verticalMate at h
  split at h
  · rename_i he
    have hBound := of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
    have hEq := Option.some.inj h
    omega
  · split at h
    · have hEq := Option.some.inj h
      omega
    · contradiction

private theorem horizontalKey_take (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row c : ℕ)
    (hr : row < L.rows) (hPast : ∀ r < L.rows, ∀ j < c, L.firstRound + brickworkHorizontalRound L.rows r j < time) :
    (L.replay choice keys mask V x (tr.take time)).horizontalKey row c =
      (L.replay choice keys mask V x tr).horizontalKey row c := by
  let B := L.replay choice keys mask V x (tr.take time)
  let C := L.replay choice keys mask V x tr
  have hEnter (r : ℕ) (hr : r < L.rows) : B.enteringKey r c = C.enteringKey r c :=
    enteringKey_take L choice keys mask V x tr time r c (hPast r hr)
  change B.horizontalKey row c = C.horizontalKey row c
  unfold MBQCCopyReplay.horizontalKey
  change (match verticalMate L.rows row c with
    | none => B.enteringKey row c
    | some m => (mbqcCZKeys (B.enteringKey row c) (B.enteringKey m c)).1) =
    (match verticalMate L.rows row c with
    | none => C.enteringKey row c
    | some m => (mbqcCZKeys (C.enteringKey row c) (C.enteringKey m c)).1)
  split
  · exact hEnter row hr
  · rename_i m hm
    rw [hEnter row hr,hEnter m (mate_inBounds hr hm)]

/-- The horizontal command on the full recorded trace is already the
command computed just before that round. Any key on its matching
partner has the same predecessor-column bound. -/
theorem horizontalMessage_take_round (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (row c : ℕ) (hr : row < L.rows) :
    let time := L.firstRound + brickworkHorizontalRound L.rows row c
    (L.replay choice keys mask V x (tr.take time)).horizontalMessage row c =
      (L.replay choice keys mask V x tr).horizontalMessage row c := by
  let time := L.firstRound + brickworkHorizontalRound L.rows row c
  have hPast (r : ℕ) (hR : r < L.rows) (j : ℕ) (hj : j < c) :
      L.firstRound + brickworkHorizontalRound L.rows r j < time := by
    have hRound := brickworkHorizontalRound_before hR hj
    unfold time brickworkHorizontalRound at *
    omega
  have hKey := horizontalKey_take L choice keys mask V x tr time row c hr hPast
  change (L.replay choice keys mask V x (tr.take time)).horizontalMessage row c = _
  simp only [MBQCCopyReplay.horizontalMessage,hKey]
  rfl

/-- The terminal correction and the Pauli key use only the completed
edge reports of this copy, even after other copies or readouts run. -/
theorem outputKey_take_after_edges (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row : ℕ) (hr : row < L.rows)
    (hTime : L.firstRound + (brickworkEdges L.rows L.columns).length ≤ time) :
    (L.replay choice keys mask V x (tr.take time)).outputKey L.columns row =
      (L.replay choice keys mask V x tr).outputKey L.columns row := by
  apply horizontalKey_take L choice keys mask V x tr time row (L.columns-1) hr
  intro r hR col hCol
  have hIndex := brickworkHorizontalRound_getElem? hR (show col+1<L.columns by omega)
  have hFits := (List.getElem?_eq_some_iff.mp hIndex).1
  omega

/-- The bounded verifier reads the native single-bit horizontal report
at its original chronological address. -/
theorem report_eq_single (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (row c : ℕ)
    (msg : Str) (b : Bool) (hCap : 1 ≤ V.msgBound x)
    (hAt : tr[L.firstRound + brickworkHorizontalRound L.rows row c]? = some (msg,[b])) :
    (L.replay choice keys mask V x tr).report row c = b := by
  have hPair : tr.getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[]) = (msg,[b]) := by
    rw [List.getD_eq_getElem?_getD,hAt]
    rfl
  change (((tr.getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[])).2.take (V.msgBound x)).getD 0 false) = b
  rw [hPair]
  change ([b].take (V.msgBound x)).getD 0 false = b
  rw [List.take_of_length_le (by simpa using hCap)]
  rfl

end MBQCCopyLayout

end QSampVerif
