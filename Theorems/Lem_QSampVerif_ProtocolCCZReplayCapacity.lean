import Theorems.Lem_QSampVerif_ProtocolCCZVerifierState

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode PauliBinary TriorthogonalCCZ UnaryTupleArithmetic

def NativeCCZVerifierState.Fits (wires nodes packetWidth : ℕ) (s : NativeCCZVerifierState) : Prop :=
  s.pads.length = wires ∧ s.controls.length = 42*nodes ∧
    (∀ k ∈ s.pads, k.length ≤ 4*packetWidth+2) ∧ (∀ c ∈ s.controls, c.length ≤ 2)

theorem nativePacketKey_length {v : ℕ} (k : Pad (Positions v)) :
    (nativePacketKey k).length = 4*(3*7^v)+2 := by
  unfold nativePacketKey wordStr tup
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length,List.length_ofFn]
  omega

theorem NativeCCZVerifierState.initial_fits (wires nodes width : ℕ) :
    (initial wires nodes).Fits wires nodes width := by
  simp [Fits,initial]

private theorem nativePadStoreFold_rows {roles : ℕ} (rs : List (Fin roles)) (indices : Fin roles → ℕ)
    (keys : Fin roles → Str) (table : List Str) (width : ℕ)
    (hTable : ∀ k ∈ table, k.length ≤ width) (hKeys : ∀ r, (keys r).length ≤ width) :
    let next := rs.foldl (fun state r => state.set (indices r) (keys r)) table
    next.length = table.length ∧ ∀ k ∈ next, k.length ≤ width := by
  induction rs generalizing table with
  | nil => exact ⟨rfl,hTable⟩
  | cons r rs ih =>
    let next := table.set (indices r) (keys r)
    have hNext (k : Str) (hk : k ∈ next) : k.length ≤ width := by
      rcases List.mem_or_eq_of_mem_set hk with h | h
      · exact hTable k h
      · exact h ▸ hKeys r
    obtain ⟨hL,hW⟩ := ih next hNext
    exact ⟨hL.trans List.length_set,hW⟩

theorem NativeCCZVerifierState.writePads_fits {wires nodes width roles : ℕ} {s : NativeCCZVerifierState}
    (h : s.Fits wires nodes width) (indices : Fin roles → ℕ) (keys : Fin roles → Str)
    (hKeys : ∀ r, (keys r).length ≤ 4*width+2) :
    ({s with pads := nativePadStoreWrite indices keys s.pads}).Fits wires nodes width := by
  obtain ⟨hPad,hControl,hPadWidth,hControlWidth⟩ := h
  obtain ⟨hCount,hWidth⟩ := nativePadStoreFold_rows (List.finRange roles) indices keys s.pads _ hPadWidth hKeys
  exact ⟨hCount.trans hPad,hControl,hWidth,hControlWidth⟩

theorem NativeCCZVerifierState.writeControl_fits {wires nodes width : ℕ} {s : NativeCCZVerifierState}
    (h : s.Fits wires nodes width) (index : ℕ) (control : Str) (hControl : control.length ≤ 2) :
    ({s with controls := s.controls.set index control}).Fits wires nodes width := by
  obtain ⟨hPad,hCount,hPadWidth,hWidth⟩ := h
  refine ⟨hPad,List.length_set.trans hCount,hPadWidth,?_⟩
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with h | h
  · exact hWidth c h
  · exact h ▸ hControl

/-- Width for the serialized Option state throughout the CCZ suffix. It
accounts for the physical pad table, all control cells and the framing. -/
def nativeCCZReplayCapacity (wires nodes width : ℕ) : ℕ := 2*(wires*(8*width+5)+42*nodes*5)+3

private theorem framedList_length_le (records : List Str) (width : ℕ) (hWidth : ∀ r ∈ records, r.length ≤ width) :
    (tup records).length ≤ records.length*(2*width+1) := by
  induction records with
  | nil => simp [tup]
  | cons r rs ih =>
    change (selfDelim r ++ tup rs).length ≤ (rs.length+1)*(2*width+1)
    rw [List.length_append,selfDelim_length,Nat.add_mul,one_mul]
    have hr := hWidth r List.mem_cons_self
    have hs := ih (fun x hx => hWidth x (List.mem_cons_of_mem _ hx))
    omega

theorem NativeCCZVerifierState.code_fits {wires nodes width : ℕ} {s : NativeCCZVerifierState}
    (h : s.Fits wires nodes width) : (encOpt (some s.code)).length ≤ nativeCCZReplayCapacity wires nodes width := by
  obtain ⟨hPads,hControls,hPadWidth,hControlWidth⟩ := h
  have hP := framedList_length_le s.pads (4*width+2) hPadWidth
  have hC := framedList_length_le s.controls 2 hControlWidth
  rw [hPads,show 2*(4*width+2)+1 = 8*width+5 by omega] at hP
  rw [hControls] at hC
  simp only [tup] at hP hC
  simp only [encOpt,code,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_append,selfDelim_length] at ⊢
  unfold nativeCCZReplayCapacity
  omega

theorem nativeCCZReplayCapacity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ wires nodes width : ℕ, f (tup [unary wires,unary nodes,unary width]) = unary (nativeCCZReplayCapacity wires nodes width) := by
  obtain ⟨f,hf,h⟩ := add (mul (constant 2)
    (add (mul (argument (0 : Fin 3)) (add (mul (constant 8) (argument 2)) (constant 5)))
      (mul (mul (constant 42) (argument 1)) (constant 5)))) (constant 3)
  refine ⟨f,hf,?_⟩
  intro wires nodes width
  have hAt := h ![wires,nodes,width]
  change f (tup [unary wires,unary nodes,unary width]) = unary (nativeCCZReplayCapacity wires nodes width) at hAt
  exact hAt

end QSampVerif
