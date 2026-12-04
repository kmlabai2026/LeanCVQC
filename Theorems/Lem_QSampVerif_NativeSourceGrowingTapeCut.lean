import Theorems.Lem_QSampVerif_NativeSourceGrowingTape

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Embed the original source response and its previous coherent raw
records into the physical arena for all remaining stages. -/
def nativeSourceTapeFuturePlacement (n tape k extra : ℕ) :
    Fin (nativeSourceWidth n k+tape) ↪ Fin (nativeSourceWidth n (k+extra)+tape) :=
  sourceTapeChartPlacement (nativeSourceFuturePlacement n k extra) tape

/-- Compile the continuation from the selected source cut with the same
ordered tape as its preparation. -/
def nativeSourceTapeFrom (n tape k : ℕ) (preparation : Layered (nativeSourceWidth n k+tape)) :
    (extra : ℕ) → (∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1)+tape)) →
    Layered (nativeSourceWidth n (k+extra)+tape)
  | 0,_ => preparation
  | extra+1,C =>
    let earlier : Layered (nativeSourceWidth n (k+(extra+1))+tape) :=
      Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n (k+extra))) tape)
        (nativeSourceTapeFrom n tape k preparation extra (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (k+(extra+1))+tape) := C (Fin.last extra)
    earlier ++ last

private theorem embedTapeCircuit_trans {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p)
    (c : Layered n) :
    Steane.embedCircuit f (Steane.embedCircuit e c) = Steane.embedCircuit (e.trans f) c := by
  have hi (i : Instr n) : Steane.embedInstr f (Steane.embedInstr e i) = Steane.embedInstr (e.trans f) i := by cases i <;> rfl
  unfold Steane.embedCircuit
  simp only [List.map_map, Function.comp_def, hi]

private theorem embedTapeCircuit_refl {n : ℕ} (c : Layered n) :
    Steane.embedCircuit (Function.Embedding.refl _) c = c := by
  have hi : Steane.embedInstr (Function.Embedding.refl (Fin n)) = id := by
    funext i
    cases i <;> rfl
  unfold Steane.embedCircuit
  rw [hi,List.map_id_fun,List.map_id]

private theorem embedTapeCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    Steane.embedCircuit e (a++b) = Steane.embedCircuit e a ++ Steane.embedCircuit e b :=
  List.map_append

theorem nativeSourceTapeFrom_cut (n tape k extra : ℕ) (preparation : Layered (nativeSourceWidth n k+tape))
    (C : ∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1)+tape)) :
    nativeSourceTapeFrom n tape k preparation extra C =
      Steane.embedCircuit (nativeSourceTapeFuturePlacement n tape k extra) preparation ++
        nativeSourceTapeFrom n tape k [] extra C := by
  induction extra with
  | zero =>
    rw [nativeSourceTapeFrom,nativeSourceTapeFrom,List.append_nil,nativeSourceTapeFuturePlacement,
      nativeSourceFuturePlacement,sourceTapeChartPlacement_refl,embedTapeCircuit_refl]
  | succ extra ih =>
    simp only [nativeSourceTapeFrom,nativeSourceTapeFuturePlacement,nativeSourceFuturePlacement,ih,
      embedTapeCircuit_append,embedTapeCircuit_trans,sourceTapeChartPlacement_comp,List.append_assoc]

/-- The tape-aware chronological circuit contains exactly its original
preparation and continuation gates. -/
theorem nativeSourceTapeFrom_size (n tape k extra : ℕ) (preparation : Layered (nativeSourceWidth n k+tape))
    (C : ∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1)+tape)) :
    numInstr (nativeSourceTapeFrom n tape k preparation extra C) = numInstr preparation + ∑ j : Fin extra, numInstr (C j) := by
  induction extra with
  | zero => simp [nativeSourceTapeFrom]
  | succ extra ih =>
    have hAppend {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    rw [nativeSourceTapeFrom,hAppend,NativeRoutedLookup.embedCircuit_numInstr,ih,Fin.sum_univ_castSucc,Nat.add_assoc]

theorem nativeSourceTapeFrom_valid (n tape k extra : ℕ) (preparation : Layered (nativeSourceWidth n k+tape))
    (C : ∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1)+tape))
    (hPrep : ∀ l ∈ preparation, LayerOk l) (hStep : ∀ i l, l ∈ C i → LayerOk l) :
    ∀ l ∈ nativeSourceTapeFrom n tape k preparation extra C, LayerOk l := by
  induction extra with
  | zero => exact hPrep
  | succ extra ih =>
    intro l hl
    rw [nativeSourceTapeFrom] at hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih _ (fun j => hStep j.castSucc)) _ h
    · exact hStep (Fin.last extra) l h

/-- Ciphers in the selected original message are loaded into the actual
submitted response with its original wire multiplicities. Private and
raw records already written by the preparation occupy the same tape
addresses after placing the challenged response. -/
def nativeSourceTapeChallenge (n tape k extra : ℕ)
    (preparation : Layered (nativeSourceWidth n k+tape)) (first : RoundStep (nativeSourceWidth n k+tape))
    (tail : Layered (nativeSourceWidth n (k+extra)+tape)) (answer : Fin (nativeSourceWidth n (k+extra)+tape)) :
    NativePacket.FixedPacketTest (nativeSourceWidth n (k+extra)+tape) :=
  let e := nativeSourceTapeFuturePlacement n tape k extra
  ⟨Steane.embedCircuit e preparation,placeSourceRound e first,tail,answer⟩

/-- All earlier measured data remains coherent and physically placed on
the tape at the challenged response. Future scratch is still zero. -/
theorem nativeSourceTapeChallenge_first (n tape k extra : ℕ)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1)+tape))
    (first : RoundStep (nativeSourceWidth n k+tape))
    (tail : Layered (nativeSourceWidth n (k+extra)+tape))
    (answer : Fin (nativeSourceWidth n (k+extra)+tape)) (msg : Str) (ψ : QState (n+tape)) :
    let T := nativeSourceTapeChallenge n tape k extra (nativeSourceTapeCircuit n tape k C) first tail answer
    runLayered T.first.circ (loadX T.first.inW msg
      (runLayered T.prepare (Steane.onRegister (sourceTapeChartPlacement (nativeSourceLiveCore n (k+extra)) tape) ψ))) =
    Steane.onRegister (nativeSourceTapeFuturePlacement n tape k extra)
      (runLayered first.circ (loadX first.inW msg (nativeSourceTapeState n tape ψ k C))) := by
  intro T
  let e := nativeSourceTapeFuturePlacement n tape k extra
  change runLayered (Steane.embedCircuit e first.circ) (loadX (first.inW.map e) msg
    (runLayered (Steane.embedCircuit e (nativeSourceTapeCircuit n tape k C))
      (Steane.onRegister (sourceTapeChartPlacement (nativeSourceLiveCore n (k+extra)) tape) ψ))) = _
  have h : (sourceTapeChartPlacement (nativeSourceLiveCore n k) tape).trans e =
      sourceTapeChartPlacement (nativeSourceLiveCore n (k+extra)) tape := by
    unfold e nativeSourceTapeFuturePlacement
    rw [sourceTapeChartPlacement_comp,nativeSourceLiveCore_trans_future]
  rw [← h,← Steane.onRegister_comp,Steane.run_onRegister,nativeSourceTapeCircuit_run,
    Steane.onRegister_loadX,Steane.run_onRegister]

end QSampVerif.HNTest.NativeLabel
