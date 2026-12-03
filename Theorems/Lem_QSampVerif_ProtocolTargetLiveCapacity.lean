import Theorems.Lem_QSampVerif_TriorthogonalNativePadBank

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity TrapCode TriorthogonalCCZ UnaryTupleArithmetic

/-- The verifier stores one address and one private Pauli key for each
current logical wire, in its original physical coordinate order. -/
def targetLivePacket {v ambient : ℕ} (place : Fin (3*7^v) → Fin ambient) (key : Pad (Positions v)) : Str :=
  tup [wireList (List.ofFn place),nativePacketKey key]

/-- A serialized live packet fits the public address and block geometry. -/
def targetLivePacketCapacity (width ambient : ℕ) : ℕ := 2*(width*(2*ambient+1)+(4*width+2))+2

/-- Public room for the success flag and the entire logical packet table. -/
def targetLiveTableCapacity (logical width ambient : ℕ) : ℕ := 1+logical*(2*targetLivePacketCapacity width ambient+1)

private theorem liveWireList_bound {ambient : ℕ} (wires : List (Fin ambient)) :
    (wireList wires).length ≤ wires.length*(2*ambient+1) := by
  induction wires with
  | nil => simp [wireList,tup]
  | cons i tail ih =>
    change (selfDelim (unary i.val) ++ wireList tail).length ≤ (tail.length+1)*(2*ambient+1)
    simp only [List.length_append,selfDelim_length,unary,List.length_replicate,Nat.add_mul,Nat.one_mul]
    have := i.isLt
    omega

/-- A current physical packet may use any address below the public
ambient width, including a fresh endpoint after teleportation. -/
theorem targetLivePacket_length_le {v ambient : ℕ} (place : Fin (3*7^v) → Fin ambient) (key : Pad (Positions v)) :
    (targetLivePacket place key).length ≤ targetLivePacketCapacity (3*7^v) ambient := by
  have hw := liveWireList_bound (List.ofFn place)
  have hk : (nativePacketKey key).length = 4*(3*7^v)+2 := by
    simp only [nativePacketKey,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      selfDelim_length,wordStr,List.length_ofFn]
    omega
  simp only [targetLivePacket,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
    selfDelim_length,targetLivePacketCapacity]
  rw [hk]
  simp only [List.length_ofFn] at hw
  omega

/-- A tape-independent size bound works for every live table satisfying
the public geometry, as well as for the rejected state. -/
theorem targetLiveTable_length_le (logical width ambient : ℕ) (rows : Option (List Str))
    (hSize : ∀ ls, rows = some ls → ls.length ≤ logical ∧
      ∀ row ∈ ls, row.length ≤ targetLivePacketCapacity width ambient) :
    (encOpt (rows.map tup)).length ≤ targetLiveTableCapacity logical width ambient := by
  cases rows with
  | none => exact Nat.le_add_right 1 _
  | some ls =>
    obtain ⟨hLen,hRows⟩ := hSize ls rfl
    have hLocal : (tup ls).length ≤ ls.length*(2*targetLivePacketCapacity width ambient+1) := by
      clear hSize hLen
      induction ls with
      | nil => simp [tup]
      | cons row tail ih =>
        have hRow := hRows row List.mem_cons_self
        have hTail : (tup tail).length ≤ tail.length*(2*targetLivePacketCapacity width ambient+1) :=
          ih (fun s hs => hRows s (List.mem_cons_of_mem _ hs))
        change (selfDelim row ++ tup tail).length ≤ (tail.length+1)*(2*targetLivePacketCapacity width ambient+1)
        simp only [List.length_append,selfDelim_length,Nat.add_mul,Nat.one_mul]
        omega
    change (tup ls).length+1 ≤ 1+logical*(2*targetLivePacketCapacity width ambient+1)
    exact (Nat.add_le_add_right (hLocal.trans (Nat.mul_le_mul_right _ hLen)) 1).trans_eq (Nat.add_comm ..)

/-- Compute the capacity using the same public widths supplied to the
program emitter. The machine uses unary bounded arithmetic. -/
theorem targetLiveTableCapacity_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ logical width ambient,
      f (tup [unary logical,unary width,unary ambient]) = unary (targetLiveTableCapacity logical width ambient) := by
  let width := argument (1 : Fin 3)
  let ambient := argument (2 : Fin 3)
  let packet := add (mul (constant 2) (add (mul width (add (mul (constant 2) ambient) (constant 1)))
    (add (mul (constant 4) width) (constant 2)))) (constant 2)
  obtain ⟨f,hf,h⟩ := add (constant 1) (mul (argument (0 : Fin 3)) (add (mul (constant 2) packet) (constant 1)))
  refine ⟨f,hf,fun logical n m => ?_⟩
  exact h ![logical,n,m]

end QSampVerif
