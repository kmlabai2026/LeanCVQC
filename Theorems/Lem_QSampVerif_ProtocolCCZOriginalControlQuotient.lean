import Theorems.Lem_QSampVerif_ProtocolCCZTypedKeyState

set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZKeyState

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection

variable {v : ℕ}

/-- Erase only the decoded control bit of every completed original
gadget. The selected physical member remains available for placements. -/
def forgetPrivateBefore (cells : ℕ) (s : NativeCCZKeyState v) : NativeCCZKeyState v :=
  {s with controls := s.controls.mapIdx (fun i word => if i < cells then [false,word.getD 1 false] else word)}

theorem forgetPrivateBefore_cells (cells : ℕ) (s : NativeCCZKeyState v) :
    (s.forgetPrivateBefore cells).controls.length = s.controls.length := List.length_mapIdx

theorem forgetPrivateBefore_member (cells : ℕ) (s : NativeCCZKeyState v) (node : ℕ) (i : Fin 14) (g : Fin 3) :
    (s.forgetPrivateBefore cells).verifierState.member node i g = s.verifierState.member node i g := by
  let a := NativeCCZVerifierState.controlIndex node i g
  change ((((s.forgetPrivateBefore cells).controls[a]?).getD []).getD 1 false) = ((s.controls[a]?.getD []).getD 1 false)
  rw [forgetPrivateBefore,List.getElem?_mapIdx]
  cases h : s.controls[a]? with
  | none => rfl
  | some word => by_cases hcell : a < cells <;> simp [hcell]

theorem forgetPrivateBefore_private (cells : ℕ) (s : NativeCCZKeyState v) (node : ℕ) (i : Fin 14) (g : Fin 3)
    (h : cells ≤ NativeCCZVerifierState.controlIndex node i g) :
    (s.forgetPrivateBefore cells).verifierState.privateControl node i g = s.verifierState.privateControl node i g := by
  let a := NativeCCZVerifierState.controlIndex node i g
  have ha : ¬a < cells := not_lt_of_ge h
  change ((((s.forgetPrivateBefore cells).controls[a]?).getD []).getD 0 false) = ((s.controls[a]?.getD []).getD 0 false)
  rw [forgetPrivateBefore,List.getElem?_mapIdx]
  simp [ha]

theorem forgetPrivateBefore_writePads {roles : ℕ} (cells : ℕ) (s : NativeCCZKeyState v)
    (indices : Fin roles → ℕ) (keys : RegisterKeys v roles) :
    (s.writePads indices keys).forgetPrivateBefore cells = (s.forgetPrivateBefore cells).writePads indices keys := rfl

theorem forgetPrivateBefore_writeControl (cells : ℕ) (s : NativeCCZKeyState v) (i : ℕ) (bits : Str) (h : cells ≤ i) :
    (s.writeControl i bits).forgetPrivateBefore cells = (s.forgetPrivateBefore cells).writeControl i bits := by
  unfold forgetPrivateBefore writeControl
  simp only [List.mapIdx_set,if_neg (not_lt_of_ge h)]

/-- Two actual finite controller tables give the same residual private
state if their past members and their future control cells coincide. -/
theorem forgetPrivateBefore_controls_eq (cells : ℕ) (s t : NativeCCZKeyState v)
    (hLen : s.controls.length = t.controls.length)
    (hPast : ∀ i < cells, ((s.controls[i]?).getD []).getD 1 false = ((t.controls[i]?).getD []).getD 1 false)
    (hFuture : ∀ i, cells ≤ i → s.controls[i]? = t.controls[i]?) :
    (s.forgetPrivateBefore cells).controls = (t.forgetPrivateBefore cells).controls := by
  apply List.ext_getElem?
  intro i
  simp only [forgetPrivateBefore,List.getElem?_mapIdx]
  by_cases h : i < cells
  · simp only [if_pos h]
    by_cases hs : i < s.controls.length
    · have ht : i < t.controls.length := hLen ▸ hs
      have hh := hPast i h
      rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at hh ⊢
      exact congrArg (fun b => some [false,b]) hh
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hs),List.getElem?_eq_none (hLen ▸ Nat.le_of_not_gt hs)]
  · rw [hFuture i (Nat.le_of_not_gt h)]

/-- The authenticated original table has exactly 42 cells per node.
It can be compared on the original child/control coordinates directly. -/
theorem forgetPrivateBefore_controls_eq_of_nodes (past nodes : ℕ) (s t : NativeCCZKeyState v)
    (hs : s.controls.length = 42*nodes) (ht : t.controls.length = 42*nodes)
    (hPast : ∀ n, n < past → ∀ (i : Fin 14) (g : Fin 3),
      s.verifierState.member n i g = t.verifierState.member n i g)
    (hFuture : ∀ n, past ≤ n → n < nodes → ∀ (i : Fin 14) (g : Fin 3),
      s.controls[NativeCCZVerifierState.controlIndex n i g]? = t.controls[NativeCCZVerifierState.controlIndex n i g]?) :
    (s.forgetPrivateBefore (42*past)).controls = (t.forgetPrivateBefore (42*past)).controls := by
  have hCell (q : ℕ) : ∃ i : Fin 14, ∃ g : Fin 3,
      NativeCCZVerifierState.controlIndex (q/42) i g = q := by
    let m : Fin 42 := ⟨q%42,Nat.mod_lt _ (by decide)⟩
    let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
    refine ⟨(e.symm m).1,(e.symm m).2,?_⟩
    change 42*(q/42)+(e ((e.symm m).1,(e.symm m).2)).val = q
    rw [Prod.eta,e.apply_symm_apply,Nat.add_comm]
    exact Nat.mod_add_div q 42
  apply forgetPrivateBefore_controls_eq _ _ _ (hs.trans ht.symm)
  · intro q hq
    have hn : q/42 < past := (Nat.div_lt_iff_lt_mul (by decide : 0 < 42)).2 (by omega)
    obtain ⟨i,g,he⟩ := hCell q
    rw [← he]
    exact hPast _ hn i g
  · intro q hq
    by_cases hFit : q < 42*nodes
    · have hp : past ≤ q/42 := (Nat.le_div_iff_mul_le (by decide : 0 < 42)).2 (by omega)
      have hn : q/42 < nodes := (Nat.div_lt_iff_lt_mul (by decide : 0 < 42)).2 (by omega)
      obtain ⟨i,g,he⟩ := hCell q
      rw [← he]
      exact hFuture _ hp hn i g
    · rw [List.getElem?_eq_none (by rw [hs]; omega),List.getElem?_eq_none (by rw [ht]; omega)]

end QSampVerif.TriorthogonalCCZ.NativeCCZKeyState
