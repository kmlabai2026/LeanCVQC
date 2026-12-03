import Theorems.Lem_QSampVerif_CCZNativeUseRosterProgram
import Theorems.Lem_QSampVerif_UnaryTupleLookup

set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval CCZInjection

theorem cczUseReadWord_width (v : ℕ) (s : Fin 10) :
    (cczUseReadWord s).length*(3*7^v) = nativeUseLayerGroupWidth v s := by
  rw [nativeUseLayerGroupWidth,← cczUseReadGroup_eq]
  let n := 3*7^v
  fin_cases s <;> first
    | (change 2*n = 1*(n+n); omega)
    | (change 1*n = n; omega)
    | (change 16*n = 8*(n+n); omega)

theorem cczUseReadGateWord_bound (s : Fin 10) : (cczUseReadGateWord s).length ≤ 16 := by
  fin_cases s <;> decide

theorem cczUseReadWord_bound (s : Fin 10) : (cczUseReadWord s).length ≤ 16 := by
  fin_cases s <;> decide

private theorem fixedRosterCommand_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (i : Fin 14) (s : Fin 10) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str}
      (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool)
      (incoming : Fin 6 × Fin width → Fin ambient)
      (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) (gates reports : ℕ),
      (∀ r j, cczUsePacketWire R member incoming (cczUseReadRole split tracks i s r) j = place (r,j)) →
      16*width ≤ gates → 16*width ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary width,
        tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
          tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]]) =
        NativeProgramEncoding.evalProgram ambient gates reports
          (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  obtain ⟨rows,hRows,hr⟩ := cczUseReadRosterRows_polytime split tracks i s
  obtain ⟨program,hProgram,hp⟩ := cczUseReadProgram_polytime s
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  let fs := [field 0,field 1,field 2,rows ∘ field 4,field 3]
  refine ⟨fun w => program (tup (fs.map fun g => g w)),hProgram.comp (UnaryTupleArithmetic.tuple_polytime fs ?_),?_⟩
  · intro g hg
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hField 0
    · exact hField 1
    · exact hField 2
    · exact hRows.comp (hField 4)
    · exact hField 3
  intro width ambient base roster R member incoming place gates reports hPlace hg hR
  let a := tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
    tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]
  let fields : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary width,a]
  let w := tup (List.ofFn fields)
  have hAt (j : Fin 5) : field j w = fields j := hF j fields
  have hRows' : rows (field 4 w) = packetRows place := by
    rw [show field 4 w = a from hAt 4,hr R member incoming]
    unfold packetRows
    apply congrArg tup
    apply congrArg List.ofFn
    funext r
    apply congrArg wireList
    apply congrArg List.ofFn
    funext j
    exact hPlace r j
  change program (tup [field 0 w,field 1 w,field 2 w,rows (field 4 w),field 3 w]) = _
  rw [hRows',hAt,hAt,hAt,hAt]
  exact hp place gates reports ((Nat.mul_le_mul_right width (cczUseReadGateWord_bound s)).trans hg)
    ((Nat.mul_le_mul_right width (cczUseReadWord_bound s)).trans hR)

/-- Each literal injection group can be dispatched from its public
coordinate/stage number and the original physical packet fields. The
same program covers all fourteen children and all ten stages. -/
theorem cczUseReadProgramFromRoster_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {width ambient base : ℕ} {roster : List Str} (i : Fin 14) (s : Fin 10)
      (R : CCZAcceptedNodeRoster width ambient roster base) (member : Fin 14 → Fin 3 → Bool)
      (incoming : Fin 6 × Fin width → Fin ambient)
      (place : Fin (cczUseReadRoleCount s) × Fin width ↪ Fin ambient) (gates reports : ℕ),
      (∀ r j, cczUsePacketWire R member incoming (cczUseReadRole split tracks i s r) j = place (r,j)) →
      16*width ≤ gates → 16*width ≤ reports →
      f (tup [unary ((finProdFinEquiv : Fin 14 × Fin 10 ≃ Fin 140) (i,s)).val,
        tup [unary ambient,unary gates,unary reports,unary width,
          tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
            tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]]]) =
        NativeProgramEncoding.evalProgram ambient gates reports
          (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl := by
  let E : Fin 14 × Fin 10 ≃ Fin 140 := finProdFinEquiv
  choose program hProgram hp using (fun q : Fin 140 => fixedRosterCommand_polytime split tracks (E.symm q).1 (E.symm q).2)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let table (w : Str) := tup (List.ofFn fun q => program q (pair 1 w))
  have hTable : PolyTimeComputable table := by
    have hEq : table = fun w => tup ((List.ofFn fun q => program q ∘ pair 1).map fun g => g w) := by
      funext w
      simp only [table,List.map_ofFn,Function.comp_def]
    rw [hEq]
    apply UnaryTupleArithmetic.tuple_polytime
    intro g hg
    obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hg
    exact (hProgram q).comp (hPair 1)
  refine ⟨fun w => lookup (tup [pair 0 w,table w]),hLookup.comp ((hPair 0).tup2 hTable),?_⟩
  intro width ambient base roster i s R member incoming place gates reports hPlace hG hR
  let q := E (i,s)
  let a := tup [unary ambient,unary gates,unary reports,unary width,
    tup [tup [unary base,unary width,cczPublicMemberWord member,tup roster],
      tup (List.ofFn fun r : Fin 6 => wireList (List.ofFn fun j => incoming (r,j)))]]
  let w := tup [unary q.val,a]
  have hTab : table w = tup (List.ofFn fun q => program q a) := by
    unfold table
    rw [show pair 1 w = a from hP 1 ![unary q.val,a]]
  change lookup (tup [pair 0 w,table w]) = _
  rw [show pair 0 w = unary q.val from hP 0 ![unary q.val,a],hTab,hl _ _ (by simp only [List.length_ofFn]; exact q.isLt),
    List.getElem_ofFn]
  change program q a = _
  have hQ : E.symm q = (i,s) := E.symm_apply_apply (i,s)
  have hh := @hp q width ambient base roster
  rw [hQ] at hh
  exact hh R member incoming place gates reports hPlace hG hR

end QSampVerif.TriorthogonalCCZ
