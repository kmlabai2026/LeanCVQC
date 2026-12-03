import Theorems.Lem_QSampVerif_ProtocolDistillationKeyBank
import Theorems.Lem_QSampVerif_ProtocolSelectedJobSeparation

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic Distillation

/-- Decode a selected physical coordinate from the original roster's
literal job, leaf and wire fields. -/
theorem preparationRosterWireFromRecord_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ v depth bits base ambient sourceRounds (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes keys : List Str)
      (hLen : jobs.length = tapes.length)
      (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
      (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
      (addr : PreparedRosterAddress v depth jobs),
      let plans := preparationRosterPlans v depth bits π jobs tapes
      let copies := mbqcVerifierCopies 0 0 sourceRounds plans
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      let global := preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys
      f (tup [unary addr.1.val,unary addr.2.1.val,unary addr.2.2.val,tup roster]) = unary (global addr).val := by
  obtain ⟨read,hRead,hr⟩ := unaryTupleLookup_polytime
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨wire,hWire,hw⟩ := tupField_polytime (0 : Fin 2)
  let job (w : Str) := read (tup [field 0 w,field 3 w])
  have hJob : PolyTimeComputable job := hRead.comp ((hField 0).tup2 (hField 3))
  let leaf (w : Str) := read (tup [field 1 w,job w])
  have hLeaf : PolyTimeComputable leaf := hRead.comp ((hField 1).tup2 hJob)
  let row := wire ∘ leaf
  have hRow : PolyTimeComputable row := hWire.comp hLeaf
  refine ⟨fun w => read (tup [field 2 w,row w]),hRead.comp ((hField 2).tup2 hRow),?_⟩
  intro v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr plans copies reveals roster global
  rcases addr with ⟨i,j,r⟩
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let hL : L.selected.length = jobs[i].realCopies depth :=
    preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i
  let selected := Fin.cast hL.symm j
  let a : Fin 4 → Str := ![unary i.val,unary j.val,unary r.val,tup roster]
  let w := tup (List.ofFn a)
  have hA (q : Fin 4) : field q w = a q := hF q a
  let bank := L.distillationBank keys
  have hR : roster[i.val]? = some (distillationKeyRecords bank) :=
    (preparationRosterLeafPlacement_at v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys i).trans
      (congrArg some (L.distillationBank_encode keys).symm)
  obtain ⟨hi,hRoster⟩ := List.getElem?_eq_some_iff.mp hR
  have hJob' : job w = distillationKeyRecords bank := by
    change read (tup [field 0 w,field 3 w]) = _
    rw [show field 0 w = unary i.val from hA 0,show field 3 w = tup roster from hA 3,hr _ _ hi,hRoster]
  have hBank : j.val < bank.length := by
    rw [show bank.length = L.selected.length from L.distillationBank_length keys,hL]
    exact j.isLt
  have hLeaf' : leaf w = tup [bank[j.val].1,tup bank[j.val].2] := by
    change read (tup [field 1 w,job w]) = _
    rw [show field 1 w = unary j.val from hA 1,hJob',distillationKeyRecords,hr _ _ (by simpa only [List.length_map] using hBank),
      List.getElem_map]
  have hBankRow : bank[j.val].1 = wireList (List.ofFn fun t => L.wire selected t) := by
    simp only [bank,PreparationLeafPlacement.distillationBank,List.getElem_ofFn]
    rfl
  have hRow' : row w = wireList (List.ofFn fun t => L.wire selected t) := by
    change wire (leaf w) = _
    rw [hLeaf',show wire (tup [bank[j.val].1,tup bank[j.val].2]) = bank[j.val].1 from hw ![bank[j.val].1,tup bank[j.val].2],hBankRow]
  change read (tup [field 2 w,row w]) = _
  rw [show field 2 w = unary r.val from hA 2,hRow']
  unfold wireList
  rw [hr _ _ (by simpa only [List.length_map,List.length_ofFn] using r.isLt),List.getElem_map,List.getElem_ofFn]
  rfl

/-- The placed selected coordinates are determined by the actual
serialized roster, so two certified charts of the same records agree. -/
theorem preparationRosterWirePlacement_eq_of_roster (v depth ambient : ℕ) (jobs : List PreparationTreeKind)
    (bits₁ base₁ rounds₁ bits₂ base₂ rounds₂ : ℕ) (π₁ π₂ : Equiv.Perm (Fin (3*7^v)))
    (tapes₁ keys₁ tapes₂ keys₂ : List Str)
    (hLen₁ : jobs.length = tapes₁.length) (hLen₂ : jobs.length = tapes₂.length)
    (hData₁ : base₁+mbqcPlanVertices (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁) ≤ ambient)
    (hData₂ : base₂+mbqcPlanVertices (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂) ≤ ambient)
    (hKeys₁ : ((mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₁.length)
    (hKeys₂ : ((mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₂.length) :
    let roster₁ := preparationSelectedRosterBank v base₁ jobs (preparationRosterRevealRows v depth bits₁ π₁ jobs tapes₁)
      (mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)) keys₁
    let roster₂ := preparationSelectedRosterBank v base₂ jobs (preparationRosterRevealRows v depth bits₂ π₂ jobs tapes₂)
      (mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ jobs tapes₂)) keys₂
    roster₁ = roster₂ →
    preparationRosterWirePlacement v depth bits₁ base₁ ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ =
      preparationRosterWirePlacement v depth bits₂ base₂ ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ := by
  intro roster₁ roster₂ hRoster
  obtain ⟨f,_,hf⟩ := preparationRosterWireFromRecord_polytime
  ext addr
  have hFirst := hf v depth bits₁ base₁ ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ addr
  have hSecond := hf v depth bits₂ base₂ ambient rounds₂ π₂ jobs tapes₂ keys₂ hLen₂ hData₂ hKeys₂ addr
  let req (roster : List Str) := tup [unary addr.1.val,unary addr.2.1.val,unary addr.2.2.val,tup roster]
  change f (req roster₁) = _ at hFirst
  change f (req roster₂) = _ at hSecond
  have he := hFirst.symm.trans ((congrArg (f ∘ req) hRoster).trans hSecond)
  simpa only [unary,List.length_replicate] using congrArg List.length he

/-- Once two accepted banks share the original number of jobs, equality
of their tuple encodings identifies every record. -/
theorem preparationRosterRecords_eq_of_code {a b : List Str} (hLength : a.length = b.length)
    (hCode : tup a = tup b) : a = b := by
  obtain ⟨read,_,hr⟩ := unaryTupleLookup_polytime
  apply List.ext_getElem hLength
  intro i ha hb
  have he : read (tup [unary i,tup a]) = read (tup [unary i,tup b]) := by rw [hCode]
  exact (hr a i ha).symm.trans (he.trans (hr b i hb))

/-- The flattened permutation is determined coordinate by coordinate by
the original serialized ordered wire list. -/
theorem preparationPermutation_eq_of_code {n : ℕ} {a b : Equiv.Perm (Fin n)}
    (hCode : wireList (List.ofFn a) = wireList (List.ofFn b)) : a = b := by
  obtain ⟨read,_,hr⟩ := unaryTupleLookup_polytime
  ext i
  let ar := (List.ofFn a).map (fun j : Fin n => unary j.val)
  let br := (List.ofFn b).map (fun j : Fin n => unary j.val)
  have hAr : i.val < ar.length := by simpa only [ar,List.length_map,List.length_ofFn] using i.isLt
  have hBr : i.val < br.length := by simpa only [br,List.length_map,List.length_ofFn] using i.isLt
  have he : read (tup [unary i.val,tup ar]) = read (tup [unary i.val,tup br]) :=
    congrArg (fun s => read (tup [unary i.val,s])) hCode
  have hEq := (hr ar i.val hAr).symm.trans (he.trans (hr br i.val hBr))
  simp only [ar,br,List.getElem_map,List.getElem_ofFn,Fin.eta] at hEq
  simpa only [unary,List.length_replicate] using congrArg List.length hEq

end QSampVerif
