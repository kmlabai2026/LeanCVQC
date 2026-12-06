import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedSlotEmbeddings
import Theorems.Lem_QSampVerif_NativeMBQCOriginalSourcePrefixGeometry
import Theorems.Lem_QSampVerif_NativeMBQCOriginalMarkedDescriptions

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 11600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

noncomputable section

private abbrev Vertices (p : List MBQCCopyPlan) (k : ℕ) :=
  Σ i : Fin p.length, MBQCOriginalRosterVertex p k i

private abbrev Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- Relabel the exact marked preparation coordinate group using the
physical source positions on the two original rosters. -/
def mbqcOriginalMarkedLabelEquiv {e z e' z' : ℕ} (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z') :
    Labels e z ≃ Labels e' z' :=
  (Equiv.arrowCongr I (Equiv.refl (ZMod 8))).prodCongr
    (Equiv.arrowCongr J (Equiv.refl (ZMod 2)))

/-- The actual original source character is unchanged by reindexing
both the marked preparation word and its Fourier frequency. -/
theorem mbqcOriginalMarkedLabelEquiv_character {e z e' z' : ℕ} (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z')
    (ν y : Labels e z) :
    sourcePhaseCharacter (mbqcOriginalMarkedLabelEquiv I J ν) (mbqcOriginalMarkedLabelEquiv I J y) =
      sourcePhaseCharacter ν y := by
  change ((∏ j, equatorCharacter (ν.1 (I.symm j)) (y.1 (I.symm j))) *
    ∏ j, PauliBinary.sign (ν.2 (J.symm j) * y.2 (J.symm j))) =
    (∏ i, equatorCharacter (ν.1 i) (y.1 i)) * ∏ i, PauliBinary.sign (ν.2 i * y.2 i)
  exact congrArg₂ (· * ·)
    (Fintype.prod_equiv I.symm _ _ fun _ => rfl) (Fintype.prod_equiv J.symm _ _ fun _ => rfl)

/-- Fourier coefficients retain their exact original normalization
when the marked words and the rectangular operator columns are reindexed. -/
theorem mbqcOriginalMarkedLabelEquiv_fourier {e z e' z' : ℕ} (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z')
    {A A' B : Type*} (E : A ≃ A') (K : Labels e z → Matrix B A ℂ) (L : Labels e' z' → Matrix B A' ℂ)
    (h : ∀ y, K y = (L (mbqcOriginalMarkedLabelEquiv I J y)).submatrix id E) (ν : Labels e z) :
    instrumentFourierCoeff K (sourcePhaseCharacter ν) =
      (instrumentFourierCoeff L (sourcePhaseCharacter (mbqcOriginalMarkedLabelEquiv I J ν))).submatrix id E := by
  let M := mbqcOriginalMarkedLabelEquiv I J
  have hCard := Fintype.card_congr M
  ext b a
  simp only [instrumentFourierCoeff,Matrix.submatrix_apply,id_eq,Matrix.sum_apply,Matrix.smul_apply,hCard]
  refine Fintype.sum_equiv M _ _ fun y => ?_
  have hValue : K y b a = L (M y) b (E a) := congrFun (congrFun (h y) b) a
  rw [hValue,mbqcOriginalMarkedLabelEquiv_character]

private def insertedFrequency {A B T : Type*} [Zero T] (e : A ↪ B) (ν : A → T) (x : B) : T :=
  if h : ∃ a, e a = x then ν (Classical.choose h) else 0

private theorem insertedFrequency_geometry {A A' B B' T : Type*} [Zero T]
    (E : B ≃ B') (I : A ≃ A') (p : A ↪ B) (q : A' ↪ B')
    (h : ∀ i, q (I i) = E (p i)) (ν : A → T) (x : B) :
    insertedFrequency p ν x = insertedFrequency q (ν ∘ I.symm) (E x) := by
  have hr : (∃ i, p i = x) ↔ ∃ i, q i = E x := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨I i,(h i).trans (congrArg E hi)⟩
    · rintro ⟨i,hi⟩
      exact ⟨I.symm i,E.injective ((h (I.symm i)).symm.trans ((congrArg q (I.apply_symm_apply i)).trans hi))⟩
  by_cases hp : ∃ i, p i = x
  · have hq := hr.mp hp
    rw [insertedFrequency,dif_pos hp,insertedFrequency,dif_pos hq]
    apply congrArg ν
    apply p.injective
    refine (Classical.choose_spec hp).trans ?_
    apply E.injective
    exact ((h _).symm.trans ((congrArg q (I.apply_symm_apply _)).trans (Classical.choose_spec hq))).symm
  · have hq : ¬ ∃ i, q i = E x := fun hq => hp (hr.mpr hq)
    rw [insertedFrequency,dif_neg hp,insertedFrequency,dif_neg hq]

/-- Exact source characters commute with a public graph reindexing
when each original marked Fourier coordinate has the same physical address. -/
theorem mbqcOriginalRosterSourceCharge_geometry {p q : List MBQCCopyPlan} {k e z e' z' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z')
    (equatorP : Fin e ↪ Vertices p k) (compP : Fin z ↪ Vertices p k)
    (equatorQ : Fin e' ↪ Vertices q k) (compQ : Fin z' ↪ Vertices q k)
    (ν : (Fin e → ZMod 8) × (Fin z → ZMod 2)) :
    let E := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h k)
    (∀ i, equatorQ (I i) = E (equatorP i)) →
    (∀ i, compQ (J i) = E (compP i)) →
    mbqcOriginalRosterGeometryCharacters h k (mbqcOriginalRosterSourceCharge equatorP compP ν) =
      mbqcOriginalRosterSourceCharge equatorQ compQ (ν.1 ∘ I.symm,ν.2 ∘ J.symm) := by
  intro E hE hJ
  funext j w
  obtain ⟨i,rfl⟩ := (mbqcOriginalRosterGeometryCopies h).surjective j
  obtain ⟨v,rfl⟩ := (mbqcOriginalRosterGeometryVertex h k i).surjective w
  rw [mbqcOriginalRosterGeometryCharacters_apply,Function.comp_apply,Equiv.symm_apply_apply]
  change (insertedFrequency equatorP ν.1 ⟨i,v⟩,insertedFrequency compP ν.2 ⟨i,v⟩) =
    (insertedFrequency equatorQ (ν.1 ∘ I.symm) (E ⟨i,v⟩),
      insertedFrequency compQ (ν.2 ∘ J.symm) (E ⟨i,v⟩))
  exact Prod.ext (insertedFrequency_geometry E I equatorP equatorQ hE ν.1 ⟨i,v⟩)
    (insertedFrequency_geometry E J compP compQ hJ ν.2 ⟨i,v⟩)

private theorem markOrderEmbOfFin_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (F : α ≃o β) (s : Finset α) (t : Finset β) (h : s.map F.toEquiv.toEmbedding = t) (i : Fin s.card) :
    t.orderEmbOfFin rfl (finCongr ((Finset.card_map F.toEquiv.toEmbedding).symm.trans (congrArg Finset.card h)) i) =
      F (s.orderEmbOfFin rfl i) := by
  let hCard := (Finset.card_map F.toEquiv.toEmbedding).symm.trans (congrArg Finset.card h)
  let D : Fin s.card ≃o Fin t.card := Fin.castOrderIso hCard
  let φ (i : Fin t.card) := F (s.orderEmbOfFin rfl (D.symm i))
  have hm (i : Fin t.card) : φ i ∈ t := by
    rw [← h]
    exact Finset.mem_map.mpr ⟨s.orderEmbOfFin rfl (D.symm i),s.orderEmbOfFin_mem rfl _,rfl⟩
  have hh : φ = t.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hm (F.strictMono.comp ((s.orderEmbOfFin rfl).strictMono.comp D.symm.strictMono))
  have hi := congrFun hh (D i)
  change F (s.orderEmbOfFin rfl (D.symm (D i))) = t.orderEmbOfFin rfl (D i) at hi
  rw [OrderIso.symm_apply_apply] at hi
  exact hi.symm

/-- Under the common public geometry, increasing enumeration of the
marked source positions inserts them into the same physical live vertices. -/
theorem mbqcOriginalGraphMarkedEmbedding_geometry {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (s : Finset (Fin (mbqcPlanVertices p))) (t : Finset (Fin (mbqcPlanVertices q)))
    (hSites : s.map (finCongr (congrArg mbqcVertexCount h)).toEmbedding = t) :
    let I := finCongr ((Finset.card_map (finCongr (congrArg mbqcVertexCount h)).toEmbedding).symm.trans
      (congrArg Finset.card hSites))
    let E := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    ∀ i, mbqcOriginalGraphMarkedEmbedding q t (I i) = E (mbqcOriginalGraphMarkedEmbedding p s i) := by
  intro I E i
  apply (mbqcOriginalRosterVertexOrder q).injective
  have hP : mbqcOriginalRosterVertexOrder p (mbqcOriginalGraphMarkedEmbedding p s i) = s.orderEmbOfFin rfl i :=
    (mbqcOriginalRosterVertexOrder p).apply_symm_apply _
  have hQ : mbqcOriginalRosterVertexOrder q (mbqcOriginalGraphMarkedEmbedding q t (I i)) = t.orderEmbOfFin rfl (I i) :=
    (mbqcOriginalRosterVertexOrder q).apply_symm_apply _
  have hV (v : Vertices p 0) : mbqcOriginalRosterVertexOrder q (E v) =
      finCongr (congrArg mbqcVertexCount h) (mbqcOriginalRosterVertexOrder p v) := by
    rcases v with ⟨j,v⟩
    exact mbqcOriginalRosterVertexOrder_geometry h j v
  rw [hQ,hV,hP]
  exact markOrderEmbOfFin_map (Fin.castOrderIso (congrArg mbqcVertexCount h)) s t hSites i

private def markedTypeSlots {K : ℕ} (p : List MBQCCopyPlan) (hp : mbqcPlanVertices p ≤ K)
    (defects : Finset (Fin K)) (mode : Fin K → Prop) [DecidablePred mode] : Finset (Fin (mbqcPlanVertices p)) :=
  (mbqcOriginalActiveMarkedSlots p hp defects).filter fun i => mode (i.castLE hp)

private theorem markedTypeSlots_geometry {K : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K)
    (defects : Finset (Fin K)) (left right : Fin K → Prop) [DecidablePred left] [DecidablePred right]
    (hm : ∀ i ∈ defects, left i ↔ right i) :
    (markedTypeSlots p hp defects left).map (finCongr (congrArg mbqcVertexCount h)).toEmbedding =
      markedTypeSlots q hq defects right := by
  let F : Fin (mbqcPlanVertices p) ≃ Fin (mbqcPlanVertices q) :=
    finCongr (congrArg mbqcVertexCount h)
  ext j
  obtain ⟨i,rfl⟩ := F.surjective j
  change F i ∈ (markedTypeSlots p hp defects left).map F.toEmbedding ↔
    F i ∈ markedTypeSlots q hq defects right
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  have hSlot : (F i).castLE hq = i.castLE hp := Fin.ext rfl
  simp only [markedTypeSlots,mbqcOriginalActiveMarkedSlots,Finset.mem_filter,Finset.mem_univ,true_and,hSlot]
  exact and_congr_right (hm (i.castLE hp))

/-- Agreement of the actual equatorial/computational modes at the
marked retained sites aligns both original Fourier coordinate groups.
The modes at every unmarked site may vary freely. -/
theorem mbqcOriginalGraphMarkedCharge_geometry {K : ℕ} {p q : List MBQCCopyPlan}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hp : mbqcPlanVertices p ≤ K) (hq : mbqcPlanVertices q ≤ K) (defects : Finset (Fin K))
    (equatorialP equatorialQ : Fin K → Prop) (hm : ∀ i ∈ defects, equatorialP i ↔ equatorialQ i) :
    let F := finCongr (congrArg mbqcVertexCount h)
    let ep := (mbqcOriginalActiveMarkedSlots p hp defects).filter fun i => equatorialP (i.castLE hp)
    let eq := (mbqcOriginalActiveMarkedSlots q hq defects).filter fun i => equatorialQ (i.castLE hq)
    let zp := (mbqcOriginalActiveMarkedSlots p hp defects).filter fun i => ¬ equatorialP (i.castLE hp)
    let zq := (mbqcOriginalActiveMarkedSlots q hq defects).filter fun i => ¬ equatorialQ (i.castLE hq)
    let E := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    ∃ (I : Fin ep.card ≃ Fin eq.card) (J : Fin zp.card ≃ Fin zq.card),
      (∀ i, (eq.orderEmbOfFin rfl (I i)) = F (ep.orderEmbOfFin rfl i)) ∧
      (∀ i, (zq.orderEmbOfFin rfl (J i)) = F (zp.orderEmbOfFin rfl i)) ∧
      (∀ i, mbqcOriginalGraphMarkedEmbedding q eq (I i) = E (mbqcOriginalGraphMarkedEmbedding p ep i)) ∧
      (∀ i, mbqcOriginalGraphMarkedEmbedding q zq (J i) = E (mbqcOriginalGraphMarkedEmbedding p zp i)) ∧
      ∀ ν : Labels ep.card zp.card,
      mbqcOriginalRosterGeometryCharacters h 0 (mbqcOriginalRosterSourceCharge
        (mbqcOriginalGraphMarkedEmbedding p ep) (mbqcOriginalGraphMarkedEmbedding p zp) ν) =
      mbqcOriginalRosterSourceCharge (mbqcOriginalGraphMarkedEmbedding q eq)
        (mbqcOriginalGraphMarkedEmbedding q zq) (mbqcOriginalMarkedLabelEquiv I J ν) := by
  intro F ep eq zp zq E
  have he : ep.map F.toEmbedding = eq :=
    markedTypeSlots_geometry h hp hq defects equatorialP equatorialQ hm
  have hz : zp.map F.toEmbedding = zq :=
    markedTypeSlots_geometry h hp hq defects (fun i => ¬ equatorialP i) (fun i => ¬ equatorialQ i)
      (fun i hi => not_congr (hm i hi))
  let I := finCongr ((Finset.card_map F.toEmbedding).symm.trans (congrArg Finset.card he))
  let J := finCongr ((Finset.card_map F.toEmbedding).symm.trans (congrArg Finset.card hz))
  have hE := mbqcOriginalGraphMarkedEmbedding_geometry h ep eq he
  have hJ := mbqcOriginalGraphMarkedEmbedding_geometry h zp zq hz
  refine ⟨I,J,?_,?_,hE,hJ,?_⟩
  · exact markOrderEmbOfFin_map (Fin.castOrderIso (congrArg mbqcVertexCount h)) ep eq he
  · exact markOrderEmbOfFin_map (Fin.castOrderIso (congrArg mbqcVertexCount h)) zp zq hz
  · intro ν
    exact mbqcOriginalRosterSourceCharge_geometry h I J _ _ _ _ ν hE hJ

/-- The original rank/color change preserves both input fields needed
for the physical graph ciphertext recurrence. The prescribed clear
products still use the two actual rosters. -/
theorem mbqcOriginalRosterSourceFourierSide_geometry {p q : List MBQCCopyPlan} {n e z e' z' : ℕ} {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z')
    (equatorP : Fin e ↪ Vertices p 0) (compP : Fin z ↪ Vertices p 0)
    (equatorQ : Fin e' ↪ Vertices q 0) (compQ : Fin z' ↪ Vertices q 0)
    (K : Labels e z → Matrix (Qubits n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (L : Labels e' z' → Matrix (Qubits n) (MBQCOriginalRosterBasis q S 0) ℂ)
    (ψ : MBQCOriginalRosterBasis p S 0 → ℂ) (φ : MBQCOriginalRosterBasis q S 0 → ℂ) :
    let E := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    let B := mbqcOriginalRosterGeometryBasis h S 0
    let M := mbqcOriginalMarkedLabelEquiv I J
    (∀ i, equatorQ (I i) = E (equatorP i)) →
    (∀ i, compQ (J i) = E (compP i)) →
    (∀ y, K y = (L (M y)).submatrix id B) →
    ∀ ν, let u := mbqcOriginalRosterSourceFourierSide equatorP compP K ψ ν
      let v := mbqcOriginalRosterSourceFourierSide equatorQ compQ L φ (M ν)
      u.cipher = v.cipher.submatrix id B ∧ mbqcOriginalRosterGeometryCharacters h 0 u.charge = v.charge := by
  intro E B M hE hJ hRect ν u v
  exact ⟨mbqcOriginalMarkedLabelEquiv_fourier I J B K L hRect ν,
    mbqcOriginalRosterSourceCharge_geometry h I J equatorP compP equatorQ compQ ν hE hJ⟩

/-- The same original long key, indexed by chronological vertex
ordinal, has the same marked descriptions in both ranked rosters. -/
theorem mbqcOriginalRosterSourceDescriptions_geometry {p q : List MBQCCopyPlan} {e z e' z' : ℕ}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z')
    (equatorP : Fin e ↪ Vertices p 0) (compP : Fin z ↪ Vertices p 0)
    (equatorQ : Fin e' ↪ Vertices q 0) (compQ : Fin z' ↪ Vertices q 0) :
    let E := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    let F : Fin (mbqcPlanVertices p) ≃ Fin (mbqcPlanVertices q) := finCongr (congrArg mbqcVertexCount h)
    (∀ i, equatorQ (I i) = E (equatorP i)) →
    (∀ i, compQ (J i) = E (compP i)) →
    ∀ key : Fin (mbqcPlanVertices p) → MBQCPadWord.Key,
    mbqcOriginalRosterSourceDescriptions equatorQ compQ ((mbqcOriginalRosterInputKeysEquiv q).symm (key ∘ F.symm)) =
      mbqcOriginalMarkedLabelEquiv I J (mbqcOriginalRosterSourceDescriptions equatorP compP
        ((mbqcOriginalRosterInputKeysEquiv p).symm key)) := by
  intro E F hEquator hComp key
  let left := (mbqcOriginalRosterInputKeysEquiv p).symm key
  let right := (mbqcOriginalRosterInputKeysEquiv q).symm (key ∘ F.symm)
  have hAt (v : Vertices p 0) : right (E v).1 (E v).2 = left v.1 v.2 := by
    have hOrder : mbqcOriginalRosterVertexOrder q (E v) = F (mbqcOriginalRosterVertexOrder p v) :=
      mbqcOriginalRosterVertexOrder_geometry h v.1 v.2
    change key (F.symm (mbqcOriginalRosterVertexOrder q (E v))) = key (mbqcOriginalRosterVertexOrder p v)
    rw [hOrder]
    exact congrArg key (F.symm_apply_apply _)
  apply Prod.ext
  · funext i
    obtain ⟨j,rfl⟩ := I.surjective i
    change equatorPadExponent (right (equatorQ (I j)).1 (equatorQ (I j)).2).1 (right (equatorQ (I j)).1 (equatorQ (I j)).2).2 =
      equatorPadExponent (left (equatorP (I.symm (I j))).1 (equatorP (I.symm (I j))).2).1
        (left (equatorP (I.symm (I j))).1 (equatorP (I.symm (I j))).2).2
    rw [hEquator,Equiv.symm_apply_apply,hAt]
  · funext i
    obtain ⟨j,rfl⟩ := J.surjective i
    change (right (compQ (J j)).1 (compQ (J j)).2).1 = (left (compP (J.symm (J j))).1 (compP (J.symm (J j))).2).1
    rw [hComp,Equiv.symm_apply_apply,hAt]

/-- Agreement of the physical source coefficients at every original
long key determines their equality on the entire marked Fourier
chart, with the corresponding physical basis transport. -/
theorem mbqcOriginalRosterSourceCoefficient_geometry {p q : List MBQCCopyPlan} {n e z e' z' : ℕ} {S : Type*}
    (h : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (I : Fin e ≃ Fin e') (J : Fin z ≃ Fin z')
    (equatorP : Fin e ↪ Vertices p 0) (compP : Fin z ↪ Vertices p 0)
    (equatorQ : Fin e' ↪ Vertices q 0) (compQ : Fin z' ↪ Vertices q 0)
    (K : Labels e z → Matrix (Qubits n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (L : Labels e' z' → Matrix (Qubits n) (MBQCOriginalRosterBasis q S 0) ℂ) :
    let E := Equiv.sigmaCongr (mbqcOriginalRosterGeometryCopies h) (mbqcOriginalRosterGeometryVertex h 0)
    let F : Fin (mbqcPlanVertices p) ≃ Fin (mbqcPlanVertices q) := finCongr (congrArg mbqcVertexCount h)
    let B := mbqcOriginalRosterGeometryBasis h S 0
    let pWord (key : Fin (mbqcPlanVertices p) → MBQCPadWord.Key) :=
      mbqcOriginalRosterSourceDescriptions equatorP compP ((mbqcOriginalRosterInputKeysEquiv p).symm key)
    let qWord (key : Fin (mbqcPlanVertices p) → MBQCPadWord.Key) :=
      mbqcOriginalRosterSourceDescriptions equatorQ compQ ((mbqcOriginalRosterInputKeysEquiv q).symm (key ∘ F.symm))
    (∀ i, equatorQ (I i) = E (equatorP i)) →
    (∀ i, compQ (J i) = E (compP i)) →
    (∀ key, K (pWord key) = (L (qWord key)).submatrix id B) →
    ∀ ν, K ν = (L (mbqcOriginalMarkedLabelEquiv I J ν)).submatrix id B := by
  intro E F B pWord qWord hEquator hComp hOperator ν
  obtain ⟨book,hBook⟩ := mbqcOriginalRosterSourceDescriptions_surjective equatorP compP ν
  let key := mbqcOriginalRosterInputKeysEquiv p book
  have hp : pWord key = ν := by
    unfold pWord key
    rwa [Equiv.symm_apply_apply]
  have hq : qWord key = mbqcOriginalMarkedLabelEquiv I J (pWord key) :=
    mbqcOriginalRosterSourceDescriptions_geometry h I J equatorP compP equatorQ compQ hEquator hComp key
  have hMatch := hOperator key
  rw [hq,hp] at hMatch
  exact hMatch

end

end QSampVerif
