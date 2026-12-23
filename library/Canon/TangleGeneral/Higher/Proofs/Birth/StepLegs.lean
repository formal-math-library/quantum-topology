import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStage
import Canon.TangleGeneral.Higher.Proofs.Birth.LegsBirth
import Canon.TangleGeneral.Higher.Proofs.Birth.BoxStarts
import Canon.TangleGeneral.Higher.Proofs.SheetFamily

/-!
# The legs of the step of births

In the part at the births of a step of births, of the formed stars of a class which holds the
formed tangles, trimming, the inner intervals and the squeeze keep both the tangles of the earlier
step and the new ones of the middle, as they keep the new points.  So the earlier step includes in
the part by a weak equivalence when a last deformation from the squeezed tangles ends in it.  The
new middle of the part is a part itself, on which the tangles descend, and a chain of deformations
of it from the squeezed tangles extends to one from the identity: it is read slot by slot when the
chain ends at the starts of long boxes.

## Main definitions

* `TangleGeneral.Higher.birthInnerStage`: the inner intervals after trimming.
* `TangleGeneral.Higher.birthNewSqueeze`: **the squeeze on the new middle.**
* `TangleGeneral.Higher.birthStages`: **a chain from the identity through the squeeze.**

## Main results

* `TangleGeneral.Higher.mem_newPart_oneNewSub`: equal new points keep the new middle.
* `TangleGeneral.Higher.birthStages_keep`, `birthStages_zero`, `birthStages_join`: the chain.
* `TangleGeneral.Higher.isWeakEquivalence_birthPart_inf_markedSub`: **the old leg of the step.**
* `TangleGeneral.Higher.isWeakEquivalence_boxSlot_reading_of_squeezed`: **the middle leg.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeLong_le)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section General

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {G G₀ : MarkCondition k (n + 1) (Mark k n)}

/-- **Equal new points keep the new middle**, for tangles with the property. -/
theorem mem_newPart_oneNewSub (hG : IsGoodOffHorizontal π G)
    {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π (Mark k n)).obj K).obj L → Prop}
    {hP : (newMarking π G₀).IsCentreCondition P}
    (h : IsCentredStep (newMarking π G₀) (oneNewSub π G hP)) {L : SimplexCategoryᵒᵖ}
    {z z' : ((markedTangles π (Mark k n)).obj d).obj L} (hPz : P z')
    (hpt : ∀ (G' : MarkCondition k (n + 1) (Mark k n)) y s,
      (newMarking π G').IsPoint z' y s ↔ (newMarking π G').IsPoint z y s)
    (hz : z ∈ (newPart h.mem_of_simplicial d).obj L) :
    z' ∈ (newPart h.mem_of_simplicial d).obj L := by
  have hun : ∀ G' : MarkCondition k (n + 1) (Mark k n),
      (newMarking π G').unmarked.Mem z' ↔ (newMarking π G').unmarked.Mem z :=
    fun G' ↦ forall₂_congr fun y s ↦ not_congr (hpt G' y s)
  obtain ⟨⟨hm, hc⟩, hold⟩ := hz
  refine ⟨⟨(unmarked_newMarking hG).le z' ((hun G).2 ((unmarked_newMarking hG).ge z hm)), ?_⟩,
    fun e ↦ hold ((hun G₀).1 e)⟩
  obtain ⟨⟨c, hcc, hcy⟩, -⟩ := hc.resolve_left hold
  exact Or.inr ⟨⟨c, hcc, fun y s ↦ (hpt G₀ y s).trans (hcy y s)⟩, hPz⟩

variable (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (S : SimplexData (birthPart π p Q B IsStarMember d : SSet)) (hn : 1 ≤ n)

/-- **The inner intervals after trimming** on the part at the births. -/
def birthInnerStage : S.Stage :=
  (innerStage S fun w z ↦ innerCut_mem_birthPart hB hn w z).after
    (birthTrimStage hπ hQ hB S hn)

variable {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
  (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len)

/-- Trimming keeps the new points. -/
theorem isPoint_birthTrimStage_iff :
    (newMarking π G₀).IsPoint (S.toSimplex ((birthTrimStage hπ hQ hB S hn).deform w D)).1 y s ↔
      (newMarking π G₀).IsPoint (S.toSimplex D).1 y s := by
  rw [birthTrimStage, toSimplex_trimStage]
  exact isPoint_trimTangle_iff _ _ _ _ y s

/-- So do the inner intervals after trimming. -/
theorem isPoint_birthInnerStage_iff :
    (newMarking π G₀).IsPoint (S.toSimplex ((birthInnerStage hπ hQ hB S hn).deform w D)).1 y s ↔
      (newMarking π G₀).IsPoint (S.toSimplex D).1 y s := by
  refine Iff.trans ?_ (isPoint_birthTrimStage_iff hπ hQ hB S hn (fun _ ↦ 1) D y s)
  show (newMarking π G₀).IsPoint (S.toSimplex ((innerStage S _).deform w
    ((birthTrimStage hπ hQ hB S hn).deform (fun _ ↦ 1) D))).1 y s ↔ _
  rw [toSimplex_innerStage]
  exact isPoint_innerCut_iff _ w G₀ y s

/-- At the end the inner intervals give the first map. -/
theorem toSimplex_birthInnerStage_one :
    (S.toSimplex ((birthInnerStage hπ hQ hB S hn).deform (fun _ ↦ 1) D)).1 =
      (birthFirstMap hπ hQ hB S hn).app L (S.toSimplex D) :=
  (toSimplex_innerStage S (fun w z ↦ innerCut_mem_birthPart hB hn w z) _ _).trans
    (trimmedInnerMap_app S _ D).symm

/-- Trimming starts at the identity. -/
theorem toSimplex_birthTrimStage_zero :
    S.toSimplex ((birthTrimStage hπ hQ hB S hn).deform (fun _ ↦ 0) D) = S.toSimplex D :=
  Subtype.ext ((toSimplex_trimStage hπ hQ hasBirthFormNear_of_mem_birthPart S
    (fun w z ↦ trimmedAt_mem_birthPart hπ hQ hB hn w z) _ D).trans
      (trimmedAt_zero hπ hQ _ _))

/-- So does the squeeze. -/
theorem isPoint_birthSqueezeStage_iff :
    (newMarking π G₀).IsPoint (S.toSimplex ((birthSqueezeStage hπ hQ hB S hn).deform w D)).1 y s ↔
      (newMarking π G₀).IsPoint (S.toSimplex D).1 y s := by
  refine Iff.trans (isPoint_foldSqueezeStage_iff S _ _ _ _ w D y s) ?_
  rw [← toSimplex_birthInnerStage_one hπ hQ hB S hn D]
  exact isPoint_birthInnerStage_iff hπ hQ hB S hn _ D y s

include hπ hQ in
/-- **The old leg at the births**, for the tangles of a condition. -/
theorem isWeakEquivalence_birthPart_inf_markedSub (h₀ : IsGoodOffHorizontal π G₀) (last : S.Stage)
    (hlast₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((birthSqueezeStage hπ hQ hB S hn).deform (fun _ ↦ 1) D) =
        S.toSimplex (last.deform (fun _ ↦ 0) D))
    (hlast : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      (markedSub G₀ π).Mem (S.toSimplex D).1 →
        (markedSub G₀ π).Mem (S.toSimplex (last.deform w D)).1)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      (markedSub G₀ π).Mem (S.toSimplex (last.deform (fun _ ↦ 1) D)).1) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : birthPart π p Q B IsStarMember d ⊓ (markedSub G₀ π).set d ≤
        birthPart π p Q B IsStarMember d)) := by
  revert hlast hend
  rw [← unmarked_newMarking h₀]
  exact fun hlast hend ↦
    isWeakEquivalence_birthPart_inf_unmarked hπ hQ hB S hn last hlast₀ hlast hend

variable (hG : IsGoodOffHorizontal π G)
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π G₀).IsCentreCondition P}
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (h : IsCentredStep (newMarking π G₀) (oneNewSub π G hP))

include hG hBP in
/-- **The three deformations to the squeezed tangles keep the new middle.** -/
theorem birthStages_keep (hD : (S.toSimplex D).1 ∈ (newPart h.mem_of_simplicial d).obj L) :
    (S.toSimplex ((birthTrimStage hπ hQ hB S hn).deform w D)).1 ∈
        (newPart h.mem_of_simplicial d).obj L ∧
      (S.toSimplex ((birthInnerStage hπ hQ hB S hn).deform w D)).1 ∈
        (newPart h.mem_of_simplicial d).obj L ∧
      (S.toSimplex ((birthSqueezeStage hπ hQ hB S hn).deform w D)).1 ∈
        (newPart h.mem_of_simplicial d).obj L :=
  have hmem : ∀ E : S.Data L, P (S.toSimplex E).1 := fun E ↦ hBP _ (S.toSimplex E).2.1.2
  ⟨mem_newPart_oneNewSub hG h (hmem _)
      (fun _ y s ↦ isPoint_birthTrimStage_iff hπ hQ hB S hn w D y s) hD,
    mem_newPart_oneNewSub hG h (hmem _)
      (fun _ y s ↦ isPoint_birthInnerStage_iff hπ hQ hB S hn w D y s) hD,
    mem_newPart_oneNewSub hG h (hmem _)
      (fun _ y s ↦ isPoint_birthSqueezeStage_iff hπ hQ hB S hn w D y s) hD⟩

variable (T : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
  ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet))

include hG hBP in
/-- **The squeeze on the new middle of the part at the births.** -/
def birthNewSqueeze : T.Stage :=
  (birthSqueezeStage hπ hQ hB (SimplexData.self _) hn).onInf
    (fun _ w D hD ↦ (birthStages_keep hπ hQ hB _ hn w D hG hBP h hD).2.2) T

/-- Its values are those of the squeeze. -/
theorem toSimplex_birthNewSqueeze (E : T.Data L) :
    (T.toSimplex ((birthNewSqueeze hπ hQ hB hn hG hBP h T).deform w E)).1 =
      ((SimplexData.self _).toSimplex ((birthSqueezeStage hπ hQ hB (SimplexData.self _) hn).deform w
        (⟨(T.toSimplex E).1, (T.toSimplex E).2.1⟩ :
          (birthPart π p Q B IsStarMember d : SSet).obj L))).1 :=
  SimplexData.Stage.toSimplex_onInf _ _ T w E _ rfl

section Chain

variable {c : ℕ} (Ψ : Fin (c + 1) → T.Stage)

include hG hBP in
/-- **The chain through the squeeze** on the new middle of the part: trimming, the inner
intervals, the squeeze, and then further deformations. -/
def birthStages : Fin (c + 4) → T.Stage :=
  Fin.cons ((birthTrimStage hπ hQ hB (SimplexData.self _) hn).onInf
      (fun _ w D hD ↦ (birthStages_keep hπ hQ hB _ hn w D hG hBP h hD).1) T)
    (Fin.cons ((birthInnerStage hπ hQ hB (SimplexData.self _) hn).onInf
      (fun _ w D hD ↦ (birthStages_keep hπ hQ hB _ hn w D hG hBP h hD).2.1) T)
    (Fin.cons (birthNewSqueeze hπ hQ hB hn hG hBP h T) Ψ))

/-- **It starts at the identity.** -/
theorem birthStages_zero (L : SimplexCategoryᵒᵖ) (E : T.Data L) :
    T.toSimplex ((birthStages hπ hQ hB hn hG hBP h T Ψ 0).deform (fun _ ↦ 0) E) =
      T.toSimplex E := by
  let S := SimplexData.self (birthPart π p Q B IsStarMember d : SSet.{0})
  let z : (birthPart π p Q B IsStarMember d : SSet).obj L :=
    ⟨(T.toSimplex E).1, (T.toSimplex E).2.1⟩
  show T.toSimplex (((birthTrimStage hπ hQ hB S hn).onInf
    (fun _ w D hD ↦ (birthStages_keep hπ hQ hB S hn w D hG hBP h hD).1) T).deform _ E) = _
  exact Subtype.ext (((birthTrimStage hπ hQ hB S hn).toSimplex_onInf _ T _ E z rfl).trans
    (congrArg Subtype.val (toSimplex_birthTrimStage_zero hπ hQ hB S hn z)))

/-- **It is joined end to end** when the further deformations are, from the squeezed tangles. -/
theorem birthStages_join
    (hjoin₀ : ∀ (L : SimplexCategoryᵒᵖ) (E : T.Data L),
      T.toSimplex ((birthNewSqueeze hπ hQ hB hn hG hBP h T).deform (fun _ ↦ 1) E) =
        T.toSimplex ((Ψ 0).deform (fun _ ↦ 0) E))
    (hjoin : ∀ (i : Fin c) (L : SimplexCategoryᵒᵖ) (E : T.Data L),
      T.toSimplex ((Ψ i.castSucc).deform (fun _ ↦ 1) E) =
        T.toSimplex ((Ψ i.succ).deform (fun _ ↦ 0) E))
    (i : Fin (c + 3)) (L : SimplexCategoryᵒᵖ) (E : T.Data L) :
    T.toSimplex ((birthStages hπ hQ hB hn hG hBP h T Ψ i.castSucc).deform (fun _ ↦ 1) E) =
      T.toSimplex ((birthStages hπ hQ hB hn hG hBP h T Ψ i.succ).deform (fun _ ↦ 0) E) := by
  let S := SimplexData.self (birthPart π p Q B IsStarMember d : SSet.{0})
  let z : (birthPart π p Q B IsStarMember d : SSet).obj L :=
    ⟨(T.toSimplex E).1, (T.toSimplex E).2.1⟩
  have key : ∀ (Φ Φ' : S.Stage) (hΦ hΦ'),
      S.toSimplex (Φ.deform (fun _ ↦ 1) z) = S.toSimplex (Φ'.deform (fun _ ↦ 0) z) →
      T.toSimplex ((Φ.onInf hΦ T).deform (fun _ ↦ 1) E) =
        T.toSimplex ((Φ'.onInf (B := newPart h.mem_of_simplicial d) hΦ' T).deform (fun _ ↦ 0) E) :=
    fun Φ Φ' hΦ hΦ' e ↦ Subtype.ext ((Φ.toSimplex_onInf hΦ T _ E z rfl).trans
      ((congrArg Subtype.val e).trans (Φ'.toSimplex_onInf hΦ' T _ E z rfl).symm))
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i) i
  · refine key (birthTrimStage hπ hQ hB S hn) (birthInnerStage hπ hQ hB S hn)
      (fun _ w D hD ↦ (birthStages_keep hπ hQ hB S hn w D hG hBP h hD).1)
      (fun _ w D hD ↦ (birthStages_keep hπ hQ hB S hn w D hG hBP h hD).2.1) ?_
    exact ((innerStage S fun w z ↦ innerCut_mem_birthPart hB hn w z).toSimplex_after_zero
      (birthTrimStage hπ hQ hB S hn) (fun _ E ↦ toSimplex_innerStage_zero S _ E) z).symm
  · refine key (birthInnerStage hπ hQ hB S hn) (birthSqueezeStage hπ hQ hB S hn)
      (fun _ w D hD ↦ (birthStages_keep hπ hQ hB S hn w D hG hBP h hD).2.1)
      (fun _ w D hD ↦ (birthStages_keep hπ hQ hB S hn w D hG hBP h hD).2.2) ?_
    exact (Subtype.ext ((toSimplex_birthInnerStage_one hπ hQ hB S hn z).trans
      (toSimplex_foldSqueezeStage_zero S _ (nonempty_foldStar_birthFirstMap hπ hQ hB S hn) hn
        (squeezeFold_birthFirstMap_mem hπ hQ hB S hn) z).symm))
  · exact hjoin₀ L E
  · exact hjoin i L E

end Chain

end General

variable {k m : ℕ} {p : Fin (m + 2)}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj K).obj L → Prop}
  (hP : (newMarking (baseMap 0 k (m + 2))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P)
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Q : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
  (hQ : IsOpenCondition Q)
  {B : Sub (markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1)))}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)

/-- **The middle leg over any long boxes**: for configurations in the middle whose long boxes
start outside the earlier step, are formed and stars off the boundary and are read at their starts
by a weak equivalence, a chain of deformations of the new middle from the squeezed tangles
which ends on a slot at starts makes the reading a weak equivalence there. -/
theorem isWeakEquivalence_boxSlot_reading_of_squeezed
    (hBP : ∀ {d L}
      (z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
    {T R : SSet.{0}} [SSet.KanComplex T] [SSet.KanComplex R]
    {C : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight T ⟶ (birthMiddle p hP).toDiagram}
    {H : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (T ⊗ Δ[1]) ⟶
      markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1))}
    (hstart : cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H = Functor.whiskerRight
      (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight T) ≫ C ≫
        (birthMiddle p hP).ι)
    (hlower : ∀ (l : SimplexCategoryᵒᵖ) (u : T.obj l),
      ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem ((H.app (op (cubeIndex (k + m + 2)))).app l
        (ULift.up (𝟙 _), (SSet.ι₀ : T ⟶ T ⊗ Δ[1]).app l u)))
    (hform : ∀ (l : SimplexCategoryᵒᵖ) (y : (T ⊗ Δ[1] : SSet.{0}).obj l),
      (birthFormedSub (baseMap 0 k (m + 2)) p Q B).Mem
        ((H.app (op (cubeIndex (k + m + 2)))).app l (ULift.up (𝟙 _), y)))
    (hstar : ∀ (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {l : SimplexCategoryᵒᵖ}
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
        tensorRight (T ⊗ Δ[1])).obj d).obj l),
      ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down →
        (H.app d).app l z ∈ (memberwisePart IsStarMember d).obj l)
    (r : ((birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0}) ⟶ R)
    (ρ : T ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (hread : ∀ (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight T).obj d).obj l)
      (hz : ((cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ H).app d).app l z ∈
        (birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d ⊓
          newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d).obj l),
      r.app l ⟨_, hz⟩ = ρ.app l z.2)
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)
    (S : SimplexData ((birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d ⊓
      newPart (isCentredStep_birthMiddle hP).mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex) : SSet))
    {c : ℕ} (Ψ : Fin (c + 1) → S.Stage)
    (hjoin₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((birthNewSqueeze (fun _ ↦ toSubmodule_baseGrass) hQ hB (Nat.le_add_left 1 m)
        (isGoodOffHorizontal_classCondition _ _) hBP (isCentredStep_birthMiddle hP) S).deform
          (fun _ ↦ 1) D) = S.toSimplex ((Ψ 0).deform (fun _ ↦ 0) D))
    (hjoin : ∀ (i : Fin c) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Ψ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Ψ i.succ).deform (fun _ ↦ 0) D))
    (u : (partSlot ((isCentredStep_birthMiddle hP).middleSlot
        (birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d)) t : SSet.{0}) ⟶ T)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L)
      (ht : (((isCentredStep_birthMiddle hP).middleSlot
          (birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d)).app L (S.toSimplex D) :
        OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) = t),
        (S.toSimplex ((Ψ (Fin.last c)).deform (fun _ ↦ 1) D)).1 =
          (((isCentredStep_birthMiddle hP).startModel
            (birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d)
            (boxStart H) (fun {_} z ↦ boxStart_mem_birthMiddle hP hstart z)
            (not_mem_unmarked_boxStart hlower)
            (fun {_} z ↦ boxStart_mem_birthPart hform hstar z) t).app L
            (u.app L ⟨S.toSimplex D, ht⟩)).1.1) :
    Canon.IsWeakEquivalence ((partSlot ((isCentredStep_birthMiddle hP).middleSlot
        (birthPart (baseMap 0 k (m + 2)) p Q B IsStarMember d)) t).ι ≫ r) := by
  have hπ : ∀ x, (baseMap 0 k (m + 2) x).toSubmodule = basePlane 0 k (m + 2) :=
    fun _ ↦ toSubmodule_baseGrass
  exact isWeakEquivalence_boxSlot_reading hP hstart hlower hform hstar r ρ hread hρ t
    (birthStages hπ hQ hB (Nat.le_add_left 1 m) _ hBP (isCentredStep_birthMiddle hP) S Ψ)
    (birthStages_zero hπ hQ hB (Nat.le_add_left 1 m) _ hBP (isCentredStep_birthMiddle hP) S Ψ)
    (birthStages_join hπ hQ hB (Nat.le_add_left 1 m) _ hBP (isCentredStep_birthMiddle hP) S Ψ
      hjoin₀ hjoin) u hend

end TangleGeneral.Higher

end
