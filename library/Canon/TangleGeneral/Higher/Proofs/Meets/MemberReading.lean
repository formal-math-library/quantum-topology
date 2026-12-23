import Canon.TangleGeneral.Higher.Proofs.Meets.OldPath
import Canon.TangleGeneral.Higher.Proofs.Meets.Reading
import Canon.TangleGeneral.Higher.Proofs.Birth.Param

/-!
# The readings of families with moving marks in a meet

At a horizontal point the turn of a member is that of its frames, whatever its mark.  So at the
new points a family of members with moving marks is read in a meet by the turns of its frames,
scaled by the weights of its marks at the parameter: these are the values of the moved cells and
of the starts of the moved long boxes.

## Main definitions

* `TangleGeneral.Higher.MemberFamily.scaledTurns E g`: the scaled turns of a family with marks.
* `TangleGeneral.Higher.MemberFamily.scaledReadIn`: these in a space which holds them.

## Main results

* `TangleGeneral.Higher.Member.meetTurnValue_movingValue`: the value at a new point of a member.
* `TangleGeneral.Higher.MemberFamily.readingIn_movingMark`: **a centred step reads the family by
  its scaled turns.**
* `TangleGeneral.Higher.MemberFamily.readingIn_eq_scaledReadIn`: so each new value of it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (newPart)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **At a new point of a member with a moving mark the scaled turn is that of its frames**,
scaled by the weights of the mark there. -/
theorem Member.meetTurnValue_movingValue {G₀ : MarkCondition k (n + 1) (Mark k n)}
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (M : Member k n L.unop.len) {J : ∀ i, IntSimplex (K.unop i).len L.unop.len}
    (hI : M.sheet.IsPlaced J) (g : C(ExtSimplex L.unop.len, Mark k n))
    (x : (newMarking (baseMap 0 k (n + 1)) G₀).Point
      (movingValue g (((ofTang 0 k (n + 1)).app K).app L (M.sheet.tangle hI)))) :
    (meetTurnValue G₀).value _ x =
      normalTurn ((g x.1.2).2.2, CapFrames.plane (M.turnFrames x.1.2)) := by
  refine congrArg normalTurn (Prod.ext rfl ?_)
  exact (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)).trans
    (M.capTurnAt_sheet hI (horizontalPointOf (M.sheet.tangle hI) x.1.1 x.1.2 x.2.1))

namespace MemberFamily

variable {S : SSet.{0}} (E : MemberFamily k n S)
  (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k n))

/-- The scaled turns of a member with its mark. -/
def scaledTurns {L : SimplexCategoryᵒᵖ} (z : S.obj L) : C(ExtSimplex L.unop.len, CapTurn k n) :=
  normalTurn.comp
    (((⟨fun w ↦ w.2.2, continuous_snd.snd⟩ : C(Mark k n, Fin (k + (n + 1)) → ℝ)).comp
      (show C(ExtSimplex L.unop.len, Mark k n) from g.app L z)).prodMk
        (CapFrames.plane.comp (E.member z).turnFrames))

/-- They pull back along maps of parameters. -/
theorem scaledTurns_map {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len) :
    E.scaledTurns g (S.map φ z) s =
      E.scaledTurns g z (ExtSimplex.map φ.unop.toOrderHom s) := by
  refine congrArg normalTurn (Prod.ext ?_ ?_)
  · exact congrArg (fun a : C(ExtSimplex L'.unop.len, Mark k n) ↦ (a s).2.2)
      (NatTrans.naturality_apply g φ z)
  · exact congrArg CapFrames.plane (Subtype.ext (ContinuousMap.ext fun t ↦
      congrFun (E.member_map φ z).turn (s, t)))

variable {G₀ : MarkCondition k (n + 1) (Mark k n)}
  {W : Sub (markedTangles (baseMap 0 k (n + 1)) (Mark k n))}
  (h : IsCentredStep (newMarking (baseMap 0 k (n + 1)) G₀) W) {A : Set (CapTurn k n)}
  (hA : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (y : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj K).obj L)
    (x : (newMarking (baseMap 0 k (n + 1)) G₀).Point y), W.Mem y →
      (meetTurnValue G₀).value y x ∈ A)
  {a : Fin (k + (n + 1)) → SimplexCategory} {J : ∀ l i, IntSimplex (a i).len l}
  (hJ : ∀ {l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) i, (J l i).spatial f = J l' i)
  {Y : Diagram (k + (n + 1))} {ρ : Y ⟶ HigherCat.representable.{0} a}
  (hplaced : E.IsPlacedOver J ρ)

/-- **A centred step reads a family with moving marks by its scaled turns**, in each space of
turns which holds those of its class. -/
theorem readingIn_movingMark {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((Y ⋙ tensorRight S).obj K).obj L)
    (hz : ((movingMark (E.toTang hJ hplaced) g).app K).app L z ∈
      (newPart h.mem_of_simplicial K).obj L) (s : ExtSimplex L.unop.len) :
    ((show C(ExtSimplex L.unop.len, A) from
        (h.readingIn (meetTurnValue G₀) hA K).app L ⟨_, hz⟩) s).1 =
      E.scaledTurns g z.2 s :=
  (E.member z.2).meetTurnValue_movingValue (hplaced z.1 z.2)
    (show C(ExtSimplex L.unop.len, Mark k n) from g.app L z.2)
    ⟨(h.centre ⟨_, hz⟩ s, s), h.isPoint_centre ⟨_, hz⟩ s⟩

/-- **The scaled turns in a space which holds those of the class**, when they lie there. -/
def scaledReadIn (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
    E.scaledTurns g u s ∈ A) :
    S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop A where
  app L := ↾fun (u : S.obj L) ↦ show C(ExtSimplex L.unop.len, A) from
    ⟨fun s ↦ ⟨E.scaledTurns g u s, hmem u s⟩,
      Continuous.subtype_mk (map_continuous (E.scaledTurns g u)) (hmem u)⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun u ↦
    ContinuousMap.ext fun s ↦ Subtype.ext (E.scaledTurns_map g φ u s)

include h hA in
/-- The scaled turns of a parameter with a new value lie in the space. -/
theorem scaledTurns_mem {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((Y ⋙ tensorRight S).obj K).obj L)
    (hz : ((movingMark (E.toTang hJ hplaced) g).app K).app L z ∈
      (newPart h.mem_of_simplicial K).obj L) (s : ExtSimplex L.unop.len) :
    E.scaledTurns g z.2 s ∈ A :=
  readingIn_movingMark E g h hA hJ hplaced z hz s ▸ Subtype.prop _

/-- **Each new value of the family is read by its scaled turns** in the space: the hypotheses
on the first cells and on the starts of the long boxes. -/
theorem readingIn_eq_scaledReadIn
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
      E.scaledTurns g u s ∈ A)
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((Y ⋙ tensorRight S).obj K).obj L)
    {y : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj K).obj L}
    (hy : y = ((movingMark (E.toTang hJ hplaced) g).app K).app L z)
    (hz : y ∈ (newPart h.mem_of_simplicial K).obj L) :
    (h.readingIn (meetTurnValue G₀) hA K).app L ⟨y, hz⟩ = (E.scaledReadIn g hmem).app L z.2 := by
  subst hy
  exact ContinuousMap.ext fun s ↦ Subtype.ext (readingIn_movingMark E g h hA hJ hplaced z hz s)

end MemberFamily

end TangleGeneral.Higher

end
