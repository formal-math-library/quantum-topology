import Canon.Other.Proofs.TQFT.Extended.GraphCell
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Structure cells of disjoint union

The arcs over a bijection form an adjoint equivalence whose cells are graph cells. The bijections
which rebracket, exchange and drop the empty summand give the associator, unitors and braiding of
disjoint union. Pentagonator, unit cells, hexagonators and syllepsis are the graph cells between
composites of these with the same map of points.

## Main definitions

* `BordismPoints.arcsEquivalence e`: the equivalence of the arcs over a bijection.
* `BordismPoints.associatorArcs`, `leftUnitorArcs`, `rightUnitorArcs`, `braidingArcs`: the
  structure 1-morphisms of disjoint union.
* `BordismPoints.endMap_pentagon`, `endMap_middleUnit`, `endMap_leftUnit`, `endMap_rightUnit`,
  `endMap_hexagonForward`, `endMap_hexagonReverse`, `endMap_syllepsis`: the sides of the seven
  coherence cells have the same maps of ends.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

open MooreBordism SignedSubmanifold TwoCell

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' Z : BordismPoints ε}

namespace BordismPoints

/-- The arcs over a bijection as a 1-morphism. -/
abbrev arcsHom (e : X.DiffeoRep X') : X ⟶ X' := MooreBordism.arcs e

/-- The comparisons of the arcs over a bijection and its inverse with the identities satisfy the
first triangle identity. -/
theorem leftZigzagIso_arcs (e : X.DiffeoRep X')
    (h : EqOn (endMap (𝟙 X)) (endMap (arcsHom e ≫ arcsHom e.symm)) X.toSubmanifold.carrier)
    (h' : EqOn (endMap (arcsHom e.symm ≫ arcsHom e)) (endMap (𝟙 X')) X'.toSubmanifold.carrier) :
    leftZigzagIso (graphIso h) (graphIso h') = λ_ (arcsHom e) ≪≫ (ρ_ (arcsHom e)).symm := by
  ext1
  simp only [leftZigzagIso, bicategoricalIsoComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerRight_iso]
  exact eq_of_isGraphCell _ _

/-- The adjoint equivalence of the arcs over a bijection and over its inverse. -/
@[reducible] def arcsEquivalence (e : X.DiffeoRep X') : X ≌ X' where
  hom := MooreBordism.arcs e
  inv := MooreBordism.arcs e.symm
  unit := graphIso fun _ hu => (e.left_inv hu).symm
  counit := graphIso fun _ hu => e.right_inv hu
  left_triangle := leftZigzagIso_arcs e _ _

/-- The unit of the equivalence of arcs is a graph cell. -/
instance isGraphCell_arcsEquivalence_unit (e : X.DiffeoRep X') :
    IsGraphCell (arcsEquivalence e).unit.hom :=
  isGraphCell_graphIso (K := 𝟙 X) (K' := arcsHom e ≫ arcsHom e.symm)
    fun _ hu => (e.left_inv hu).symm

/-- The counit of the equivalence of arcs is a graph cell. -/
instance isGraphCell_arcsEquivalence_counit (e : X.DiffeoRep X') :
    IsGraphCell (arcsEquivalence e).counit.hom :=
  isGraphCell_graphIso (K := arcsHom e.symm ≫ arcsHom e) (K' := 𝟙 X') fun _ hu => e.right_inv hu

/-- The associator of disjoint union. -/
abbrev associatorArcs (a b c : BordismPoints ε) :
    (a.disjUnion b).disjUnion c ≌ a.disjUnion (b.disjUnion c) :=
  arcsEquivalence (DiffeoRep.associator a b c)

/-- The left unitor of disjoint union. -/
abbrev leftUnitorArcs (a : BordismPoints ε) : BordismPoints.empty.disjUnion a ≌ a :=
  arcsEquivalence (DiffeoRep.leftUnitor a)

/-- The right unitor of disjoint union, which adds the empty summand. -/
abbrev rightUnitorArcs (a : BordismPoints ε) : a ≌ a.disjUnion BordismPoints.empty :=
  arcsEquivalence (DiffeoRep.rightUnitor a).symm

/-- The braiding of disjoint union. -/
abbrev braidingArcs (a b : BordismPoints ε) : a.disjUnion b ⟶ b.disjUnion a :=
  MooreBordism.arcs (DiffeoRep.braiding a b)

/-- The map of ends of the arcs over a bijection. -/
theorem endMap_arcsHom (e : X.DiffeoRep X') : endMap (arcsHom e) = e.toFun := rfl

variable (a b c d : BordismPoints ε)

/-- The two rebracketings of four summands from left to right have one map of ends. -/
theorem endMap_pentagon : EqOn
    (endMap (sumHom (associatorArcs a b c).hom (𝟙 d) ≫
      (associatorArcs a (b.disjUnion c) d).hom ≫ sumHom (𝟙 a) (associatorArcs b c d).hom))
    (endMap ((associatorArcs (a.disjUnion b) c d).hom ≫
      (associatorArcs a b (c.disjUnion d)).hom))
    (((a.disjUnion b).disjUnion c).disjUnion d).toSubmanifold.carrier := by
  rintro u (⟨v, ⟨w, ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩) <;>
    simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom,
      Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
      Tagging.unionMap_right]

/-- Inserting and dropping an empty middle summand changes no point. -/
theorem endMap_middleUnit : EqOn
    (endMap (sumHom (rightUnitorArcs a).hom (𝟙 b) ≫
      (associatorArcs a BordismPoints.empty b).hom ≫ sumHom (𝟙 a) (leftUnitorArcs b).hom))
    (endMap (𝟙 (a.disjUnion b))) (a.disjUnion b).toSubmanifold.carrier := by
  rintro u (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;>
    simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom,
      Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
      Tagging.unionMap_right]

/-- The two ways of dropping an empty first summand of three agree on points. -/
theorem endMap_leftUnit : EqOn (endMap (sumHom (leftUnitorArcs a).hom (𝟙 b)))
    (endMap ((associatorArcs BordismPoints.empty a b).hom ≫
      (leftUnitorArcs (a.disjUnion b)).hom))
    ((BordismPoints.empty.disjUnion a).disjUnion b).toSubmanifold.carrier := by
  rintro u (⟨v, ⟨x, hx, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩)
  · exact hx.elim
  all_goals simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom,
    Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
    Tagging.unionMap_right]

/-- The two ways of adding an empty last summand to two agree on points. -/
theorem endMap_rightUnit : EqOn (endMap (sumHom (𝟙 a) (rightUnitorArcs b).hom))
    (endMap ((rightUnitorArcs (a.disjUnion b)).hom ≫
      (associatorArcs a b BordismPoints.empty).hom))
    (a.disjUnion b).toSubmanifold.carrier := by
  rintro u (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;>
    simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom,
      Tagging.assocMap, Tagging.desc_left, Tagging.desc_right, Tagging.unionMap_left,
      Tagging.unionMap_right]

/-- The two ways of moving one summand past two agree on points. -/
theorem endMap_hexagonForward : EqOn
    (endMap ((associatorArcs a b c).hom ≫ braidingArcs a (b.disjUnion c) ≫
      (associatorArcs b c a).hom))
    (endMap (sumHom (braidingArcs a b) (𝟙 c) ≫ (associatorArcs b a c).hom ≫
      sumHom (𝟙 b) (braidingArcs a c)))
    ((a.disjUnion b).disjUnion c).toSubmanifold.carrier := by
  rintro u (⟨v, ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩ | ⟨x, -, rfl⟩) <;>
    simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom,
      Tagging.assocMap, Tagging.braidMap, Tagging.desc_left, Tagging.desc_right,
      Tagging.unionMap_left, Tagging.unionMap_right]

/-- The two ways of moving two summands past one agree on points. -/
theorem endMap_hexagonReverse : EqOn
    (endMap ((associatorArcs a b c).inv ≫ braidingArcs (a.disjUnion b) c ≫
      (associatorArcs c a b).inv))
    (endMap (sumHom (𝟙 a) (braidingArcs b c) ≫ (associatorArcs a c b).inv ≫
      sumHom (braidingArcs a c) (𝟙 b)))
    (a.disjUnion (b.disjUnion c)).toSubmanifold.carrier := by
  rintro u (⟨x, -, rfl⟩ | ⟨v, ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩, rfl⟩) <;>
    simp [endMap_comp, endMap_disjUnion, endMap_id, endMap_arcsHom,
      Tagging.assocInvMap, Tagging.braidMap, Tagging.desc_left, Tagging.desc_right,
      Tagging.unionMap_left, Tagging.unionMap_right]

/-- Exchanging two summands twice changes no point. -/
theorem endMap_syllepsis : EqOn (endMap (𝟙 (a.disjUnion b)))
    (endMap (braidingArcs a b ≫ braidingArcs b a)) (a.disjUnion b).toSubmanifold.carrier :=
  fun _ hu => (pointTags.leftInvOn_braidMap _ _ hu).symm

end BordismPoints

end Canon
