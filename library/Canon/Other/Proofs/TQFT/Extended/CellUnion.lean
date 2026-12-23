import Canon.Other.Proofs.TQFT.Extended.Bicategory
import Canon.Other.Proofs.TQFT.Extended.BordismUnion

/-!
# Disjoint unions of 2-bordisms and of 2-morphisms

Two surfaces are placed side by side by the tags of points. Unions of equivalent surfaces are
equivalent, so disjoint union is defined on 2-morphisms.

## Main definitions

* `TwoBordism.disjUnion`, `TwoCell.disjUnion`: disjoint unions.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

namespace BordismPoints

/-- The double cylinder on a disjoint union is the union of the double cylinders. -/
theorem sheet_disjUnion (X Y : BordismPoints ε) :
    (X.disjUnion Y).sheet = pointTags.prodId.prodId.union X.sheet Y.sheet := by
  rw [sheet, sheet, sheet, disjUnion, Tagging.cylinder_union, Tagging.cylinder_union]

end BordismPoints

namespace MooreBordism

/-- The cylinder on a disjoint union is the union of the cylinders. -/
theorem cylinder_disjUnion (M : MooreBordism X Y) (N : MooreBordism X' Y') :
    (M.disjUnion N).toSubmanifold.cylinder =
      pointTags.prodId.prodId.union M.toSubmanifold.cylinder N.toSubmanifold.cylinder :=
  pointTags.prodId.cylinder_union _ _

end MooreBordism

namespace TwoBordism

variable {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

/-- The disjoint union of two 2-bordisms. -/
def disjUnion (S : TwoBordism M N) (T : TwoBordism M' N') :
    TwoBordism (M.disjUnion M') (N.disjUnion N') where
  toSubmanifold := pointTags.prodId.prodId.union S.toSubmanifold T.toSubmanifold
  isCompact_inter K hK := pointTags.prodId.prodId.isCompact_union_inter (S.isCompact_inter K hK)
    (T.isCompact_inter K hK)
  exists_bottom := by
    obtain ⟨a, ha⟩ := S.exists_bottom
    obtain ⟨a', ha'⟩ := T.exists_bottom
    refine ⟨min a a', ?_⟩
    rw [MooreBordism.cylinder_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union ha ha').mono fun q hq =>
      ⟨⟨(mem_Iio.1 hq.1).trans_le (min_le_left _ _), trivial⟩,
        ⟨(mem_Iio.1 hq.1).trans_le (min_le_right _ _), trivial⟩⟩
  exists_top := by
    obtain ⟨b, hb⟩ := S.exists_top
    obtain ⟨b', hb'⟩ := T.exists_top
    refine ⟨max b b', ?_⟩
    rw [MooreBordism.cylinder_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union hb hb').mono fun q hq =>
      ⟨⟨(le_max_left b b').trans_lt (mem_Ioi.1 hq.1), trivial⟩,
        ⟨(le_max_right b b').trans_lt (mem_Ioi.1 hq.1), trivial⟩⟩
  exists_left := by
    obtain ⟨δ, hδ, h⟩ := S.exists_left
    obtain ⟨δ', hδ', h'⟩ := T.exists_left
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    rw [BordismPoints.sheet_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union h h').mono fun q hq =>
      ⟨⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_left _ _), trivial⟩,
        ⟨trivial, (mem_Iio.1 hq.2.1).trans_le (min_le_right _ _), trivial⟩⟩
  exists_right := by
    obtain ⟨R, h⟩ := S.exists_right
    obtain ⟨R', h'⟩ := T.exists_right
    refine ⟨max R R', ?_⟩
    rw [BordismPoints.sheet_disjUnion]
    exact (pointTags.prodId.prodId.agreeOn_union h h').mono fun q hq =>
      ⟨⟨trivial, (le_max_left R R').trans_lt (mem_Ioi.1 hq.2.1), trivial⟩,
        ⟨trivial, (le_max_right R R').trans_lt (mem_Ioi.1 hq.2.1), trivial⟩⟩

/-- Disjoint unions of equivalent 2-bordisms are equivalent. -/
theorem IsEquivalent.disjUnion {S S' : TwoBordism M N} {T T' : TwoBordism M' N'}
    (hS : IsEquivalent S S') (hT : IsEquivalent T T') :
    IsEquivalent (S.disjUnion T) (S'.disjUnion T') := by
  obtain ⟨R, hS⟩ := hS
  obtain ⟨R', hT⟩ := hT
  exact ⟨max R R', Tagging.isDiffeomorphicRel_union (fun q hq => ⟨hq, hq⟩)
    (hS.mono (exterior_anti (le_max_left _ _))) (hT.mono (exterior_anti (le_max_right _ _)))⟩

end TwoBordism

namespace TwoCell

variable {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

/-- The disjoint union of 2-morphisms: the class of the disjoint union of representatives. It is
the action on 2-morphisms of `BordismPoints.tensorFunctor`. -/
def disjUnion (x : M ⟶ N) (y : M' ⟶ N') : M.disjUnion M' ⟶ N.disjUnion N' :=
  Quotient.liftOn₂ x y (fun S T => TwoCell.mk (S.disjUnion T)) fun _ _ _ _ hS hT =>
    TwoCell.mk_eq_mk_iff.2 (TwoBordism.IsEquivalent.disjUnion hS hT)

end TwoCell

end Canon
