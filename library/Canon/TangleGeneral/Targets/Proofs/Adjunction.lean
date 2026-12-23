import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Coherent transformations along an adjunction of indices

For functors of indices `L ⊣ R`, coherent transformations out of a diagram read along `R` are,
up to homotopy equivalence, the coherent transformations out of the diagram into the target read
along `L`.

## Main definitions

* `TangleGeneral.transpose adj F G`: the comparison map.

## Main results

* `TangleGeneral.isWeakEquivalence_transpose`: it is a weak equivalence.
* `TangleGeneral.precomp_transpose`: it commutes with restriction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace TangleGeneral

variable {D E : Type} [SmallCategory D] [SmallCategory E] {L : E ⥤ D} {R : D ⥤ E}

/-- Coherent transformations out of a diagram read along the right adjoint, as transformations
into the target read along the left adjoint: restrict along the left adjoint and precompose with
the unit. -/
def transpose (adj : L ⊣ R) (F : E ⥤ SSet.{u}) (G : D ⥤ SSet.{u}) :
    coherentNat (R ⋙ F) G ⟶ coherentNat F (L ⋙ G) :=
  coherentNat.reindex L (R ⋙ F) G ≫
    coherentNat.precomp (Functor.whiskerRight adj.unit F) (L ⋙ G)

/-- The transpose commutes with restriction of sources. -/
theorem precomp_transpose (adj : L ⊣ R) {F F' : E ⥤ SSet.{u}} (α : F' ⟶ F)
    (G : D ⥤ SSet.{u}) :
    coherentNat.precomp (Functor.whiskerLeft R α) G ≫ transpose adj F' G =
      transpose adj F G ≫ coherentNat.precomp α (L ⋙ G) := by
  unfold transpose
  rw [← Category.assoc, coherentNat.precomp_reindex, Category.assoc, Category.assoc,
    ← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
  congr 2
  ext e : 2
  exact α.naturality (adj.unit.app e)

/-- The transpose is a homotopy equivalence, in particular a weak equivalence. -/
theorem isWeakEquivalence_transpose (adj : L ⊣ R) (F : E ⥤ SSet.{u}) (G : D ⥤ SSet.{u}) :
    IsWeakEquivalence (transpose adj F G) := by
  let back : coherentNat F (L ⋙ G) ⟶ coherentNat (R ⋙ F) G :=
    coherentNat.reindex R F (L ⋙ G) ≫
      coherentNat.postcomp (R ⋙ F) (Functor.whiskerRight adj.counit G)
  refine isWeakEquivalence_of_homotopyInverse _ back ?_ ?_
  · have h := HomotopyClass.mk_comp_congr_left
      (Bridge.homotopyClass_reindex adj.counit (R ⋙ F) G)
      (coherentNat.precomp
        (Functor.whiskerLeft R (Functor.whiskerRight adj.unit F)) G)
    refine Eq.trans ?_ (h.trans ?_)
    · have e₁ := coherentNat.precomp_reindex R (Functor.whiskerRight adj.unit F) (L ⋙ G)
      have e₂ := coherentNat.precomp_postcomp
        (Functor.whiskerLeft R (Functor.whiskerRight adj.unit F))
        (Functor.whiskerRight adj.counit G)
      refine congrArg HomotopyClass.mk ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (coherentNat.reindex L (R ⋙ F) G ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coherentNat.postcomp (R ⋙ F) (Functor.whiskerRight adj.counit G)) e₁).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₂.symm))))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
    · have e : Functor.whiskerLeft R (Functor.whiskerRight adj.unit F) ≫
          Functor.whiskerRight adj.counit (R ⋙ F) = 𝟙 (R ⋙ F) := by
        ext d : 2
        exact ((F.map_comp _ _).symm.trans
          ((congrArg F.map (adj.right_triangle_components d)).trans (F.map_id _)))
      refine congrArg HomotopyClass.mk ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((coherentNat.precomp_comp _ _ _).symm.trans
          ((congrArg (coherentNat.precomp · G) e).trans
            (coherentNat.precomp_id (R ⋙ F) G)))).trans ?_)
      exact Category.comp_id _
  · have h := HomotopyClass.mk_comp_congr_left
      (Bridge.homotopyClass_reindex adj.unit F (L ⋙ G))
      (coherentNat.postcomp F (Functor.whiskerLeft L (Functor.whiskerRight adj.counit G)))
    refine Eq.trans ?_ (h.symm.trans ?_)
    · have e₁ := coherentNat.postcomp_reindex L (R ⋙ F) (Functor.whiskerRight adj.counit G)
      have e₂ := coherentNat.precomp_postcomp (Functor.whiskerRight adj.unit F)
        (Functor.whiskerLeft L (Functor.whiskerRight adj.counit G))
      refine congrArg HomotopyClass.mk ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (coherentNat.reindex R F (L ⋙ G) ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coherentNat.precomp (Functor.whiskerRight adj.unit F) (L ⋙ G)) e₁).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₂))))).trans ?_
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rfl
    · have e : Functor.whiskerRight adj.unit (L ⋙ G) ≫
          Functor.whiskerLeft L (Functor.whiskerRight adj.counit G) = 𝟙 (L ⋙ G) := by
        ext d : 2
        exact ((G.map_comp _ _).symm.trans
          ((congrArg G.map (adj.left_triangle_components d)).trans (G.map_id _)))
      refine congrArg HomotopyClass.mk ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        ((coherentNat.postcomp_comp F _ _).symm.trans
          ((congrArg (coherentNat.postcomp F ·) e).trans
            (coherentNat.postcomp_id F (L ⋙ G))))).trans ?_)
      exact Category.comp_id _

end TangleGeneral
