import Canon.AlgebraicGeometry.IndCoh.QuasiSmooth

universe u

open CategoryTheory Limits Simplicial

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.QuasiSmooth

/-- The square `N(P(Fin 2)) ⟶ N(C)` of a functor `P(Fin 2) ⥤ C`, for a category `C` whose
morphisms live one universe below its objects (as for `Over (Spec k)`), where `nerveMap` does not
apply. -/
def cubeOfFunctor {C : Type (u + 1)} [Category.{u} C] (F : ULift.{u + 1} (Finset (Fin 2)) ⥤ C) :
    SSet.cube.{u + 1} 2 ⟶ nerve C where
  app _ := ↾fun X ↦ (F.mapComposableArrows _).obj X

/-- The inclusion `U ⊆ V` of subsets of `Fin 2` as a morphism of the cube. -/
def sub {U V : Finset (Fin 2)} (h : U ⊆ V) : (⟨U⟩ : ULift.{u + 1} (Finset (Fin 2))) ⟶ ⟨V⟩ :=
  homOfLE h

/-- The missing theorem, stated: every pullback square of `C` is a cartesian square of
`N(C)`. With it, the classical `DerivedGeometry` on `Over (Spec k)` and then a global complete
intersection (through `nonempty_derivedZeroLocus`) are within reach. -/
def PullbackIsCartesian (C : Type (u + 1)) [Category.{u} C] : Prop :=
  ∀ F : ULift.{u + 1} (Finset (Fin 2)) ⥤ C,
    IsPullback (F.map (sub (Finset.empty_subset {0}))) (F.map (sub (Finset.empty_subset {1})))
      (F.map (sub (Finset.subset_univ {0}))) (F.map (sub (Finset.subset_univ {1}))) →
    SSet.IsCartesianCube (cubeOfFunctor F)

end RT.Witnesses.AlgebraicGeometry.IndCoh.QuasiSmooth
