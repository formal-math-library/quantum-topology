import Canon.TangleGeneral.Glued.Proofs.PathConfigurations

/-!
# The paths of homotopies of members

A homotopy of members with parameters gives paths in the maps out of the members to the families
of maps out of their receiver.  These paths restrict as the homotopies do, in the members and in
the parameters, and their ends are restriction along the ends.

## Main definitions

* `TangleGeneral.memberPaths H Z`: the paths.

## Main results

* `TangleGeneral.memberPaths_restrict`: **homotopies with common restrictions give common paths.**
* `TangleGeneral.memberPaths_ev_zero`, `TangleGeneral.memberPaths_ev_one`: the ends.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat (pathSpace)
open Canon (mapSpace)
open TangleGeneral.Local (tensorMapIso)

noncomputable section

namespace TangleGeneral

variable {J : Type} [SmallCategory J] {A B A' R : J ⥤ SSet.{0}} {T S : SSet.{0}}

/-- **The paths of a homotopy of members**, on maps out of their receiver. -/
def memberPaths (H : (A ⋙ tensorRight T) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
    (Z : J ⥤ SSet.{0}) : mapSpace R Z ⟶ (ihom T).obj (pathSpace (mapSpace A Z)) :=
  Glued.pathsOfHomotopy T (Canon.mapSpace.precompHomotopy H Z ≫ (tensorMapIso A Z T).hom)

/-- Paths of homotopies move along maps of values. -/
theorem pathsOfHomotopy_map {X M M' : SSet.{0}} (H : X ⊗ Δ[1] ⟶ (ihom T).obj M) (φ : M ⟶ M') :
    Glued.pathsOfHomotopy T H ≫ (ihom T).map ((ihom Δ[1]).map φ) =
      Glued.pathsOfHomotopy T (H ≫ (ihom T).map φ) := by
  rw [Glued.pathsOfHomotopy, ← curry_natural_right, ← curry_natural_right, Category.assoc,
    ← uncurry_natural_right]
  rfl

/-- Paths of homotopies pull back along maps of parameters. -/
theorem pathsOfHomotopy_pre {X M : SSet.{0}} (f : S ⟶ T) (H : X ⊗ Δ[1] ⟶ (ihom T).obj M) :
    Glued.pathsOfHomotopy T H ≫ (pre f).app (pathSpace M) =
      Glued.pathsOfHomotopy S (H ≫ (pre f).app M) := by
  refine uncurry_injective (uncurry_injective ?_)
  simp only [Glued.pathsOfHomotopy, uncurry_pre_app, uncurry_curry]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry H) ?_
  ext1
  · simp
  · ext1 <;> simp

/-- A restricted homotopy gives the restricted homotopy of maps. -/
theorem precompHomotopy_precomp {X X' Y : J ⥤ SSet.{0}} (u : X ⟶ X')
    (H : X' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y) (Z : J ⥤ SSet.{0}) :
    Canon.mapSpace.precompHomotopy H Z ≫ mapSpace.precomp u Z =
      Canon.mapSpace.precompHomotopy (Functor.whiskerRight u (tensorRight Δ[1]) ≫ H) Z :=
  rfl

variable (f : S ⟶ T) (H : (A ⋙ tensorRight T) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
  (H' : (B ⋙ tensorRight S) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R) (Z : J ⥤ SSet.{0})

/-- **Homotopies with common restrictions give common paths.** -/
theorem memberPaths_restrict (r : A' ⟶ B) (t : A' ⟶ A)
    (h : Functor.whiskerRight (Functor.whiskerRight r (tensorRight S)) (tensorRight Δ[1]) ≫ H' =
      Functor.whiskerRight (Functor.whiskerRight t (tensorRight S) ≫
        Functor.whiskerLeft A ((tensoringRight SSet.{0}).map f)) (tensorRight Δ[1]) ≫ H) :
    memberPaths H' Z ≫ (ihom S).map ((ihom Δ[1]).map (mapSpace.precomp r Z)) =
      memberPaths H Z ≫ (pre f).app _ ≫ (ihom S).map ((ihom Δ[1]).map (mapSpace.precomp t Z)) := by
  rw [memberPaths, memberPaths, pathsOfHomotopy_map, ← Category.assoc, pathsOfHomotopy_pre,
    pathsOfHomotopy_map]
  refine congrArg (Glued.pathsOfHomotopy S) ?_
  simp only [Category.assoc, ← Local.precomp_tensorMapIso]
  rw [← Local.precomp_tensor_tensorMapIso_assoc,
    ← Category.assoc (Canon.mapSpace.precompHomotopy H' Z), precompHomotopy_precomp, h,
    ← Local.precomp_tensorMapIso, ← Category.assoc, ← Category.assoc (_ ≫ _), Category.assoc _
      (mapSpace.precomp (Functor.whiskerLeft A _) Z), ← Canon.mapSpace.precomp_comp,
    precompHomotopy_precomp]

/-- The starts of the paths are restriction along the start of the homotopy. -/
theorem memberPaths_ev_zero {straight : A ⋙ tensorRight T ⟶ R}
    (h₀ : ∀ j, SSet.ι₀ ≫ H.app j = straight.app j) :
    memberPaths H Z ≫ (ihom T).map (pathSpace.ev _ 0) =
      mapSpace.precomp straight Z ≫ (tensorMapIso A Z T).hom := by
  rw [memberPaths, Glued.pathsOfHomotopy_ev, ← Category.assoc]
  exact congrArg (· ≫ _) (Canon.mapSpace.ι₀_precompHomotopy h₀ Z)

/-- The ends of the paths are restriction along the end of the homotopy. -/
theorem memberPaths_ev_one {att : A ⋙ tensorRight T ⟶ R}
    (h₁ : ∀ j, SSet.ι₁ ≫ H.app j = att.app j) :
    memberPaths H Z ≫ (ihom T).map (pathSpace.ev _ 1) =
      mapSpace.precomp att Z ≫ (tensorMapIso A Z T).hom := by
  rw [memberPaths, Glued.pathsOfHomotopy_ev, ← Category.assoc]
  exact congrArg (· ≫ _) (Canon.mapSpace.ι₁_precompHomotopy h₁ Z)

end TangleGeneral

end
