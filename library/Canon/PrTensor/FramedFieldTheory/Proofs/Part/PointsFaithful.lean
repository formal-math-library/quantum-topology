/-
Faithful functors of homotopy categories of first directions.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedHoms

/-!
# Functors of homotopy categories along parts and changes of objects

A map which is levelwise an inclusion of path components gives a faithful functor of homotopy
categories, and a change of objects gives one that is bijective on morphisms.

* `BraidedDualizability.FramedPart.faithful_map_of_componentInclusion`.
* `BraidedDualizability.FramedPart.bijective_map_repointedι`.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

/-- The functor of a map which is levelwise an inclusion of path components is faithful. -/
theorem faithful_map_of_componentInclusion {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {hZ' : IsSegalSpace Z'} {φ : Z ⟶ Z'} (hφ : ∀ l, IsComponentInclusion (φ.app l)) :
    (HoPoint.map (hZ := hZ) (hZ' := hZ') φ).Faithful where
  map_injective {x y} _ _ h := by
    have := kanComplex_mapSpace hZ'.1 ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x.point)
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y.point)
    exact injective_mapπ₀_of_componentInclusion
      (isComponentInclusion_mapSpace_map hφ x.point y.point) h

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace n}

/-- A change of objects is bijective on the path components of the spaces of arrows of the first
direction. -/
theorem bijective_mapπ₀_repointedι {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K))
    (x y : ((((repointed A g).obj j).slice 0 (zeroIndex (n + 1))) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map
      (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 1))).op ((repointedι A g).app j))
      x y)) := by
  have key : ∀ (F : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory))
      (_ : F = CategoryTheory.Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n)
      (x y : ((F.op ⋙ (repointed A g).obj j) _⦋0⦌) _⦋0⦌),
      Function.Bijective (SSet.mapπ₀
        (mapSpace.map (Functor.whiskerLeft F.op ((repointedι A g).app j)) x y)) := by
    rintro _ rfl x y
    obtain ⟨x, rfl⟩ := objZero_surjective ((repointed A g).obj j) x
    obtain ⟨y, rfl⟩ := objZero_surjective ((repointed A g).obj j) y
    exact (isWeakEquivalence_mapSpace_map_of_homSpaceMap ((repointedι A g).app j) x y
      (isWeakEquivalence_homSpaceMap_repointedι hA x y _)).bijective_mapπ₀
  exact key _ sliceFunctor_zero_zeroIndex x y

/-- The functor of a change of objects is bijective on morphisms. -/
theorem bijective_map_repointedι {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K))
    {hZ : IsSegalSpace (((repointed A g).obj j).slice 0 (zeroIndex (n + 1)))}
    {hZ' : IsSegalSpace ((A.obj j).slice 0 (zeroIndex (n + 1)))} (p q : HoPoint hZ) :
    Function.Bijective (fun f : p ⟶ q => (HoPoint.map (hZ' := hZ')
      (Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 1))).op ((repointedι A g).app j))).map
        f) :=
  bijective_mapπ₀_repointedι hA p.point q.point

end BraidedDualizability.FramedPart

end
