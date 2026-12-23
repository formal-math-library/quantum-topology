/-
Tests of the isomorphism between the homology of an aspherical space and of its group.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology.Sanity
import Canon.Lemmas.TwistedAlexander.ContractibleCover
import Canon.Published3.TwistedHomology.Aspherical

/-!
# Homology of aspherical spaces, tested

* The isomorphism is canonical: every map from the bar resolution to the singular chains of the
  universal cover that preserves the augmentations induces it.
* The circle, its products with contractible spaces, and the tori are aspherical.  The homology of
  the fundamental group of the circle, the infinite cyclic group, vanishes above degree one.
* The sphere of dimension two has no contractible covering space.
-/

noncomputable section

namespace Published3.AsphericalSanity

universe u

open CategoryTheory AlgebraicTopology Published3.TwistedHomology

open Classical in
/-- **The isomorphism is canonical.**  It is induced by every map of complexes of representations
from the bar resolution of the group to the singular chains of the universal cover that preserves
the augmentations. -/
theorem asphericalHomologyIso_hom_eq {k X E : Type u} [CommRing k] [TopologicalSpace X]
    [TopologicalSpace E] [ContractibleSpace E] {p : E → X} (cov : IsCoveringMap p) {e₀ : E} {x₀ : X}
    (he : p e₀ = x₀) (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ)
    (f : Rep.barComplex k (FundamentalGroup X x₀) ⟶ universalCoverChains k X x₀)
    (hf : f.f 0 ≫ universalCoverAugmentation k x₀ =
      (Rep.barResolution k (FundamentalGroup X x₀)).π.f 0) :
    (asphericalHomologyIso cov he A n).hom = HomologicalComplex.homologyMap
      ((groupHomology.inhomogeneousChainsIso A).hom ≫
        (((Rep.coinvariantsTensor k (FundamentalGroup X x₀)).obj A).mapHomologicalComplex _).map f)
      n :=
  groupHomologyIso_hom_eq A n (universalCoverResolution cov he k) f hf

/-- **The circle.**  The line covers the circle. -/
def circleIso {k : Type} [CommRing k] (A : Rep.{0} k (FundamentalGroup Circle 1)) (n : ℕ) :
    groupHomology A n ≅ localCoefficientHomology k Circle 1 A n :=
  asphericalHomologyIso Circle.isCoveringMap_exp Circle.exp_zero A n

/-- **The group of the circle.**  The homology of the infinite cyclic group vanishes in the degrees
`n ≥ 2`, for all coefficients. -/
theorem subsingleton_groupHomology_circle {k : Type} [CommRing k]
    (A : Rep.{0} k (FundamentalGroup Circle 1)) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (groupHomology A n) :=
  haveI := subsingleton_localCoefficientHomology_circle_of_two_le 1 A n hn
  (circleIso A n).toLinearEquiv.toEquiv.subsingleton

/-- **The solid torus.**  For a contractible space `D`, as the disc, the space `ℝ × D` covers
`S¹ × D`. -/
def circleProdIso {k D : Type} [CommRing k] [TopologicalSpace D] [ContractibleSpace D] (v : D)
    (A : Rep.{0} k (FundamentalGroup (Circle × D) (1, v))) (n : ℕ) :
    groupHomology A n ≅ localCoefficientHomology k (Circle × D) (1, v) A n :=
  haveI := ContractibleSpace.prod ℝ D
  asphericalHomologyIso (Circle.isCoveringMap_exp.prodMap (IsCoveringMap.id (X := D)))
    (e₀ := ((0, v) : ℝ × D)) (x₀ := (1, v)) (Prod.ext Circle.exp_zero rfl) A n

/-- **The torus.**  The plane covers the torus. -/
def torusIso {k : Type} [CommRing k] (A : Rep.{0} k (FundamentalGroup (Circle × Circle) (1, 1)))
    (n : ℕ) : groupHomology A n ≅ localCoefficientHomology k (Circle × Circle) (1, 1) A n :=
  haveI := ContractibleSpace.prod ℝ ℝ
  asphericalHomologyIso (Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp)
    (e₀ := ((0, 0) : ℝ × ℝ)) (x₀ := (1, 1)) (Prod.ext Circle.exp_zero Circle.exp_zero) A n

/-- **The sphere is not aspherical.**  The two-dimensional sphere has no contractible covering
space. -/
theorem not_contractibleSpace_of_isCoveringMap_sphere {E : Type} [TopologicalSpace E]
    {p : E → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (cov : IsCoveringMap p) :
    ¬ ContractibleSpace E := fun _ =>
  not_nonempty_groupHomology_iso_localCoefficientHomology_sphere_two (p (Classical.arbitrary E))
    ⟨asphericalHomologyIso cov rfl _ 2⟩

end Published3.AsphericalSanity

end
