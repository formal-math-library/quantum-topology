/-
Tests of the isomorphism between the homology of a space and of its group in low degrees.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology.Sanity
import Canon.Published3.TwistedHomology.Aspherical
import Canon.Published3.TwistedHomology.LowDegree

/-!
# Homology in low degrees, tested

* The isomorphism is canonical: its inverse is induced by every map from the singular chains of the
  universal cover to the bar resolution that preserves the augmentations, and there is such a map.
* For a space with a contractible covering space it is the isomorphism of
  `Published3.asphericalHomologyIso`, which is defined in all degrees.
* For the sphere of dimension two there is no isomorphism in degree two.
-/

noncomputable section

namespace Published3.LowDegreeSanity

universe u

open CategoryTheory AlgebraicTopology Published3.TwistedHomology

open Classical in
/-- **The isomorphism is canonical.**  Its inverse is induced by every map of complexes of
representations from the singular chains of the universal cover to the bar resolution of the group
that preserves the augmentations. -/
theorem lowDegreeHomologyIso_inv_eq {k X : Type u} [CommRing k] [TopologicalSpace X] {x₀ : X}
    (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) (hn : n ≤ 1)
    (g : universalCoverChains k X x₀ ⟶ (Rep.barResolution k (FundamentalGroup X x₀)).complex)
    (hg : g.f 0 ≫ (Rep.barResolution k (FundamentalGroup X x₀)).π.f 0 =
      universalCoverAugmentation k x₀) :
    (lowDegreeHomologyIso A n hn).inv = HomologicalComplex.homologyMap
      ((((Rep.coinvariantsTensor k (FundamentalGroup X x₀)).obj A).mapHomologicalComplex _).map g ≫
        (groupHomology.inhomogeneousChainsIso A).inv) n :=
  (groupHomologyIsoUniversalCoverHomology_inv A n hn).symm.trans
    (isoOfLowExact_inv_eq A _ _ _ _ _ n hn g hg)

/-- There is a map from the singular chains of the universal cover to the bar resolution of the
group that preserves the augmentations. -/
theorem exists_map_barResolution (k : Type u) {X : Type u} [CommRing k] [TopologicalSpace X]
    (x₀ : X) :
    ∃ g : universalCoverChains k X x₀ ⟶ (Rep.barResolution k (FundamentalGroup X x₀)).complex,
      g.f 0 ≫ (Rep.barResolution k (FundamentalGroup X x₀)).π.f 0 =
        universalCoverAugmentation k x₀ :=
  ⟨toBarResolution k x₀, toBarResolution_f_zero_comp⟩

/-- **Aspherical spaces.**  For a space with a contractible covering space the isomorphism is the
one that is defined in all degrees. -/
theorem lowDegreeHomologyIso_eq {k X E : Type u} [CommRing k] [TopologicalSpace X]
    [TopologicalSpace E] [ContractibleSpace E] {p : E → X} (cov : IsCoveringMap p) {e₀ : E} {x₀ : X}
    (he : p e₀ = x₀) (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) (hn : n ≤ 1) :
    lowDegreeHomologyIso A n hn = asphericalHomologyIso cov he A n := by
  classical
  obtain ⟨g, hg⟩ := exists_map_barResolution k x₀
  exact Iso.ext_inv ((lowDegreeHomologyIso_inv_eq A n hn g hg).trans
    (groupHomologyIso_inv_eq A n (universalCoverResolution cov he k) g hg).symm)

/-- **The sphere.**  The restriction on the degree is necessary: the homology of degree two of the
two-dimensional sphere is not that of its fundamental group. -/
theorem not_nonempty_iso_sphere_two (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ ∀ A : Rep.{0} ℤ (FundamentalGroup _ x₀),
      Nonempty (groupHomology A 2 ≅ localCoefficientHomology ℤ _ x₀ A 2) := fun h =>
  not_nonempty_groupHomology_iso_localCoefficientHomology_sphere_two x₀ (h _)

end Published3.LowDegreeSanity

end
