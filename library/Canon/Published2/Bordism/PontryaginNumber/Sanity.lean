import Canon.Lemmas.Links2.Bordism.PontryaginNumber
import Canon.Lemmas.Manifold.Pontryagin.PlaneData
import Canon.Published2.Bordism.PontryaginNumber

/-!
# Tests of the first Pontryagin number

The first Pontryagin number of the complex projective plane is three. The number does not depend on
the trivial bundle, is additive for disjoint unions, changes its sign with the orientation, and is
the same for cobordant manifolds.
-/

namespace Published2.Bordism.PontryaginNumberSanity

open ProjectionConnection
open scoped Manifold

/-- The first Pontryagin number of the complex projective plane is three. -/
theorem pontryaginNumber_projectivePlane : pontryaginNumber
    { carrier := Kirby.ProjectivePlane, orientation := Kirby.ProjectivePlane.orientation } = 3 := by
  rw [pontryaginNumber_eq_pontryaginIntegral,
    BordismB.pontryaginIntegral_eq _ Manifold.PlaneProjection.tangentData]
  exact Manifold.PlaneProjection.integral_tangentData_form

/-- The number is the integral of the first Pontryagin form for every realisation of the tangent
bundle as a direct summand of a trivial bundle. -/
theorem pontryaginNumber_eq_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (M : BordismB.ClosedOrientedManifold 4)
    (S : Summand (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) (M := M.carrier)) W) :
    pontryaginNumber M = Manifold.integral (𝓡 4) M.orientation (pontryaginForm S) :=
  Bordism.pontryaginNumber_eq_integral M S

/-- The number is additive for disjoint unions. -/
theorem pontryaginNumber_sum (M N : BordismB.ClosedOrientedManifold 4) :
    pontryaginNumber (M.sum N) = pontryaginNumber M + pontryaginNumber N :=
  Bordism.pontryaginNumber_sum M N

/-- The number changes its sign with the orientation. -/
theorem pontryaginNumber_reverse (M : BordismB.ClosedOrientedManifold 4) :
    pontryaginNumber M.reverse = -pontryaginNumber M := by
  simp only [pontryaginNumber_eq_pontryaginIntegral, BordismB.pontryaginIntegral_reverse]

/-- Cobordant manifolds have the same number. -/
theorem pontryaginNumber_eq_of_bordism {M N : BordismB.ClosedOrientedManifold 4}
    (W : BordismB M N) : pontryaginNumber M = pontryaginNumber N :=
  Bordism.pontryaginNumber_eq_of_bordism ⟨W⟩

end Published2.Bordism.PontryaginNumberSanity
