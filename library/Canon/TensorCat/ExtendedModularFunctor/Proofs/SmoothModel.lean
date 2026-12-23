/-
Smooth models of surfaces with parametrised boundary as decorated surfaces.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.DGGPR.DecoratedSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth models of extended surfaces

The discs of an extended surface with parametrised boundary are only continuous.  A smooth model
is a homeomorphism of the capped surface onto a closed oriented smooth surface after which the
discs are local diffeomorphisms on the half discs.  With colours at the circles it gives a
decorated surface: the centres of the discs, framed by the images of the direction `-i`.

## Main definitions

* `BordismPresentation.ModularFunctor.SmoothModel S`.
* `BordismPresentation.ModularFunctor.SmoothModel.decorate X l`: the decorated surface.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Metric Set

noncomputable section

universe u

namespace BordismPresentation.ModularFunctor

/-- A smooth model of the extended surface `S`: an orientation-preserving homeomorphism of the
capped surface onto a smooth one after which the discs are local diffeomorphisms where the
parameter has length less than one half, with the Lagrangian subspace carried along. -/
structure SmoothModel (S : ParametrizedSurface) where
  /-- The smooth surface. -/
  surface : ClosedOrientedManifold 2
  /-- The homeomorphism. -/
  homeo : S.surface.carrier ≃ₜ surface.carrier
  /-- It preserves orientation. -/
  preserves : S.surface.orientation.HomeomorphPreserves surface.orientation homeo
  /-- After it the discs are smooth near their centres. -/
  smooth : ∀ i, ∀ z ∈ ball (0 : ℂ) (1 / 2),
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (homeo ∘ S.disc i) z
  /-- The image of the Lagrangian subspace is Lagrangian. -/
  isLagrangian : surface.IsLagrangianB
    (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (homeo : C(S.surface.carrier, surface.carrier))))

namespace SmoothModel

variable {S : ParametrizedSurface} (X : SmoothModel S)

/-- The disc of the circle `i` in the model. -/
def disc (i : S.index) : ℂ → X.surface.carrier :=
  X.homeo ∘ S.disc i

/-- The Lagrangian subspace of the model. -/
def lagrangian : Submodule ℝ (singularCohomologyB ℝ X.surface.carrier ℝ 1) :=
  S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
    (X.homeo : C(S.surface.carrier, X.surface.carrier)))

/-- The framing at the centre of a disc: the image of the direction `-i`. -/
def framing (i : S.index) : TangentSpace (𝓡 2) (X.disc i 0) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (X.disc i) 0 (-Complex.I : ℂ)

/-- The framings are not zero, the discs being regular at their centres. -/
theorem framing_ne_zero (i : S.index) : X.framing i ≠ 0 := fun h => by
  have hd := X.smooth i 0 (mem_ball_self (by norm_num))
  have he := (hd.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff
    (x := (-Complex.I : ℂ))
  rw [← ContinuousLinearEquiv.coe_coe, hd.mfderivToContinuousLinearEquiv_coe (by simp)] at he
  exact Complex.I_ne_zero (neg_eq_zero.1 (he.1 h))

variable {C : Type u}

/-- The marked point of the circle `i` with the colour `V`: the centre of its disc, positive, and
framed by the image of `-i`. -/
def mark (i : S.index) (V : C) : DGGPR.MarkedPoint C X.surface where
  pt := X.disc i 0
  positive := true
  vec := X.framing i
  vec_ne_zero := X.framing_ne_zero i
  colour := V

/-- Different circles have different centres. -/
theorem injective_center : Function.Injective fun i => X.disc i 0 := fun i j h => by
  by_contra hij
  exact Set.disjoint_left.1 (S.disjoint_disc hij) (mem_image_of_mem _ (mem_closedBall_self
    zero_le_one)) ⟨0, mem_closedBall_self zero_le_one, (X.homeo.injective h).symm⟩

/-- The decorated surface of a model and colours of the circles. -/
def decorate (l : S.index → C) : DGGPR.DecoratedSurface C where
  surface := X.surface
  lagrangian := X.lagrangian
  isLagrangian := X.isLagrangian
  marks := range fun i => X.mark i (l i)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [X.injective_center h]

end SmoothModel

end BordismPresentation.ModularFunctor

end
