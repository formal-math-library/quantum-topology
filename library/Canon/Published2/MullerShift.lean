/-
The shift map from Muller's skein algebra to the reduced stated skein algebra.
-/
import Canon.Export.Skein.PlusStated
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Skein.MullerAlgebra
import Canon.Skein.ReducedStated
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The shift map of a marked surface

Let `S` be an oriented surface whose marked points are the points outside the open subset `U`.  A
tangle of the marked surface has its ends over the marked points.  Sliding the marked points a
little along the boundary, at constant height, and giving all ends the state `+` turns it into a
stated tangle of `U`.  On classes this is the shift map, from Muller's skein algebra of the marked
surface to the reduced stated skein algebra of `U`.

## Main definitions

* `Published2.MullerShift.IsSlide o P Φ`: the isotopy `Φ` slides the points of `P` along the
  boundary.
* `Published2.MullerShift.IsShift o T T'`: the stated tangle `T'` is the tangle `T` with its ends
  slid off the marked points and stated `+`.
* `Published2.MullerShift.IsShiftMap o d r f`: `f` is the shift map.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Published2.MullerShift

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The isotopy `Φ` of the surface `S` *slides the points of `P` along the boundary*, in the
direction that the orientation `d` induces.  The isotopy is a diffeomorphism of `ℝ × S` which keeps
the time and is the identity at the time `0`.  No point of `P` meets `P` again up to the time `1`,
and every point of `P` sets out along the boundary in that direction: in one oriented chart `ψ`
around it, it lies on the half `x₁ < 0` of the boundary line for every small positive time. -/
def IsSlide (d : Manifold.Orientation (𝓡∂ 2) S) (P : Set S)
    (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)) : Prop :=
  (∀ p, (Φ p).1 = p.1) ∧ (∀ x, Φ (0, x) = (0, x)) ∧
    ∀ p ∈ P, (∀ u ∈ Ioc (0 : ℝ) 1, (Φ (u, p)).2 ∉ P) ∧
      ∃ ψ : EuclideanHalfSpace 2 → S, Skein.IsOrientedHalfDisc d ψ ∧ ψ 0 = p ∧
        ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ y ∈ Skein.standardHalfDisc,
          y.1 0 = 0 ∧ y.1 1 < 0 ∧ ψ y = (Φ (u, p)).2

/-- The stated tangle `T'` of `U` is a *shift* of the tangle `T`, whose ends lie over the marked
points, those outside `U`: an isotopy of the surface slides the marked points along the boundary,
`T'` is the image of `T` under its map at the time `1`, every point keeping its height, and all
states of `T'` are `+`. -/
def IsShift (d : Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S}
    (T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)) (T' : Skein.StatedSurfaceTangle (𝓡∂ 2) U) :
    Prop :=
  Export.IsPlusStated T' ∧ ∃ Φ, IsSlide d (U : Set S)ᶜ Φ ∧
    Prod.map Subtype.val id '' T'.1.1 = Prod.map (fun x => (Φ (1, x)).2) id '' T.1.1

/-- The linear map `f` is the *shift map* of the oriented surface `S` marked at the points outside
`U`, from Muller's skein algebra of the marked surface at `q = r ^ 2` to the reduced stated skein
algebra of `U`: it sends the class of a tangle `T` to the class of `T` with its ends slid off the
marked points along the boundary, at constant height, and with the state `+` at every end.  So
every tangle has such a shift, and `f` has the same value for all of them.

See more: standard textbooks
See more: le-triangular p.28
See more: karuo-korinman-semi-weight p.33
Convention: r is a square root of the parameter; the slide has the direction that the orientation d induces on the boundary, outward normal first: d = o is Lê's choice, d = -o the other one; f is only taken to be linear, and is then a homomorphism of algebras. -/
def IsShiftMap (o d : Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S} {R : Type*}
    [CommRing R] (r : Rˣ)
    (f : Skein.MullerSkein o ((U : Set S)ᶜ) R (r ^ 2) →ₗ[R]
      Skein.ReducedStatedSkein (o.restrictOpens U) R r) : Prop :=
  ∀ T : Skein.MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ),
    (∃ T', IsShift d T T') ∧ ∀ T', IsShift d T T' →
      f (Skein.MullerSkein.mk o ((U : Set S)ᶜ) R (r ^ 2) T) =
        Skein.ReducedStatedSkein.ofStatedSkein (o.restrictOpens U) R r
          (Skein.StatedSkein.mk (o.restrictOpens U) R r T')

end Published2.MullerShift
