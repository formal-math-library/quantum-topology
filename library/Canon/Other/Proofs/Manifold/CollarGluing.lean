import Canon.Other.Proofs.Manifold.Finitary
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Collar-gluings of finitary manifolds

A collar-gluing is a map to a closed interval which is a trivial bundle over the open interval. It
cuts the manifold into two open pieces meeting in the collar.
-/

open Set

namespace Canon

variable (n : ℕ) {M : Type} [TopologicalSpace M]

/-- A collar-gluing of finitary `n`-manifolds: a map `f` to `[-1, 1]` whose fibre over `0` is an
`(n - 1)`-manifold `M₀` and which over the open interval is the projection of `M₀ × (-1, 1)`, such
that the parts over the open intervals of `[-1, 1]`, among them the manifold, its two pieces and
the collar, are finitary.


-/
structure IsCollarGluing (f : C(M, Icc (-1 : ℝ) 1)) : Prop where
  /-- The part over every open interval is finitary. -/
  finitary_interval : ∀ a b : ℝ, IsFinitaryManifold n {x : M | (f x : ℝ) ∈ Ioo a b}
  /-- The fibre over `0` is an `(n - 1)`-manifold. -/
  fibre_manifold :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) {x : M | (f x : ℝ) = 0})
  /-- Over the open interval the map is a projection from a product with the fibre. -/
  exists_trivialization :
    ∃ e : {x : M | -1 < (f x : ℝ) ∧ (f x : ℝ) < 1} ≃ₜ
        {x : M | (f x : ℝ) = 0} × Ioo (-1 : ℝ) 1,
      ∀ x, ((e x).2 : ℝ) = f x.1

end Canon
