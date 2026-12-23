/-
Diffeomorphisms of the torus homotopic to the identity.
-/
import Canon.Knot.SmoothAmbient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Basic

/-!
# Baer's theorem for the torus

The torus is `Circle × Circle` with the product of the standard smooth structures of the circle.
-/

open scoped Manifold ContDiff

namespace Surface

/-- Baer's theorem for the torus: a diffeomorphism of the torus that is homotopic to the identity
is smoothly isotopic to the identity: there are diffeomorphisms `ψ t` of the torus, depending
smoothly on `t`, with `ψ 0` the identity and `ψ 1 = φ`.

Catalogue: qt-thm-w-port-areisotopic-refl-of-homotopic-id -/
theorem isotopic_refl_of_homotopic_id (φ : Circle × Circle ≃ₜ Circle × Circle)
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ)
    (hφ' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ.symm)
    (h : (φ : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _)) :
    Knot.SmoothAmbientIsotopic ((𝓡 1).prod (𝓡 1)) (id : Circle × Circle → Circle × Circle) φ :=
  sorry

end Surface
