/-
Connected sums of two manifolds along several balls.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Connected sums along several balls

Two oriented manifolds of the same dimension are joined along several spheres at once: the same
number of disjoint balls is removed from both, and the boundary spheres are glued in pairs.  For one
ball in each this is the connected sum.  What lies in one of the manifolds away from the balls, for
example a framed link in a 3-manifold, is carried over to the result.

## Main definitions

* `Published3.IsMultipleConnectedSum`: an oriented manifold is the result of joining two others along
  disjoint balls.
-/

open Set
open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {P : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- The oriented manifold `(P, oP)` is a **multiple connected sum** of `(M, oM)` and `(N, oN)`: the
disjoint balls `a 0, …, a (m - 1)` of `M` and `b 0, …, b (m - 1)` of `N` are removed, and the boundary
sphere of `a k` is glued to that of `b k`.  The maps `f` and `g` are the inclusions of `M` and `N`
without the balls in `P`.

The balls are given by coordinates on all of `E`, in which they are the unit balls.  In place of the
balls only their centres are removed, and the punctured balls are glued by the inversion `x ↦ x / |x|²`,
which exchanges the two sides of the unit sphere.

See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 1.1.13
(after Kervaire–Milnor, 1963), for one ball in each manifold; Benedetti, Lectures on Differential
Topology, arXiv:1907.10297, Proposition 7.9; Ranicki, Algebraic and Geometric Surgery, Definition
2.9)
Convention: there may be no balls, and then `P` is the disjoint union; `f` and `g` carry no meaning at the centres of the balls. -/
structure IsMultipleConnectedSum {m : ℕ} (oM : Manifold.Orientation I M)
    (oN : Manifold.Orientation I N) (oP : Manifold.Orientation I P) (a : Fin m → E → M)
    (b : Fin m → E → N) (f : M → P) (g : N → P) : Prop where
  /-- The balls of the first manifold are smooth. -/
  left_ball (k : Fin m) : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (a k)
  /-- They are embedded and disjoint. -/
  left_injective : Function.Injective fun p : Fin m × E => a p.1 p.2
  /-- The balls of the second manifold are smooth. -/
  right_ball (k : Fin m) : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (b k)
  /-- They are embedded and disjoint. -/
  right_injective : Function.Injective fun p : Fin m × E => b p.1 p.2
  /-- Two balls that are glued have opposite orientations. -/
  orientation (k : Fin m) : ∃ o : Orientation ℝ E (Fin (Module.finrank ℝ E)),
    (Manifold.Orientation.ofModel 𝓘(ℝ, E) o).Preserves oM (a k) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, E) o).Reverses oN (b k)
  /-- The first manifold without the centres is an open part of the result. -/
  left : IsLocalDiffeomorphOn I I ∞ f (range fun k => a k 0)ᶜ
  /-- It is embedded. -/
  left_injOn : InjOn f (range fun k => a k 0)ᶜ
  /-- It keeps its orientation. -/
  left_preservesAt : ∀ x ∉ range fun k => a k 0, oM.PreservesAt oP f x
  /-- The second manifold without the centres is an open part of the result. -/
  right : IsLocalDiffeomorphOn I I ∞ g (range fun k => b k 0)ᶜ
  /-- It is embedded. -/
  right_injOn : InjOn g (range fun k => b k 0)ᶜ
  /-- It keeps its orientation. -/
  right_preservesAt : ∀ y ∉ range fun k => b k 0, oN.PreservesAt oP g y
  /-- The two parts cover the result. -/
  union_eq_univ : f '' (range fun k => a k 0)ᶜ ∪ g '' (range fun k => b k 0)ᶜ = univ
  /-- They meet in the punctured balls, which are glued by the inversion. -/
  apply_eq_iff : ∀ x ∉ range fun k => a k 0, ∀ y ∉ range fun k => b k 0,
    f x = g y ↔ ∃ k z, z ≠ 0 ∧ a k z = x ∧ b k (EuclideanGeometry.inversion 0 1 z) = y

end Published3
