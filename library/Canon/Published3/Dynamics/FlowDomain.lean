/-
Domains between the generators of a Heegaard diagram, read along the trajectories of a flow.
-/
import Canon.Manifold.Orientation
import Mathlib.Algebra.Group.Indicator

/-!
# Domains along trajectories

A gradient-like field on a three-manifold defines a Heegaard diagram: a trajectory that comes from
a zero of index one meets the Heegaard surface in an `α`-curve, a trajectory that goes to a zero of
index two meets it in a `β`-curve.  A domain of the diagram has a multiplicity at every point of the
surface off the curves.  Carried along the trajectories, this is an integer function on the
manifold, which is constant near every trajectory that does not meet the curves, and the surface
itself is no longer needed.

## Main definitions

* `Published3.Dynamics.IsFlowDomain o v U A B Z X Y φ`: the function `φ` is a domain from the
  generator `X` to the generator `Y`.
-/

open Filter Set Module
open scoped Manifold Topology

noncomputable section

namespace Published3.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The vector `w` at the point `c` is tangent to the set `A`: it is the velocity of a curve that
starts at `c` and runs in `A`. -/
def IsTangentTo (A : Set M) {c : M} (w : TangentSpace I c) : Prop :=
  ∃ γ : ℝ → M, γ 0 = c ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from w))

/-- The point that differs from `c` by the vector `w` in the preferred chart at `c`. -/
def pointNear {c : M} (w : TangentSpace I c) : M :=
  (extChartAt I c).symm (extChartAt I c c + show E from w)

variable [IsManifold I 1 M]

/-- The vectors `u`, `a`, `b` are a positive basis of the tangent space at the point `c` of the
oriented three-manifold `M`. -/
def IsPositiveTriple (o : Manifold.Orientation I M) {c : M} (u a b : TangentSpace I c) : Prop :=
  ∃ (e : Basis (Fin 3) ℝ (TangentSpace I c)) (h : 3 = finrank ℝ E), ⇑e = ![u, a, b] ∧
    Orientation.reindex ℝ (TangentSpace I c) (finCongr h) e.orientation = o.toFun c

/-- The function `φ` is a **domain** from `X` to `Y` for the vector field `v` on the oriented
three-manifold `M`.  Here `U` is a region without zeros of the field; the surface `A` consists of
the trajectories in `U` that meet the `α`-curves (they come from zeros of index one) and `B` of
those that meet the `β`-curves (they go to zeros of index two); and `X` and `Y` are unions of
trajectories in `A ∩ B`, which correspond to two generators.  The conditions are:

* `φ` is locally constant in `U` off `A` and `B`, so that it gives a multiplicity to every region of
  the diagram;
* it vanishes next to the points of `Z`, which are basepoints or the points of the sutures;
* it has a corner at every trajectory of `X` and one of the other kind at every trajectory of `Y`.
  In a small disc that crosses the field at `c ∈ A ∩ B`, take coordinates with `A` as the first and
  `B` as the second axis, such that the field and the two axes are a positive basis.  The
  multiplicities `n₀, n₁, n₂, n₃` in the four quarters, in their order around `c`, have the
  alternating sum `n₀ - n₁ + n₂ - n₃ = [c ∈ X] - [c ∈ Y]`.

See more: juhasz-holomorphic-discs-sutured p.12 ; ozsvath-szabo-holomorphic-disks p.15
Convention: the domain of a disc from `x` to `y` with the `α`-curves on its right and the `β`-curves on its left is a domain from `x` to `y`, which fixes the signs of the corners; the field is the positive normal of the Heegaard surface, whose multiplicities are carried along the trajectories. -/
structure IsFlowDomain (o : Manifold.Orientation I M) (v : ∀ x : M, TangentSpace I x)
    (U A B Z X Y : Set M) (φ : M → ℤ) : Prop where
  /-- It is constant near every point off the trajectories of the curves. -/
  eventually_eq : ∀ x ∈ U \ (A ∪ B), ∀ᶠ y in 𝓝 x, φ y = φ x
  /-- It vanishes next to the points of `Z`. -/
  eventually_eq_zero : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, y ∈ U \ (A ∪ B) → φ y = 0
  /-- It has its corners at the trajectories of `X` and of `Y`. -/
  corner : ∀ c ∈ U ∩ (A ∩ B), ∀ a b : TangentSpace I c, IsTangentTo A a → IsTangentTo B b →
    IsPositiveTriple o (v c) a b → ∀ᶠ r : ℝ in 𝓝[>] 0,
      φ (pointNear (r • (a + b))) - φ (pointNear (r • (b - a))) + φ (pointNear (-(r • (a + b)))) -
        φ (pointNear (r • (a - b))) = X.indicator 1 c - Y.indicator 1 c

end Published3.Dynamics
