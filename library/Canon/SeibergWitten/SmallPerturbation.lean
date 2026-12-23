/-
The chamber of small perturbations of the Seiberg-Witten equations.
-/
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Canon.SeibergWitten.Count

/-!
# The chamber of small perturbations

On a closed oriented Riemannian three-manifold with a spin-c structure `σ`, the curvature forms
`F_A` of the connections `A` on the determinant line bundle all have the same class, and the
Seiberg-Witten equations are perturbed by closed two-forms `η`.  The wall is the set of the
perturbations for which the class of `F_A + i η` is zero.  When the class of `F_A` is not zero,
that is, when `c(σ)` is not a torsion class, the zero perturbation lies off the wall, and the
perturbations for which the class of `F_A + i η` is a positive multiple of the class of `F_A`
are the small perturbations.  When the first Betti number is one they are one of the two
chambers, the one which contains `η = 0`.

## Main definitions

* `SeibergWitten.smallPerturbations he u k`: the chamber of small perturbations for the frame
  `e` and the vector field `u`, in the Sobolev class `L²_k`.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]

/-- The chamber of small perturbations for the spin-c structure `σ` of the vector field `u` on
the three-manifold `M` with the metric of the frame `e`: the set of the closed two-forms `η` of
class `L²_k` (`SeibergWitten.closedTwoForms`) for which the class of `F_A + i η` is a positive
multiple of the class of `F_A`, where the class of the curvature form `F_A` of a connection `A`
on the determinant line bundle is not zero.

The connections are the gauge fields `A = A₀ + i a` with `a` a one-form of class `L²_1`; their
curvature forms `F_A = F_{A₀} + i d a` differ by exact forms, and the classes are taken modulo
the forms `i d a`.  So the class of `F_A` is not zero when no gauge field has curvature zero,
which is to say that the zero form lies off the wall, in the space `P_k (σ)` of restricted
perturbations (`SeibergWitten.restrictedPerturbations`); and the class of `F_A + i η` is `s`
times the class of `F_A` when `F_A + i η = s F_A'` almost everywhere for two gauge fields `A`
and `A'`.  The multiple `s` is determined by `η`.

The manifold is closed: Hausdorff, compact and without boundary.  The source takes it connected
with first Betti number one and takes a class `c(σ)` which is not torsion; then the second
cohomology is a line, the restricted perturbations form two chambers, and this set is the
chamber which contains `η = 0`.  The same condition makes sense without connectedness and for
every first Betti number.  When the class of `F_A` is zero, as for a torsion class `c(σ)`, the
set is empty.

See more: standard textbooks
Convention: `M` closed, any `b₁`, connectedness not asked; empty if `[F_A] = 0`; frame model: `e` orthonormal; `σ` from nowhere zero `u` (direction `0` at zeros, derivative `0` if none); connections `A₀ + i a`, `a` of class `L²_1`; classes modulo the `i d a`; real `η`, in `L²_k`, for `i η`. -/
def smallPerturbations [T2Space M] [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ) : Set ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  {η | η ∈ closedTwoForms he k ∧
    (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∈ restrictedPerturbations he u k ∧
    ∃ s : ℝ, 0 < s ∧ ∃ a a' : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
        curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2) + η x ![e (i + 1) x, e (i + 2) x] =
          s * curvature he u x (a'.1 x).1 (a'.1 x).2 (i + 1) (i + 2)}

end SeibergWitten
