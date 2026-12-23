/-
Morse charts, gradient-like vector fields and self-indexing Morse functions.
-/
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Morse charts, gradient-like vector fields and self-indexing functions

Let `f` be a smooth real function on a smooth manifold, with or without boundary. Near a
non-degenerate critical point `f` is, in suitable coordinates, its critical value minus the squares
of the first `k` coordinates plus the squares of the others. Milnor's gradient-like vector fields of
`f` are those along which `f` increases off its critical points and which, in such coordinates, are
the linear field that negates the first `k` coordinates.

## Main definitions

* `Published2.Morse.standardField k`: that linear field on `ℝⁿ`;
* `Published2.Morse.IsCentredChart I p φ`: `φ` is a smooth chart centred at `p`;
* `Published2.Morse.IsMorseChart I f p k φ`: the chart `φ` puts `f` in its normal form of index `k`;
* `Published2.Morse.IsLinearChart I ξ p k φ`: in the chart `φ` the vector field `ξ` is the standard
  linear field of index `k`;
* `Published2.Morse.IsGradientLike I f ξ`: the vector field `ξ` is gradient-like for `f`;
* `Published2.Morse.IsSelfIndexing I f`: `f` is a Morse function whose value at each critical point
  is the index of that point.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Morse

/-- The **standard linear vector field of index `k`** on `ℝⁿ`: its value at a point is got from the
point by negating the first `k` of the `n` coordinates.

Original citation: Milnor, Lectures on the h-cobordism theorem.
See more: standard notion (Borodzik, Némethi, Ranicki, Morse theory for manifolds with boundary,
arXiv:1207.3066, Definition 1.5)
See more: jtz-naturality-mapping-class p.37
Convention: for `k > n` all `n` coordinates are negated, as for `k = n`. -/
def standardField {n : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if (i : ℕ) < k then -v i else v i

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- The map `φ` is a **smooth chart centred at `p`** of the manifold `M`: a diffeomorphism from an
open neighbourhood of `p` onto an open subset of `ℝⁿ` that sends `p` to the origin. Then `n` is the
dimension of `M` and `p` is no boundary point.

See more: standard textbooks -/
structure IsCentredChart [IsManifold I ∞ M] {n : ℕ} (p : M)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn I (𝓡 n) ∞ φ φ.source
  /-- The inverse of the chart is smooth. -/
  contMDiffOn_symm : ContMDiffOn (𝓡 n) I ∞ φ.symm φ.target
  /-- The point lies in the domain of the chart. -/
  mem_source : p ∈ φ.source
  /-- The point has coordinates zero. -/
  apply_eq_zero : φ p = 0

/-- The chart `φ`, centred at `p`, is a **Morse chart of index `k`** of the function `f`: on its
domain, with coordinates `x₁, …, xₙ`, the function is
`f p - x₁² - ⋯ - xₖ² + xₖ₊₁² + ⋯ + xₙ²`.

See more: jtz-naturality-mapping-class p.26 -/
structure IsMorseChart [IsManifold I ∞ M] {n : ℕ} (f : M → ℝ) (p : M) (k : ℕ)
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop extends
    IsCentredChart I p φ where
  /-- The index is at most the dimension. -/
  index_le : k ≤ n
  /-- The function is in normal form. -/
  apply_eq : ∀ x ∈ φ.source,
    f x = f p + ∑ i : Fin n, if (i : ℕ) < k then -φ x i ^ 2 else φ x i ^ 2

/-- The chart `φ`, centred at `p`, is a **linear chart of index `k`** of the vector field `ξ`: on
its domain, with coordinates `x₁, …, xₙ`, the field has the components
`(-x₁, …, -xₖ, xₖ₊₁, …, xₙ)`.

Original citation: Milnor, Lectures on the h-cobordism theorem.
See more: standard notion (Borodzik, Némethi, Ranicki, Morse theory for manifolds with boundary,
arXiv:1207.3066, Definition 1.5)
See more: jtz-naturality-mapping-class p.37 -/
structure IsLinearChart [IsManifold I ∞ M] {n : ℕ} (ξ : ∀ x : M, TangentSpace I x) (p : M)
    (k : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop extends
    IsCentredChart I p φ where
  /-- The index is at most the dimension. -/
  index_le : k ≤ n
  /-- The field is the standard linear field. -/
  mfderiv_apply : ∀ x ∈ φ.source, mfderiv I (𝓡 n) φ x (ξ x) = standardField k (φ x)

/-- The vector field `ξ` on the manifold `M` is **gradient-like** for the Morse function `f`
(Milnor): `f` increases along `ξ` at every point that is not critical, and every critical point of
`f` has coordinates in which at once `f` is in normal form and `ξ` is the standard linear field of
the same index. By the normal form `f` has only non-degenerate critical points, in the interior.

Original citation: Milnor, Lectures on the h-cobordism theorem.
See more: standard notion (Borodzik, Némethi, Ranicki, Morse theory for manifolds with boundary,
arXiv:1207.3066, Definition 1.5)
See more: jtz-naturality-mapping-class p.37 -/
structure IsGradientLike [IsManifold I ∞ M] (f : M → ℝ) (ξ : ∀ x : M, TangentSpace I x) :
    Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff I I.tangent ∞ fun x => (⟨x, ξ x⟩ : TangentBundle I M)
  /-- The function increases along the field off the critical points. -/
  pos : ∀ x, ¬IsCriticalPoint I f x → (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) f x (ξ x)
  /-- At a critical point one chart is a Morse chart of the function and linear for the field. -/
  exists_chart : ∀ p, IsCriticalPoint I f p →
    ∃ (n k : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      IsMorseChart I f p k φ ∧ IsLinearChart I ξ p k φ

/-- The function `f` on the manifold `M` is a **self-indexing Morse function**: it is smooth, all
its critical points are non-degenerate, and its value at each of them is the index of that point.

See more: standard textbooks
Convention: on a manifold with boundary nothing is asked of the values on the boundary. -/
structure IsSelfIndexing [FiniteDimensional ℝ E] [IsManifold I ∞ M] (f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- Every critical point is non-degenerate. -/
  nondegenerate : ∀ p, IsCriticalPoint I f p → IsNondegenerateCriticalPointB I f p
  /-- The value at a critical point is its index. -/
  apply_eq : ∀ p, IsCriticalPoint I f p → f p = morseIndexB I f p

end Published2.Morse
