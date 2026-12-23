/-
Zeros at which a vector field is the standard linear field.
-/
import Canon.Published2.Morse.GradientLike

/-!
# Linear zeros of vector fields

Near its zeros a gradient-like vector field is, in suitable coordinates, a linear field with the
rates `-1` and `1`. This condition makes sense for any vector field, with or without a function.

## Main definitions

* `Published2.Morse.IsLinearZero I ξ p k`: the field `ξ` has at `p` a linear zero of index `k`;
* `Published2.Morse.IsStandardAt I f ξ p`: near `p` the function `f` and the field `ξ` are in normal
  form in the same coordinates.
-/

open scoped Manifold ContDiff

namespace Published2.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The vector field `ξ` has at the point `p` a **linear zero of index `k`**: some smooth chart
centred at `p`, with coordinates `x₁, …, xₙ`, turns the field into
`(-x₁, …, -xₖ, xₖ₊₁, …, xₙ)`. So the field contracts `k` directions at the rate `1` and expands the
others at the same rate: it is a hyperbolic zero, linear in suitable coordinates, with the
eigenvalues `-1` and `1`.

See more: jtz-naturality-mapping-class p.37
See more: standard textbooks
Convention: the condition on the field alone; for a gradient-like field of a function the source asks for coordinates in which the function is in normal form as well, which is `IsStandardAt`. -/
def IsLinearZero (ξ : ∀ x : M, TangentSpace I x) (p : M) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))), IsLinearChart I ξ p k φ

/-- The function `f` and the vector field `ξ` are in **standard form** at the critical point `p`:
one chart centred at `p` is a Morse chart of `f` and a linear chart of `ξ`, of the same index. A
gradient-like field of `f` is asked to be in standard form at every critical point.

See more: jtz-naturality-mapping-class p.37 -/
def IsStandardAt (f : M → ℝ) (ξ : ∀ x : M, TangentSpace I x) (p : M) : Prop :=
  ∃ (n k : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
    IsMorseChart I f p k φ ∧ IsLinearChart I ξ p k φ

end Published2.Morse
