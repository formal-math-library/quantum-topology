import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The mixed Hodge–Riemann relations

The real cohomology classes of type `(q, q)` of a smooth complex projective variety form a graded
algebra with Poincaré duality, which for many varieties, flag varieties for example, is generated in
degree one. The ample classes form an open convex cone in degree one, and products of them satisfy
the hard Lefschetz theorem and the Hodge–Riemann relations. These are notions of such an algebra and
such a cone alone.

## Main definitions

* `Published3.IsPoincareDualityAlgebra 𝒜 d deg`: a graded real algebra with Poincaré duality that is
  generated in degree one.
* `Published3.IsNef K x`: the classes in the closure of the cone `K` of ample classes.
* `Published3.IsMixedHodgeRiemann 𝒜 d deg K c C`: the mixed hard Lefschetz theorem and the mixed
  Hodge–Riemann relations for the quotient by the annihilator of the class `C`.
-/

namespace Published3

variable {A : Type*} [CommRing A] [Algebra ℝ A] (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜]

/-- The graded real algebra `A = ⨁ 𝒜 i` with the linear form `deg` is a **standard graded Poincaré
duality algebra** of dimension `d`. It is not zero, it is a vector space of finite dimension, and it
is generated as an algebra by `𝒜 1`. The form `deg` vanishes on `𝒜 i` for every `i ≠ d`, and the
pairing `(x, y) ↦ deg (x * y)` is perfect.

See more: J. Huh, Combinatorial applications of the Hodge–Riemann relations, §1
Convention: the form on the top degree `𝒜 d` is extended to `A` by zero. -/
structure IsPoincareDualityAlgebra (d : ℕ) (deg : A →ₗ[ℝ] ℝ) : Prop where
  nontrivial : Nontrivial A
  finiteDimensional : FiniteDimensional ℝ A
  adjoin_eq_top : Algebra.adjoin ℝ (𝒜 1 : Set A) = ⊤
  deg_eq_zero : ∀ i, i ≠ d → ∀ x ∈ 𝒜 i, deg x = 0
  eq_zero : ∀ x, (∀ y, deg (x * y) = 0) → x = 0

/-- For the open convex cone `K` of ample classes in a real vector space, a class `x` is **nef**
when the sum of an ample class and a nonnegative multiple of `x` is always ample. The nef classes
are those in the closure of `K`.

See more: R. Lazarsfeld, Positivity in Algebraic Geometry I, §1.4
Convention: nef is taken relative to the set `K` of ample classes, whose closure is the cone of the classes with nonnegative degree on every curve (Kleiman); `K` may be any set. -/
def IsNef {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) (x : V) : Prop :=
  ∀ a ∈ K, ∀ t : ℝ, 0 ≤ t → a + t • x ∈ K

/-- The **mixed hard Lefschetz theorem and the mixed Hodge–Riemann relations** hold for the class
`C` of degree `c` and the cone `K` of ample classes, in a graded algebra of dimension `d` with the
degree map `deg`. They are statements about the quotient of the algebra by the annihilator of `C`,
an algebra of dimension `d - c` in which the degree of `x` is `deg (C * x)`. For ample classes
`L 1, …, L n` and for `q` with `2 q + n = d - c`, the product with `L 1 ⋯ L n` maps the part of
degree `q` of the quotient isomorphically to the part of degree `q + n`. If moreover `L₀` is ample,
then `(-1) ^ q` times the form `(x, y) ↦ deg (C * L 1 ⋯ L n * x * y)` is positive definite on the
kernel of the product with `L₀ * L 1 ⋯ L n` in the part of degree `q`.

See more: T.-C. Dinh and V.-A. Nguyên, The mixed Hodge–Riemann bilinear relations for compact Kähler manifolds, Theorems A and B
See more: J. Huh, Combinatorial applications of the Hodge–Riemann relations, §1
Convention: only classes of type `(q, q)` occur; the degree here is half of the degree in cohomology. -/
structure IsMixedHodgeRiemann (d : ℕ) (deg : A →ₗ[ℝ] ℝ) (K : Set A) (c : ℕ) (C : A) : Prop where
  mem : C ∈ 𝒜 c
  injective : ∀ q n, 2 * q + n + c = d → ∀ L : Fin n → A, (∀ i, L i ∈ K) → ∀ x ∈ 𝒜 q,
    C * (∏ i, L i) * x = 0 → C * x = 0
  surjective : ∀ q n, 2 * q + n + c = d → ∀ L : Fin n → A, (∀ i, L i ∈ K) → ∀ y ∈ 𝒜 (q + n),
    ∃ x ∈ 𝒜 q, C * (∏ i, L i) * x = C * y
  pos : ∀ q n, 2 * q + n + c = d → ∀ L₀ ∈ K, ∀ L : Fin n → A, (∀ i, L i ∈ K) → ∀ x ∈ 𝒜 q,
    C * L₀ * (∏ i, L i) * x = 0 → C * x ≠ 0 → 0 < (-1) ^ q * deg (C * (∏ i, L i) * x * x)

end Published3
