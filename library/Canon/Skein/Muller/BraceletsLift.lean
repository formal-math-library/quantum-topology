/-
Bases of the quantum skein algebra of a surface that lift the bracelets basis.
-/
import Canon.Skein.MullerBracelet
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Lifts of the bracelets basis to the quantum skein algebra

Let `Σ` be an oriented surface, `Sk_q(Σ)` its skein algebra over the Laurent polynomials
`ℤ[q, q⁻¹]` and `Sk(Σ)` the skein algebra at `q = 1`.  The specialisation `π : Sk_q(Σ) → Sk(Σ)`
evaluates the coefficients at `q = 1` and keeps the links.  The bracelets of the integer
laminations of `Σ` are elements of `Sk(Σ)`; a basis of `Sk_q(Σ)` lifts them when `π` maps its
members one to one onto the bracelets.

## Main definitions

* `Skein.MullerSkein.IsBraceletsLift o P x`: the basis `x` of the skein algebra over
  `ℤ[q, q⁻¹]` of the surface with the set `P` of marked points lifts the bracelets.
-/

open scoped Manifold ContDiff LaurentPolynomial

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The basis `x` of the quantum skein algebra `Sk_q(Σ)` *lifts the bracelets basis*.  Here `Σ`
is the surface `S` with the orientation `o` and the set `P` of marked points, `Sk_q(Σ)` is its
skein algebra over the Laurent polynomials `ℤ[q, q⁻¹]` at the variable `q`, of which `x` is a
basis over `ℤ[q, q⁻¹]`, and `Sk(Σ)` is the skein algebra over `ℤ` at `q = 1`.  The
specialisation `π : Sk_q(Σ) → Sk(Σ)` evaluates every coefficient at `q = 1` and sends the class
of a link to the class of the same link.  The condition is that `π` maps the set of the members
of `x` bijectively onto the set of the bracelets `b_μ` of the integer laminations `μ` of `Σ`:

* `π` sends every member of `x` to a bracelet;
* two different members of `x` have different images;
* every bracelet `b_μ` is the image of a member of `x`.

So every bracelet `b_μ` is `π(x_μ)` for exactly one member `x_μ` of the basis, and the members
of `x` are labelled in this way by the bracelets of `Sk(Σ)`.

See more: standard textbooks
Convention: the members of the basis are labelled through their images under `π`, and the index type of the basis is free: an integer lamination is a weighted collection of subsets of the surface, and isotopic collections have the same bracelet. Marked points are allowed; the surface of the entry is the case `P = ∅`. -/
def IsBraceletsLift (o : Manifold.Orientation I S) (P : Set S) {ι : Type*}
    (x : Module.Basis ι ℤ[T;T⁻¹]
      (MullerSkein o P ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) : Prop :=
  Set.BijOn (specialize o P (1 : ℤˣ)) (Set.range x) {b | ∃ μ, IsBracelet o P ℤ 1 μ b}

end Skein.MullerSkein
