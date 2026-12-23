/-
The area form of the symmetric product of a Riemann surface off the diagonal, and the area density
of a map of the plane into the symmetric product.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The area density of a map into the symmetric product

Let `S` be a Riemann surface with a Kähler form `η`.  The sum `ω₀` of the forms `η` of the factors
is a Kähler form on the `d`-fold product of `S`, and it is invariant under permutations of the
factors.  Off the diagonal, where the `d` points of a tuple are distinct, the quotient map onto the
symmetric product is a covering, so `ω₀` induces a form there.  The energy of holomorphic disks in
the symmetric product is bounded by the integral of the pullback of this form.

## Main definitions

* `Published2.InducedArea.form g x v w`: the value of the induced form at the point `x` of the
  symmetric product, on the tangent vectors `v` and `w`.
* `Published2.InducedArea.density g u z`: the density at `z` of the pullback of the induced form by
  the map `u` of the plane.
-/

open scoped Manifold ContDiff

namespace Published2.InducedArea

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

open Classical in
/-- The *induced area form* `π_*(ω₀)` of the symmetric product `Sym^d(S)` off the diagonal.  Let
`η` be a Kähler form on the Riemann surface `S`, and `ω₀` the form on the `d`-fold product of `S`
that is the sum of the forms `η` of the factors.  If `x` is the unordered tuple of the distinct
points `p_1, …, p_d`, then the derivative of the quotient map at `(p_1, …, p_d)` is an isomorphism,
and the value of the induced form on two tangent vectors `v`, `w` at `x` is the sum of the
`η(v_k, w_k)`, where `v_k`, `w_k` are the entries of the vectors of the product that the isomorphism
sends to `v` and `w`.  The order of the points does not matter.

See more: ozsvath-szabo-holomorphic-disks p.19
Convention: the Kähler form is given by its Hermitian metric `g`, with `η(v, w) = g(i v, w)`; on the diagonal, where there is no induced form, the value is `0`. -/
noncomputable def form
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (x : SymmetricProductSpace S d) (v w : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : ℝ :=
  if h : ∃ p : Fin d → S, Function.Injective p ∧ SymmetricProductSpace.mk p = x then
    let L := (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) h.choose).inverse
    ∑ k, g.inner (h.choose k) (Complex.I * (L v : Fin d → ℂ) k) ((L w : Fin d → ℂ) k)
  else 0

/-- The *area density* at `z` of the map `u` of the plane into the symmetric product `Sym^d(S)`: the
value of the induced area form at `u z` on the partial derivatives of `u` along `1` and `i`.  So the
pullback of the form by `u` is the density times `ds ∧ dt`, for the coordinates of `z = s + i t`.
The integral of the density over a region on which `u` avoids the diagonal is the area that bounds
the energy of a holomorphic disk there.

See more: ozsvath-szabo-holomorphic-disks p.23
Convention: the Kähler form of the surface is given by its Hermitian metric `g`; the density is `0` at the points that `u` sends to the diagonal, and at those where `u` is not differentiable. -/
noncomputable def density
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (u : ℂ → SymmetricProductSpace S d) (z : ℂ) : ℝ :=
  form g (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z Complex.I)

end Published2.InducedArea
