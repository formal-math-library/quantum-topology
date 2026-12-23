/-
Two-chains of the regions of a surface with curves, and the domains that connect two generators.
-/
import Canon.FloerAnalysis.Domain

/-!
# Domains of a Heegaard diagram

The curves of a Heegaard diagram cut its surface into regions.  An integer combination of the
regions is given by the function of its coefficients, which is zero on the curves.  Its boundary
runs along the curves; cut into the parts that lie on the two families of curves, each part may have
end points where the families cross.  The combination is a domain from a generator `x` to a
generator `y` when the part on the first family ends in `y` and starts in `x`.

## Main definitions

* `Published2.Domains.IsTwoChain C f`: the function `f` gives the coefficients of a combination of
  the regions of the curves `C`.
* `Published2.Domains.HasEndpoints A B f c`: the part on `A` of the boundary of `f` has the boundary
  `c`; this is the corner condition at the crossings of `A` and `B`.
* `Published2.Domains.IsConnectingDomain a b w x y f`: the function `f` is a domain from `x` to `y`
  that is zero at the basepoints `w`.
-/

open Set

open FloerAnalysis (curveUnion quadrantPoint)

namespace Published2.Domains

variable {S : Type*} [TopologicalSpace S]

/-- The function `f` is a *two-chain* of the surface `S` cut along the set `C` of the points of the
curves, a formal sum of regions with integer coefficients: the value of `f` at a point is the
coefficient of the region of the point.  So `f` is constant on every region, that is, on every
connected component of the complement of `C`, and it is zero at the points of `C`, which are in no
region.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.12
Convention: a formal sum of regions is given by the function of its coefficients, with the value zero on the curves; for finitely many regions, as on a compact surface, all such functions are formal sums. -/
def IsTwoChain (C : Set S) (f : S → ℤ) : Prop :=
  (∀ p ∈ C, f p = 0) ∧ ∀ p ∉ C, ∀ q ∈ connectedComponentIn Cᶜ p, f q = f p

variable [ChartedSpace ℂ S]

/-- The *end points on `A`* of the boundary of the two-chain `f` are `c`, in symbols
`∂((∂f)|_A) = c`, for two sets `A` and `B` of curves on the oriented surface `S`: the boundary of
`f` runs along `A` and `B`; its part on `A` is a one-chain, whose boundary is the zero-chain `c`,
with the integer `c p` as the coefficient of the point `p`.

This is a condition at the crossings.  In a chart that keeps the orientation and in which `A` is the
real and `B` the imaginary axis, let `f₀, f₁, f₂, f₃` be the coefficients of the four quarters,
taken counterclockwise from the positive one.  On `A` the boundary of `f` has the coefficient
`f₀ - f₃` to the right of `p` and `f₁ - f₂` to the left, so that its end points at `p` are
`c p = f₁ + f₃ - f₀ - f₂`.  Off the crossings `c` is zero.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; most-combinatorial-link-floer p.7
Convention: the surface is a Riemann surface, with its orientation; at every common point of `A` and `B` there has to be such a chart, as for curves that cross transversally; which one is used does not matter. -/
def HasEndpoints (A B : Set S) (f c : S → ℤ) : Prop :=
  (∀ p ∉ A ∩ B, c p = 0) ∧
    ∀ p ∈ A ∩ B, ∃ χ : OpenPartialHomeomorph (univ : Set S) ℂ,
      Manifold3.IsCrossingChart univ A B p χ ∧
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (χ.symm z : S)) L 0 ∧ 0 < L.det) ∧
      c p = f (quadrantPoint χ 1) + f (quadrantPoint χ 3) - f (quadrantPoint χ 0) -
        f (quadrantPoint χ 2)

open Classical in
/-- The function `f` is a *domain from `x` to `y`* in the Heegaard diagram with the families `a` and
`b` of curves, and it avoids the basepoints `w`: it is a two-chain of the regions of all the curves,
it vanishes at the points of `w`, and the end points on the curves of `a` of its boundary are
`y - x`, for the unordered tuples `x` and `y` of points of the surface, as sums of their points.
These two-chains form the set `π₂⁰(x, y)`; with `w` empty they form `π₂(x, y)`.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; most-combinatorial-link-floer p.7
Convention: for generators, tuples with one point on every curve of `a` and one on every curve of `b`, as in the source; the definition is for any tuples of crossings. -/
def IsConnectingDomain {d : ℕ} (a b : Fin d → Set S) (w : Set S) (x y : SymmetricProductSpace S d)
    (f : S → ℤ) : Prop :=
  IsTwoChain (curveUnion a ∪ curveUnion b) f ∧ (∀ p ∈ w, f p = 0) ∧
    HasEndpoints (curveUnion a) (curveUnion b) f fun p =>
      (SymmetricProductSpace.points y).count p - (SymmetricProductSpace.points x).count p

end Published2.Domains
