/-
The limit of the normalised traces of a banded link in the product of a surface and a circle:
statement.
-/
import Canon.SU2Rep.SheetIntegral
import Canon.SU2Rep.LiouvilleMeasure
import Canon.SU2Rep.TraceCharts
import Canon.WRT.LinkTrace
import Canon.FundamentalGroup.FreeLoop
import Canon.Surface.Basic
import Canon.Surface.Torus
import Canon.Manifold.Orientation.IsProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The limit of the normalised traces of a banded link in `Σ × S¹`

For a banded link `L` in the product of a closed oriented surface `Σ` of genus at least `2` and
a circle, the normalised traces `tr_p(L)` of the theory of Witten, Reshetikhin and Turaev lie in
the cyclotomic fields `K_p = ℚ[A]/(φ_{2p}(A))`.  The conjecture of Witten predicts the limit of
their values at the roots of unity `A_p = -exp(iπ/p)`: the mean, over the classes of irreducible
representations of the fundamental group of `Σ × S¹` in `SU(2)`, of the product of the traces of
the components of `L`, with the signs of the Kauffman bracket.

* `WRT.tendsto_eval_linkTrace_surface_prod_circle`: the conjecture (open).
-/

open scoped Manifold ContDiff

namespace WRT

/-- The conjecture of Witten for banded links in the product of a surface and a circle, an open
conjecture.

Let `S` be a closed oriented surface of genus `g ≥ 2` and let `M` be the product `S × S¹` with
the product orientation: a smooth oriented 3-manifold that a map `φ : M → S × Circle` exhibits
as the oriented product of `S` and the circle with its counterclockwise orientation.  Let
`L = L_1 ∪ ⋯ ∪ L_k` be a banded link in `M`, given by a tube `TK` of a link `K` with `k`
components.

The classes of irreducible representations of the fundamental group of `M` in `SU(2)` are the
classes whose restriction to the fibre `S × {1}` is irreducible; over every point of the space
`X(S)` of classes of irreducible representations of the fundamental group of `S` there are two
of them, one for each value `±1` on the circle factor.  For such a class `ρ` and the class
`γ_i` of the component `L_i` in the fundamental group of `M`, `tr ρ(γ_i)` is the trace of `ρ`
on `γ_i`.

Let `ν` be the Liouville measure of `X(S)`, the measure of the volume form
`ω^(3g-3) / (3g-3)!` of its symplectic form `ω`, and `ν_g = ν(X(S))` its total mass.

Then for every even `p = 2r ≥ 4` the banded link `L` has a normalised trace of level `p` in
`K_p = ℚ[A]/(φ_{2p}(A))`.  The volume `ν_g` is positive and finite.  Whenever `tr p` is the
normalised trace of `L` of level `p`, for every even `p = 2r ≥ 4`, and `z r` is its image under
the ring homomorphism `K_p → ℂ` that sends `A` to `A_p = -exp(iπ/p)`, then, as `r → ∞`,

`z r → (1 / (2 ν_g)) ∫_{X(M)} ∏_{i = 1}^{k} (-tr ρ(γ_i)) dν(ρ)`,

where the integral over `X(M)`, two copies of `X(S)` with the measure `ν` on each copy, is the
integral over the sheets of the restriction to the fibre.

Catalogue: qt-thm-witten-asymptotic-expansion-conjecture
Convention: `Σ × S¹` is a 3-manifold `M` that `φ` exhibits as the oriented product of `S` and the circle; the traces are claimed to exist and the volume to be positive and finite, the limit is for all values of the traces; the representation space of the fundamental group of `S` carries its Borel σ-algebra.
First proved or stated (we believe): Marché, Santharoubane (2021), Asymptotics of quantum representations of surface groups. -/
theorem tendsto_eval_linkTrace_surface_prod_circle
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (φ : M → S × Circle) (hφ : o.IsProduct oS Surface.circleOrientation φ)
    {k : ℕ} {K : Knot.Link (𝓡 3) M k} (TK : Knot.Tube K)
    (s₀ : S)
    [MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup S s₀))]
    [BorelSpace (SU2Rep.RepSpace (FundamentalGroup S s₀))]
    (ι : C(S, M)) (hι : ∀ s, φ (ι s) = (s, 1))
    (γ : Fin k → FundamentalGroup M (ι s₀))
    (hγ : ∀ i, ∃ c : C(Circle, M), (∀ t : ℝ, c (Circle.exp t) = K i t) ∧
      FundamentalGroup.RepresentsLoop (γ i) c) :
    (∀ r : ℕ, 2 ≤ r → ∀ A : (AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      ∃ t, IsLinkTrace A r o TK t) ∧
    (0 < SU2Rep.liouvilleMeasure g (FundamentalGroup S s₀) Set.univ ∧
      SU2Rep.liouvilleMeasure g (FundamentalGroup S s₀) Set.univ < ⊤) ∧
    ∀ tr : (p : ℕ) → AdjoinRoot (Polynomial.cyclotomic (2 * p) ℚ),
      (∀ r : ℕ, 2 ≤ r → ∀ A : (AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ))ˣ,
        (A : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
        IsLinkTrace A r o TK (tr (2 * r))) →
      ∀ z : ℕ → ℂ,
        (∀ r : ℕ, 2 ≤ r →
          ∀ ev : AdjoinRoot (Polynomial.cyclotomic (2 * (2 * r)) ℚ) →+* ℂ,
            ev (AdjoinRoot.root _) = -Complex.exp (Complex.I * Real.pi / (2 * r)) →
            z r = ev (tr (2 * r))) →
        Filter.Tendsto z Filter.atTop
          (nhds ((1 /
              (2 * (SU2Rep.liouvilleMeasure g (FundamentalGroup S s₀) Set.univ).toReal) *
            SU2Rep.RepSpace.sheetIntegral g (FundamentalGroup.map ι s₀)
              fun y => ∏ i, -SU2Rep.RepSpace.trace (γ i) y : ℝ) : ℂ)) :=
  sorry

end WRT
