/-
Framing relations in the formal power series over the free module on framed links.
-/
import Canon.Skein.Module
import Mathlib.Data.Complex.Basic

/-!
# Framing relations with the parameter `s = e^{h/2}`

Let `M` be an oriented 3-manifold and `ℂ𝓛(M)` the complex vector space with basis the isotopy
classes of framed links of `M`.  A formal power series in `h` with coefficients in `ℂ𝓛(M)` is
given by the sequence of its coefficients.  For the series `s = e^{h/2}`, with inverse
`s⁻¹ = e^{-h/2}`, the framing relation of a framed link `L` is the series
`L ⊔ O + (s + s⁻¹) L`, where `L ⊔ O` is the union of `L` with a trivial framed knot.

## Main definitions

* `Skein.IsSeriesFramingRelation o x`: the power series `x` is a framing relation.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The formal power series `x` in `h`, with coefficients in the complex vector space on the
isotopy classes of framed links of the oriented manifold `M`, is a **framing relation**:
`x = L ⊔ O + (s + s⁻¹) L` for a framed link `L` and a framed link `L ⊔ O` which is the union of
`L` with a trivial framed knot, a flat annulus in a coordinate ball disjoint from `L`.  Here
`s = e^{h/2}` and `s⁻¹ = e^{-h/2}`, so the coefficient of `h ^ n` in `s + s⁻¹` is
`((1/2) ^ n + (-1/2) ^ n) / n!`.  A framed link stands for the constant series of the basis
element of its isotopy class.

See more: bullock-frohman-kania-bartoszynska-understanding p.4
See more: bullock-frohman-kania-bartoszynska-understanding p.3
See more: przytycki-skein-modules-handbook p.21
Convention: manifolds, framed links and isotopies are smooth, in place of the source's piecewise-linear ones; in dimension three the isotopy classes are the same. A power series is the sequence `n ↦ x n` of its coefficients, `x n` that of `h ^ n`; `s + s⁻¹` acts coefficientwise; `M` may have any dimension. -/
def IsSeriesFramingRelation (o : Manifold.Orientation I M) (x : ℕ → LinkClass I M →₀ ℂ) : Prop :=
  ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
    ∀ n : ℕ, x n =
      (if n = 0 then (Finsupp.single (Quotient.mk _ L') 1 : LinkClass I M →₀ ℂ)
        else 0) +
        (((1 / 2 : ℂ) ^ n + (-1 / 2 : ℂ) ^ n) / (n.factorial : ℂ)) •
          (Finsupp.single (Quotient.mk _ L) 1 : LinkClass I M →₀ ℂ)

end Skein
