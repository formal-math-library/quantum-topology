/-
The filtration of the skein algebra of a surface by intersection numbers with finitely many
arcs and loops.
-/
import Canon.Skein.CurveClass
import Canon.Surface.Intersection
import Canon.Surface.Multicurve

/-!
# The filtration of a skein algebra associated to finitely many arcs and loops

Let `𝒜` be a finite set of ideal arcs and loops of a surface `F`.  A simple diagram `α` of `F`
has a geometric intersection number `I(α, a)` with each member `a` of `𝒜`, and the classes of
the simple diagrams for which these numbers add up to at most `n` span a subspace `F_n` of the
skein algebra of `F`.  The subspaces `F_n` grow with `n`: they are the filtration of the skein
algebra associated to `𝒜` (Frohman, Kania-Bartoszynska and Lê).

## Main definitions

* `Skein.intersectionFiltration o R A 𝒜 n`: the subspace `F_n` of the skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The term `F_n` of the *filtration* of the skein algebra of the oriented surface `F` over `R`
at `A` *associated to a finite set `𝒜`* of subsets of `F`, in the source ideal arcs and loops of
`F`: the `R`-submodule spanned by the classes `Skein.curveClass o R A α`, framed vertically, of
the simple diagrams `α` of `F` (`Surface.IsMulticurve`) for which the sum, over the members `a`
of `𝒜`, of the geometric intersection numbers `I(α, a)` (`Surface.geometricIntersection`) is at
most `n`.  The terms grow with `n`, and each of them contains the unit of the skein algebra,
the class of the empty diagram.

See more: fkl-dimension-trace p.9
See more: fkl-dimension-trace p.9
Convention: the numbers `I(α, a)` are those of `Surface.geometricIntersection`, in `ℕ∞`, and a diagram whose sum is infinite spans in no term. Any commutative ring `R`, unit `A`, oriented manifold `F` and subsets in `𝒜` are allowed; the source has `ℂ`, a non-zero complex number and ideal arcs and loops. -/
def intersectionFiltration [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R]
    (A : Rˣ)
    (𝒜 : Finset (Set F)) (n : ℕ) : Submodule R (SkeinModule (thickenedOrientation o) R A) :=
  Submodule.span R (curveClass o R A ''
    {α | Surface.IsMulticurve α ∧ ∑ a ∈ 𝒜, Surface.geometricIntersection α a ≤ n})

end Skein
