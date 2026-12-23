/-
The weight filtration of the skein algebra of a surface with an ideal triangulation.
-/
import Canon.Skein.CurveClass
import Canon.Surface.DiagramWeight
import Canon.Surface.Multicurve

/-!
# The weight filtration of a skein algebra

Let `𝒞` be the set of the edges of an ideal triangulation of a surface `F` of finite type.  The
weight of a simple diagram of `F` is the sum of its geometric intersection numbers with the
edges.  The classes of the simple diagrams form a basis of the skein algebra of `F`, and the
weight of a skein other than zero is the greatest of the weights of the simple diagrams of its
expansion in this basis.  The skeins of weight at most `i`, together with the zero skein, are
the combinations of the simple diagrams of weight at most `i`; they form the term `𝓕_i` of the
weight filtration of the skein algebra (Abdiel and Frohman).

## Main definitions

* `Skein.weightFiltration o R A 𝒞 i`: the term `𝓕_i` of the weight filtration.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The term `𝓕_i` of the *weight filtration* of the skein algebra of the oriented surface `F`
over `R` at `A`, for a finite set `𝒞` of subsets of `F`, in the source the edges of an ideal
triangulation of `F`, and an integer `i`: the `R`-submodule spanned by the classes
`Skein.curveClass o R A S`, framed vertically, of the simple diagrams `S` of `F`
(`Surface.IsMulticurve`) whose weight with respect to `𝒞` (`Surface.diagramWeight`) is a natural
number at most `i`.  The classes of the simple diagrams being a basis of the skein algebra, its
elements are the skeins in whose expansion every simple diagram has weight at most `i`: the
zero skein and the skeins of weight at most `i`.  For negative `i` the term is zero.

See more: abdiel-frohman-frobenius p.12
See more: abdiel-frohman-frobenius p.13
See more: abdiel-frohman-frobenius p.12
Convention: the term is the span of the classes of the simple diagrams of weight at most `i`, with no choice of a basis; a diagram of infinite weight spans in no term. Any commutative ring `R`, unit `A`, oriented manifold `F` and subsets in `𝒞` are allowed; the source has a domain and an ideal triangulation. -/
def weightFiltration [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (𝒞 : Finset (Set F)) (i : ℤ) : Submodule R (SkeinModule (thickenedOrientation o) R A) :=
  Submodule.span R (curveClass o R A ''
    {S | Surface.IsMulticurve S ∧ ∃ w : ℕ, Surface.diagramWeight 𝒞 S = w ∧ (w : ℤ) ≤ i})

end Skein
