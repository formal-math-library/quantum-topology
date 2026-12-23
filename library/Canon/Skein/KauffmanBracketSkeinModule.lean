/-
The Kauffman bracket skein module as the free module on framed links modulo the Kauffman
bracket skein relations.
-/
import Canon.Skein.SkeinRelation

/-!
# The Kauffman bracket skein module, by its skein relations

For an oriented 3-manifold `M`, a commutative ring `R` and a unit `A` of `R`, the Kauffman
bracket skein module `S_{2,∞}(M; R, A)` is the free `R`-module on the isotopy classes of framed
links of `M` divided by the submodule which the Kauffman bracket skein relations span: the skein
expressions `L₊ - A L₀ - A⁻¹ L∞` of skein triples and the expressions `L ⊔ O + (A² + A⁻²) L` of
unions with a trivial framed knot.

## Main definitions

* `Skein.KauffmanBracketSkeinModule o R A`: the Kauffman bracket skein module, an `R`-module.
* `Skein.KauffmanBracketSkeinModule.mk o R A L`: the class of the framed link `L`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **Kauffman bracket skein module** `S_{2,∞}(M; R, A)` of the oriented manifold `M` over
the commutative ring `R` at the unit `A`: the free `R`-module on the isotopy classes of
unoriented framed links of `M`, the empty link included, divided by the submodule spanned by the
Kauffman bracket skein relations (`Skein.IsSkeinRelation`).  These are the skein expressions
`L₊ - A L₀ - A⁻¹ L∞`, one for each skein triple, and the expressions `L ⊔ O + (A² + A⁻²) L`, one
for each framed link `L` and each union of `L` with a trivial framed knot.

See more: przytycki-skein-modules-handbook p.21
See more: ohtsuki-problems-invariants p.74
Convention: the smooth category takes the place of the piecewise-linear one, and isotopy of framed links is smooth isotopy, which is ambient because framed links are compact; the manifold is any oriented smooth manifold in Mathlib's sense, with or without boundary, and framed links lie in its interior; skein relations exist only in dimension three. -/
def KauffmanBracketSkeinModule (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) : Type _ :=
  (LinkClass I M →₀ R) ⧸
    Submodule.span R {x : LinkClass I M →₀ R | IsSkeinRelation o R A x}
deriving AddCommGroup, Module R

namespace KauffmanBracketSkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a framed link in the Kauffman bracket skein module: the image of the basis
element of its isotopy class. -/
def mk (L : FramedLink I M) : KauffmanBracketSkeinModule o R A :=
  Submodule.Quotient.mk (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1)

end KauffmanBracketSkeinModule

end Skein
