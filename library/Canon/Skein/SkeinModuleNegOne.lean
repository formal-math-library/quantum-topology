/-
The Kauffman bracket skein module of an oriented three-manifold at the value `-1` of the
parameter, a complex vector space.
-/
import Canon.Skein.Module
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The skein module at `A = -1`

For an oriented manifold `M` of dimension three, the isotopy classes of framed links of `M`
are a basis of a complex vector space, and the Kauffman bracket skein relations at the value
`-1` of the parameter `A` cut out a quotient of it, `K(M, -1)`.  Since `A = A⁻¹ = -1` and
`-A² - A⁻² = -2`, the relations read `L = -L₀ - L∞` for a crossing with its two smoothings and
`L ⊔ O = -2 L` for a trivial component.  At this value a twist of the framing does not change
the class of a framed link, and neither does a change of crossing.

The vector space is `Skein.SkeinModule` over `ℂ` at the unit `-1`, put here as one object of
Mathlib's category of complex vector spaces.

## Main definitions

* `Skein.SkeinModuleNegOne o`: the skein module `K(M, -1)`, a complex vector space.
* `Skein.SkeinModuleNegOne.mk o L`: the class `[L]` of a framed link `L` of `M`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **Kauffman bracket skein module** `K(M, -1)` of the oriented manifold `M` **at
`A = -1`**.  It is the complex vector space with one basis vector for each isotopy class of
framed links of `M`, divided by the subspace spanned by the Kauffman bracket skein relations at
the value `-1` of the parameter: the crossing relations `L + L₀ + L∞`, one for each skein
triple, in which `L` has a crossing in a ball where `L₀` and `L∞` have its two smoothings, and
the trivial loop relations `L ⊔ O + 2 L`, one for each framed link `L` and each union of `L`
with a trivial framed knot `O`.  So `L = -L₀ - L∞` and `L ⊔ O = -2 L` hold in `K(M, -1)`.

See more: charles-marche-multicurves p.4
Convention: links are taken with a framing, as unions of embedded annuli, which is how the skein relations are read at every value of the parameter; at `-1` a twist of the framing does not change the class. The manifold is any oriented smooth manifold in Mathlib's sense, compact or not, and framed links lie in its interior; crossing and trivial loop relations exist only when it has dimension three. The vector space is bundled as an object of Mathlib's category of complex vector spaces. -/
def SkeinModuleNegOne (o : Manifold.Orientation I M) : ModuleCat ℂ :=
  ModuleCat.of ℂ (SkeinModule o ℂ (-1))

/-- The class `[L]` of a framed link `L` of `M` in the skein module at `A = -1`. -/
def SkeinModuleNegOne.mk (o : Manifold.Orientation I M) (L : FramedLink I M) :
    SkeinModuleNegOne o :=
  SkeinModule.mk o ℂ (-1) L

end Skein
