/-
Linear maps out of the Kauffman bracket skein module.
-/
import Canon.Lemmas.Skein.ModuleLift

/-!
# The universal property of the Kauffman bracket skein module

The Kauffman bracket skein module of an oriented 3-manifold is a quotient of the free module on the
isotopy classes of framed links.  So a function of framed links with values in a module extends to a
linear map of the skein module as soon as it is invariant under isotopy and respects the two skein
relations.

## Main definitions

* `Published2.SkeinModule.lift`: the linear map of the skein module with given values on the classes
  of framed links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.SkeinModule

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The linear map from the Kauffman bracket skein module of the oriented manifold `M`, over the
commutative ring `R` at the unit `A`, to the `R`-module `N` which is **defined by a function `f` of
framed links**: it sends the class of every framed link `L` to `f L`.

The function `f` takes the same value on isotopic framed links and preserves the skein relations:
`f L₊ = A f(L₀) + A⁻¹ f(L∞)` for every skein triple, and `f(L ⊔ O) = -(A² + A⁻²) f(L)` for the union
of a framed link `L` with a trivial framed knot `O`.  These conditions are also necessary, and the
linear map is determined by its values on the classes of framed links.

See more: le-roots-of-unity p.17
See more: przytycki-fundamentals-kbsm p.5 -/
def lift (f : FramedLink I M → N) (hf : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htrivial : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    SkeinModule o R A →ₗ[R] N :=
  Skein.SkeinModule.lift o R A f hf hskein htrivial

end Published2.SkeinModule
