import Canon.Skein.Kauffman

/-!
# The framing relation

In the Kauffman bracket skein module of an oriented 3-manifold a positive full twist of the framing
of a link multiplies its class by `-A³`. The relation makes sense for any function on framed links
with values in a module.

## Main definitions

* `Published2.SatisfiesFramingRelation o A f`: the function `f` on the framed links of the oriented
  manifold is multiplied by `-A³` when the framing gets a positive full twist.
-/

namespace Published2

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A function `f` on the framed links of an oriented 3-manifold `M`, with values in a module over
the commutative ring `R`, satisfies the **framing relation** at the unit `A` of `R`: whenever the
framed link `L⁽¹⁾` is obtained from `L` by one positive full twist of the framing of a component,
made on an interior piece of its band, then `f L⁽¹⁾ = -A³ f L`. The class of a framed link in the
Kauffman bracket skein module of `M` is such a function.

See more: przytycki-fundamentals-kbsm p.5
See more: przytycki-fundamentals-kbsm p.5
See more: przytycki-skein-modules-handbook p.22
See more: przytycki-fundamentals-kbsm p.4
Convention: stated for any function of framed links, where the source has the class in the skein module; a positive twist is right-handed for the orientation of `M`. -/
def SatisfiesFramingRelation (o : Manifold.Orientation I M) {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (A : Rˣ) (f : Skein.FramedLink I M → V) : Prop :=
  ∀ L L₁ : Skein.FramedLink I M, Skein.IsFramingTwist o L L₁ → f L₁ = -((A : R) ^ 3 • f L)

end Published2
