/-
Periodic and reducible mapping classes of punctured surfaces, by homeomorphisms.
-/
import Canon.Surface.CurveGraph
import Canon.Surface.Homeotopy

/-!
# Periodic and reducible mapping classes

A punctured surface is a surface without boundary, its punctures not being points of the space,
and a mapping class is an element of `Surface.HomeoMod o ∅`, by homeomorphisms.  These are the
two types that go with `Surface.IsPseudoAnosovClass` in the Nielsen–Thurston trichotomy.  The
notions for diffeomorphisms of surfaces with marked points are `Surface.Mod.IsPeriodic` and
`Surface.Mod.IsReducible`.

## Main definitions

* `Surface.IsEssentialMulticurve 𝒞`: a non-empty finite set of disjoint essential curves, no two
  of them isotopic.
* `Surface.IsPeriodicClass f`: some representative of `f` has finite order.
* `Surface.IsReducibleClass f`: some representative of `f` carries an essential multicurve to an
  isotopic one.
-/

namespace Surface

section Multicurve

variable {S : Type*} [TopologicalSpace S]

/-- The set `𝒞` of subsets of a punctured surface is an *essential multicurve*, a candidate for a
reduction system: it is finite and not empty, its members are essential simple closed curves,
bounding neither a disc nor a disc with one puncture, and distinct members are disjoint and not
isotopic, so that they stand for distinct classes.

See more: bmw-thurston-s-theorem p.3
See more: birman-brendle-braids-survey p.72
Convention: non-empty, as every homeomorphism preserves the empty family, and without parallel curves; the multicurves that index skein bases, possibly empty, are Surface.IsMulticurve; the surface is without boundary, punctures are not points of it; isotopy is through embeddings of the curves. -/
def IsEssentialMulticurve (𝒞 : Set (Set S)) : Prop :=
  𝒞.Nonempty ∧ 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsEssentialCurve C) ∧
    𝒞.Pairwise fun C D => Disjoint C D ∧ ¬ IsotopicB C D

end Multicurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S}

/-- The mapping class `f` is *periodic*: one of the homeomorphisms representing it has a positive
power equal to the identity map.

See more: afw-3-manifold-groups p.16
Convention: finite order of a representative, not only of the class (the two agree by a theorem of Nielsen, not used); surfaces without boundary, punctures standing for marked points. -/
def IsPeriodicClass (f : HomeoMod o (∅ : Set S)) : Prop :=
  ∃ φ : homeoGroup o (∅ : Set S),
    (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ ∃ m : ℕ, 1 ≤ m ∧ φ ^ m = 1

/-- The mapping class `f` is *reducible*: one of its representatives carries the union of some
essential multicurve to a set isotopic to that union.  So `f` permutes the isotopy classes of
the curves.

See more: bmw-thurston-s-theorem p.3
See more: birman-brendle-braids-survey p.72
Convention: the multicurve is preserved up to isotopy of its union through embeddings, which on a surface is isotopy as a set of curves; surfaces without boundary, punctures standing for marked points. -/
def IsReducibleClass (f : HomeoMod o (∅ : Set S)) : Prop :=
  ∃ φ : homeoGroup o (∅ : Set S), (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧
    ∃ 𝒞 : Set (Set S), IsEssentialMulticurve 𝒞 ∧ IsotopicB (φ.1 '' ⋃₀ 𝒞) (⋃₀ 𝒞)

end Surface
