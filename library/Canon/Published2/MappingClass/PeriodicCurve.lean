import Canon.Surface.CurveGraph
import Canon.Surface.MappingClassGroup

/-!
# Mapping classes with a periodic curve

A mapping class of a surface with marked points acts on the isotopy classes of essential simple
closed curves.  A curve is periodic when some positive power of the mapping class fixes its
isotopy class.  Reducible classes have periodic curves, and so have periodic classes as soon as
the surface has an essential curve; a pseudo-Anosov class has none.

## Main definitions

* `Published2.MappingClass.HasPeriodicCurve φ`: the mapping class `φ` has a periodic curve.
-/

open scoped Manifold ContDiff

namespace Published2.MappingClass

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S}

/-- The mapping class `φ` of the surface `S` with marked points `P` *has a periodic curve*: for
some `k ≥ 1` the power `φ ^ k` fixes the isotopy class of an essential simple closed curve `c`.
The curve lies in the interior of `S` off the marked points, and there it bounds neither a disc
nor a once-punctured disc, so that it is not parallel to a boundary circle either.  A
diffeomorphism `f` in the class `φ ^ k` carries it to a curve isotopic to it, by an isotopy of
curves that stays in the interior and off the marked points.

See more: bmw-thurston-s-theorem p.3
See more: birman-brendle-braids-survey p.72
Convention: the power is positive; a curve is an unoriented subset, so that `φ ^ k` may reverse it; mapping classes are those of diffeomorphisms, which keep the set of marked points. -/
def HasPeriodicCurve (φ : Mod o P) : Prop :=
  ∃ (c : Set ↥(I.interior S \ P)) (k : ℕ) (f : diffeoGroup o P),
    IsEssentialCurve c ∧ 0 < k ∧ (QuotientGroup.mk f : Mod o P) = φ ^ k ∧
      IsotopicB (Subtype.val ⁻¹' ((f : S ≃ₜ S) '' (Subtype.val '' c))) c

end Published2.MappingClass
