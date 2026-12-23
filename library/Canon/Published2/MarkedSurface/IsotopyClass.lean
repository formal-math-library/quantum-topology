import Canon.Published2.MarkedSurface.TransverseMulticurve

/-!
# Isotopy classes of transverse multicurves

The skein algebra of a marked surface is built from the diagrams on the surface up to isotopy: it is
a quotient of the free abelian group `IsotopyClass I M →₀ ℤ` on the isotopy classes.

## Main definition

* `Published2.TransverseMulticurve.IsotopyClass I M`: the isotopy classes of transverse multicurves.
-/

open scoped Manifold ContDiff

namespace Published2.TransverseMulticurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

variable (I M) in
/-- The set of **isotopy classes** of the transverse multicurves on the surface `S` with the set `M`
of marked points: the diagrams on the marked surface, two of them being identified when one is
moved to the other without a change of the crossings.

See more: thurston-positive-basis-skein p.2
Convention: the diagrams are the transverse multicurves, whose strands leave a marked point in different directions, and they move by `Published2.TransverseMulticurve.IsIsotopic`. -/
def IsotopyClass : Type _ :=
  Quot (IsIsotopic (I := I) (M := M))

/-- The class of a transverse multicurve. -/
def IsotopyClass.mk (X : TransverseMulticurve I M) : IsotopyClass I M :=
  Quot.mk _ X

end Published2.TransverseMulticurve
