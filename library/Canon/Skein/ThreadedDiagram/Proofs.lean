/-
The Chebyshev-threaded basis of the Kauffman bracket skein algebra of a surface: proof.
-/
import Canon.Skein.ThreadedDiagram.Statements
import Canon.Lemmas.Skein.ThreadedComb

/-!
# The basis of threaded primitive diagrams: proof

The classes of the curves of a diagram commute because the curves are disjoint, so that stacking
their vertical framed links in either order gives the same link.  The basis is obtained in two
steps.

* *The basis of multicurves* (`Skein.exists_basis_curveClass_smoothMulticurveClass`).  The
  thickened surface is fibred over the surface by the first projection, with the section at the
  height `0`; Przytycki's theorem in the form for fibred maps with a section
  (`Skein.Fibred.exists_basis_mk_of_isSectioned`) gives the basis of the skein algebra formed by
  the smooth multicurves, one for each isotopy class.
* *From multicurves to threaded diagrams* (`Skein.ThreadedDiagram.exists_basis_skein`).  Every
  multicurve has the class of a monomial in the curves of a primitive diagram, one curve for each
  class of parallel components (`Skein.exists_primitive_family_of_isSmoothMulticurve`); parallel
  copies of the curves of a primitive diagram, taken in annuli around them, show that diagrams
  with the same monomial are isotopic (`Skein.exists_isotopy_of_smoothIsotopic_pushoff`); and the
  Chebyshev polynomials are monic, so that the threaded diagrams are obtained from the monomials
  by a unitriangular change of basis (`Skein.ThreadedBasis.exists_basis_prod_aeval_C`).
-/

open scoped Manifold ContDiff

namespace Skein

/- In the statements file the real line, the second factor of the thickened surface `F × ℝ`, is
a manifold as an additive Lie group. The imports of this file add an equal instance, the real
line as a smooth ring, which would be found first. The priority below restores the order of the
statements file for the next theorem: its type is then the type of the statement term for term,
and not only up to unfolding of instances. -/
attribute [local instance high] ContMDiffAdd.toIsManifold in
/-- **The Chebyshev-threaded basis of the skein algebra of a surface**: proof of
`Skein.exists_basis_skein_threadedDiagram`.

Route: the basis of simple diagrams of the skein algebra, quoted by the source from Bullock, Hoste
and Przytycki, and Przytycki, is `Skein.exists_basis_curveClass_smoothMulticurveClass`, an instance
of Przytycki's theorem `Skein.Fibred.exists_basis_mk_of_isSectioned`; the basis of powers of the
core of the annulus and its change to the Chebyshev polynomials, which the source states for the
annulus, are used for all curves of a diagram at once, as
`Skein.ThreadedBasis.exists_basis_prod_aeval_C`; the commutation of disjoint curves is
`Skein.ThreadedDiagram.commute_curveClass`, and the independence of the order of the factors is
`Skein.ThreadedDiagram.skein_eq_of_range_eq`. Departures: the source gives no proof; the classes of
the curves are those of `Skein.curveClass`, with the vertical framing; the passage from simple
diagrams to primitive diagrams with multiplicities is proved through the classes in the skein
algebra (`Skein.ThreadedDiagram.exists_basis_skein`): parallel curves have the same class
(`Skein.curveClass_eq_of_coboundSmoothAnnulus`), the class of a multicurve is a monomial in a
primitive family (`Skein.exists_primitive_family_of_isSmoothMulticurve`), and the parallel copies of
a primitive diagram in annuli around its curves recover the diagram up to isotopy
(`Skein.exists_isotopy_of_smoothIsotopic_pushoff`); since all the integers are at least `1`, the
polynomial `T_0 = 2` does not occur and neither the invertibility of `2` nor the finiteness of the
surface is used, only that the ring is not trivial. -/
theorem exists_basis_skein_threadedDiagram_proved
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (_hF : CompactSpace F ∨ Surface.IsFiniteType F)
    (o : Manifold.Orientation (𝓡∂ 2) F)
    {D : Type*} [CommRing D] [IsDomain D] (_h2 : IsUnit (2 : D)) (ζ : Dˣ) :
    (∀ (w : ThreadedDiagram F) (i j : Fin w.n),
        Commute (curveClass o D ζ (Set.range (w.curves i)))
          (curveClass o D ζ (Set.range (w.curves j)))) ∧
      (∀ (w w' : ThreadedDiagram F) (σ : Fin w.n ≃ Fin w'.n),
        (∀ i, Set.range (w.curves i) = Set.range (w'.curves (σ i)) ∧
          w'.colour (σ i) = w.colour i) →
        w.skein o D ζ = w'.skein o D ζ) ∧
      ∃ b : Module.Basis
          (Quot fun w w' : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i} => w.1.IsotopicB w'.1)
          D (SkeinModule (thickenedOrientation o) D ζ),
        ∀ w, b (Quot.mk _ w) = w.1.skein o D ζ := by
  refine ⟨fun w i j => ?_, fun w w' σ h => ThreadedDiagram.skein_eq_of_range_eq o D ζ σ h,
    ThreadedDiagram.exists_basis_skein o D ζ⟩
  by_cases hij : i = j
  · rw [hij]
  · exact ThreadedDiagram.commute_curveClass o D ζ w hij

end Skein
