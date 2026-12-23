/-
The Kauffman bracket skein module of an `I`-bundle over a surface: proof.
-/
import Canon.Skein.IBundle.Statements
import Canon.Lemmas.Skein.Fibred.SectionedBasis

/-!
# The skein module of an `I`-bundle over a surface: proof

The proof follows Przytycki's: the projection of the `I`-bundle onto the surface turns framed
links into link diagrams on the surface.

* *Spanning* (`Skein.Fibred.span_range_mk_eq_top`).  A framed link is moved into general
  position with respect to the projection; the skein relation at the crossings of its shadow
  expresses it through framed links whose shadows have no crossings, which can be moved into
  the zero section; a component whose shadow bounds a disc is removed, and the framing is
  changed at the cost of a power of `-A³`.
* *Independence* (`Skein.Fibred.exists_linearMap_shadow`).  The diagram of a framed link in
  general position, with the power of `-A³` read off from its framing, does not depend on the
  position of the link by the Reidemeister moves, and satisfies the Kauffman relations; it
  defines a linear map from the skein module of `M` to the module of link diagrams of the
  surface.  This module is free on the isotopy classes of diagrams without crossings and without
  trivial loops (`Skein.exists_basis_loopSkein_smoothMulticurveClass`), and the map sends the
  chosen framed links to unit multiples of the basis vectors.

The two steps are assembled in `Skein.Fibred.exists_basis_mk_of_isSectioned`, for any fibred
smooth map onto a surface with a smooth section which preserves interior points; the projection
of an `I`-bundle with its zero section is such a map.
-/

open scoped Manifold ContDiff

namespace Skein

open Surface Skein.Fibred SurfaceDiagram

/-- **Przytycki's theorem on the skein module of an `I`-bundle over a surface**: proof of
`Skein.skeinModule_iBundle_basis`.

Route: Lemma 3.3 (the diagrams without crossings and trivial components are a basis of the skein
space of diagrams) is `Skein.exists_basis_loopSkein_smoothMulticurveClass`; Lemma 3.5 (the moves
R̄1, R̄2, R̄3 in the skein space of diagrams) is `Skein.LoopSkein.mk_eq_of_kink`,
`Skein.LoopSkein.mk_eq_of_graphs_of_over` and `Skein.LoopSkein.mk_eq_of_isTripleCrossing`;
Proposition 3.6 (Reidemeister's theorem for framed link diagrams, with Hudson's Corollary 6.3) is
used in the direction from isotopy to moves, as `Skein.Fibred.IsGermFamily.isValue_eq`, over the
fragmentation `Skein.Fibred.exists_chain_local_of_isBandGerm` and the three events
`Skein.Fibred.localEq_of_isTangencyEvent`, `Skein.Fibred.localEq_of_isTripleEvent`,
`Skein.Fibred.localEq_of_isCuspEvent`; the map `h` of the proof is
`Skein.Fibred.exists_linearMap_shadow`, and the generation is `Skein.Fibred.span_range_mk_eq_top`,
all assembled, for any fibred smooth map with a smooth section preserving interior points, in
`Skein.Fibred.exists_basis_mk_of_isSectioned`.

Departures: the module of annuli and Möbius bands over a ring with a square root of `-A` (Definition
3.4) and the map `g` are not used, since framed links are annuli: `h` is defined on the skein module
itself and multiplies by `-A³` to half the total number of half-twists of the bands against the
blackboard framings of their shadows, rounded down (the parity of this number does not change along
isotopies), and independence follows from the values of `h` on the chosen framed links; isotopies
are smooth, not piecewise linear, and the fragmentation is proved directly; links in the surface are
smooth multicurves up to smooth isotopy of the surface, a trivial component being one which bounds a
smooth disc. -/
theorem skeinModule_iBundle_basis_proved
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (hE : Module.finrank ℝ E = 3)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation I M) (p : M → F) (s : F → M)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (R : Type*) [CommRing R] (A : Rˣ) :
    (∃ L : Surface.SmoothMulticurveClass F → FramedLink I M,
        ∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) ∧
      ∀ L : Surface.SmoothMulticurveClass F → FramedLink I M,
        (∀ c, ∃ C ∈ c, (L c).IsFramingOf (s '' C)) →
        ∃ b : Module.Basis (Surface.SmoothMulticurveClass F) R (SkeinModule o R A),
          ∀ c, b c = SkeinModule.mk o R A (L c) := by
  classical
  constructor
  · have h : ∀ c : SmoothMulticurveClass F, ∃ (C : Set F) (L : FramedLink I M), C ∈ c ∧
        L.IsFramingOf (s '' C) := fun c => by
      obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
      obtain ⟨L, hL⟩ := exists_framedLink_isFramingOf hE hps.isSectioned hC
      exact ⟨C, L, ⟨hC, rfl⟩, hL⟩
    choose C L hC hL using h
    exact ⟨L, fun c => ⟨C c, hC c, hL c⟩⟩
  · intro L hL
    exact exists_basis_mk_of_isSectioned hE hps.isSectioned o
      (isFibred_of_isIBundleWithZeroSection hE (by simp) hps o) R A hL

end Skein
