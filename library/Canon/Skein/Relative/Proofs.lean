/-
Relative skein modules of `I`-bundles over surfaces: proof.
-/
import Canon.Skein.Relative.Statements
import Canon.Lemmas.FurtherNotions.ArcFraming.Multicurve
import Canon.Lemmas.FurtherNotions.DirectedBracket.Basis
import Canon.Lemmas.FurtherNotions.Column.Bundle.Handle

/-!
# Relative skein modules of `I`-bundles over surfaces: proof

Part (a) follows Przytycki's proof, which is that of the theorem for links without boundary: the
projection of the `I`-bundle onto the surface turns relative framed links into relative link
diagrams on the surface.

* *Position of the framed points* (`Skein.free_and_basis_of_isStandardEnds`).  Framed points
  travel along the boundary through sub-arcs without changing the relative skein module up to
  a linear equivalence.  So every system of framed points may be replaced by one on the middle
  level over the boundary of the surface, in half-plane charts of the surface
  (`Skein.exists_linearEquiv_isStandardEnds`); and if the centres lie on the middle level over
  the boundary already, they stay, and the equivalence carries framings of the copy of a
  relative multicurve in the zero section to framings of the same copy
  (`Skein.exists_linearEquiv_isStandardEnds_centres`).
* *Independence* (`Skein.RelFibred.exists_linearMap_relShadow`).  The diagram of a relative
  framed link in general position, with the power of `-A³` read off from its framing, does not
  depend on the position of the link, by the Reidemeister moves, and satisfies the Kauffman
  relations; it defines a linear map from the relative skein module to the module of relative
  link diagrams of the surface, in which the diagrams without crossings and without trivial
  loops, one for each isotopy class, are linearly independent
  (`Skein.exists_linearIndependent_loopSkein_smoothRelMulticurveClass`).  The map sends the
  chosen relative framed links to unit multiples of these diagrams.  It is enough to define the
  map on the links which are flat collar bands near the framed points
  (`Skein.RelFibred.exists_linearMap_of_isCollared`).
* *Spanning* (`Skein.RelFibred.exists_framings_span_eq_top`).  A relative framed link is
  moved into general position; the skein relation at the crossings of its shadow expresses it
  through links whose shadows have no crossings, which can be moved into the zero section, and
  a closed component whose shadow bounds a disc is removed
  (`Skein.RelFibred.span_isSectionFraming_eq_top`).  Two such links over isotopic systems of
  curves have classes which differ by a power of `-A³`
  (`Skein.RelFibred.IsSectionFraming.exists_units_smul_mk_eq`).
* *Existence of framings* (`FurtherNotions.ArcFraming.exists_isRelFramingOf_zeroSection`).  Every
  relative multicurve whose end points lie under the centres of the framed points, laid into the
  zero section, is the system of the centre lines of a relative framed link: a band is drawn about
  each curve, its ends are fitted to the framed points, and it is narrowed until the bands are
  disjoint.

The halves are put together in `Skein.RelFibred.linearIndependent_and_span_of_linearMap`.  These
results are about the skein module of all links of bands which respect the directions of the framed
points, whatever their contact with the boundary (`FurtherNotions.LinkDirections.free_and_basis`).
Every band can be pushed off the boundary near its ends, so that this is the relative skein module
of the family of relative framed links, transverse to the boundary, which respect the directions
(`FurtherNotions.TransverseEnds.IsPushable.exists_linearEquiv`).

Part (b): the bundle is a product over the disc (`FurtherNotions.Column.exists_isLevelled_plane`).  The
region `M'` is the bundle with a dent under the disc, which is the bundle over the punctured surface
with a 2-handle attached along the boundary circle of the disc, and attaching this 2-handle adds
exactly the relations of sliding arcs over it
(`FurtherNotions.Column.exists_isTwoHandleAttachment_linearEquiv`).  This too is proved first for all
links of directed bands (`FurtherNotions.Column.IsColumn.exists_linearEquiv_slideQuotient`).
-/

open Set Bundle
open scoped Manifold ContDiff

namespace Skein

-- The statement is elaborated in a file of definitions, where the charted space structure of
-- the plane over itself is `chartedSpaceSelf`; it is preferred here too.
attribute [local instance 2000] chartedSpaceSelf

/-- **Relative skein modules of `I`-bundles over surfaces** (Przytycki, Theorem 3.10): proof of
`Skein.relSkeinModule_iBundle_free_basis`.

Route: part (a) is proved as Theorem 3.1, with the relative forms of the results which that proof
cites.  Lemma 3.3 (the diagrams without crossings and trivial components are independent in the
skein space of diagrams, here of the surface marked by the boundary points which are not ends) is
`Skein.exists_linearIndependent_loopSkein_smoothRelMulticurveClass`; Lemma 3.5 (the moves R̄1, R̄2,
R̄3 in the skein space of diagrams) is `Skein.LoopSkein.mk_eq_of_kink`,
`Skein.LoopSkein.mk_eq_of_graphs_of_over` and `Skein.LoopSkein.mk_eq_of_isTripleCrossing`;
Proposition 3.6 for relative links (two diagrams of one relative link differ by Reidemeister moves;
with Hudson's Corollary 6.3) is used in the direction from isotopy to moves, as
`Skein.IsRelFamily.isRelLinkValue_eq`, over the fragmentation
`Skein.Fibred.exists_chain_times_of_isBandGerm`, the step in one fibre chart
`Skein.RelFibred.IsRelGermFamily.isValueOn_eq_of_local` and the three events
`Skein.Fibred.localEq_of_isTangencyEvent`, `Skein.Fibred.localEq_of_isTripleEvent`,
`Skein.Fibred.localEq_of_isCuspEvent`; the map `h` of the proof is
`Skein.RelFibred.exists_linearMap_relShadow`, and the generation is
`Skein.RelFibred.span_isSectionFraming_eq_top`, with the framing relation
`Skein.RelFibred.IsSectionFraming.exists_units_smul_mk_eq`, all assembled in
`Skein.RelFibred.linearIndependent_and_span_of_linearMap`, and carried from the links whose bands
may touch the boundary to the transverse ones in `FurtherNotions.DirectedBracket.free_and_basis`;
Proposition 3.9(c) (the module does not depend on the position of the points), which the proof
needs, without citing it, to pass from points on the middle level over the boundary of the surface
to all points, is `Skein.exists_linearEquiv_isStandardEnds` and
`Skein.exists_linearEquiv_isStandardEnds_centres`, applied in
`Skein.free_and_basis_of_isStandardEnds`; that the relative links on the surface have framings,
which the source takes for granted, is `FurtherNotions.ArcFraming.exists_isRelFramingOf_zeroSection`.
In part (b) the 2-handle added along the boundary of the disc is
`FurtherNotions.Column.IsColumn.isTwoHandleAttachment`, with
`FurtherNotions.Column.IsColumn.nonempty_homeomorph`, and Proposition 3.9(b) (adding a 2-handle adds
only the handle-sliding relations; the proof prints 3.8(b)) is
`FurtherNotions.Column.IsColumn.exists_linearEquiv_slideQuotient` for the links whose bands may touch
the boundary and `FurtherNotions.DirectedBracket.exists_linearEquiv_slideQuotient` for the transverse
ones, both in `FurtherNotions.Column.IsColumn.exists_linearEquiv`.  Departures: as for Theorem 3.1, the
module of annuli and Möbius bands over a ring with a square root of `-A` (Definition 3.4) and the
map `g` are not used, `h` is defined on the relative skein module itself, with a factor `-A³` for
each full twist of a band against the blackboard framing of its shadow, and independence follows
from the values of `h` on the chosen framed links; isotopies are smooth, not piecewise linear, and
the fragmentation is proved directly; `h` is first defined on the links which are flat collar bands
near the framed points (`Skein.RelFibred.exists_linearMap_of_isCollared`), and such a link is in
general position when the closed framed link obtained by replacing each of its rectangles by a thin
closed band inside it is (`Skein.RelFibred.thinGerm`), so that the results on the position of closed
links apply; Propositions 3.9(b) and 3.9(c), which the source states without proof, are proved here,
3.9(c) through sub-arcs of the framed points (`Skein.exists_linearEquiv_subArc`) and for `I`-bundles
over surfaces every component of which has boundary points, 3.9(b) for this handle only, through the
complements of its cocores (`FurtherNotions.Column.IsColumn.exists_linearEquiv_diff_cocore`,
`FurtherNotions.Column.IsColumn.sub_mem_arcSlideIdeal_of_linearEquiv`), where the bundle is trivialised
over the disc (`FurtherNotions.Column.exists_isLevelled_plane`), `M'` is the part of `W` outside a dent
under the handle, and neither the genus nor the closedness of `F` is used; relative links in the
surface are smooth relative multicurves up to smooth isotopy of the surface fixing its boundary, a
trivial component being one which bounds a smooth disc. -/
theorem relSkeinModule_iBundle_free_basis_proved
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (hI : Module.finrank ℝ E = 3)
    (R : Type*) [CommRing R] (A : Rˣ)
    (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [FurtherTheory.IsSurface F]
    (W : Type*) [TopologicalSpace W] [T2Space W] [ChartedSpace H W] [IsManifold I ∞ W]
    (o : Manifold.Orientation I W) (p : W → F) (s : F → W)
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) :
    ((∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) →
      ∀ (n : ℕ) (ξ : Fin (2 * n) → ℝ → W), IsFramedPoints I univ ξ →
        let 𝓛 : Set (Set W) := {K | IsDirectedRelLink I univ ξ K}
        Module.Free R (FamilySkeinModule o univ ξ R A 𝓛) ∧
        ((∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) →
          (∃ L : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W,
            ∀ c, ∃ C ∈ c, IsRelFramingOf I univ ξ (L c) (s '' C)) ∧
          ∀ L : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W,
            (∀ c, ∃ C ∈ c, IsRelFramingOf I univ ξ (L c) (s '' C)) →
            LinearIndependent R (fun c => FamilySkeinModule.mk o univ ξ R A 𝓛 (L c)) ∧
            Submodule.span R (range fun c => FamilySkeinModule.mk o univ ξ R A 𝓛 (L c)) = ⊤)) ∧
    (∀ D : EuclideanSpace ℝ (Fin 2) → F,
      Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ D →
      let 𝓣 : Set (Trivialization unitInterval p) :=
        {e | range D ⊆ e.baseSet ∧ ContMDiffOn I ((𝓡∂ 2).prod (𝓡∂ 1)) ∞ e e.source ∧
          ContMDiffOn ((𝓡∂ 2).prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target ∧
          ∀ y ∈ e.baseSet, ((e (s y)).2 : ℝ) = 1 / 2}
      𝓣.Nonempty ∧ ∀ e ∈ 𝓣,
        let N₁ : Set W := {x | p x ∉ D '' Metric.ball 0 1}
        let h : Set W := {x | p x ∈ D '' Metric.closedBall 0 1 ∧ 3 / 4 ≤ ((e x).2 : ℝ)}
        let γ : Set W := {x | p x ∈ D '' Metric.sphere 0 1 ∧ ((e x).2 : ℝ) = 7 / 8}
        ∃ M' : Set W, IsTwoHandleAttachment I N₁ h γ M' ∧ Nonempty (M' ≃ₜ W) ∧
          ∀ (n : ℕ) (ξ : Fin (2 * n) → ℝ → W), IsFramedPoints I N₁ ξ → (∀ i, ξ i 0 ∈ range s) →
            (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
              p (ξ i t) ∈ D '' Metric.sphere 0 1 ∧ ((e (ξ i t)).2 : ℝ) < 5 / 8) →
            IsFramedPoints I M' ξ ∧
            let 𝓛 : Set (Set W) := {K | IsDirectedRelLink I N₁ ξ K}
            let 𝓛' : Set (Set W) := {K | IsDirectedRelLink I M' ξ K}
            ∃ f : (FamilySkeinModule o N₁ ξ R A 𝓛 ⧸
                  Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, IsArcSlide o N₁ h γ ξ L L' ∧
                    x = FamilySkeinModule.mk o N₁ ξ R A 𝓛 L - FamilySkeinModule.mk o N₁ ξ R A 𝓛 L'})
                ≃ₗ[R] FamilySkeinModule o M' ξ R A 𝓛',
              ∀ L ∈ 𝓛, f (Submodule.Quotient.mk (FamilySkeinModule.mk o N₁ ξ R A 𝓛 L)) =
                FamilySkeinModule.mk o M' ξ R A 𝓛' L) := by
  refine ⟨fun hF n ξ hξ => ?_, fun D hD => ⟨?_, fun e he => ?_⟩⟩
  · obtain ⟨hfree, hbasis⟩ := FurtherNotions.DirectedBracket.free_and_basis hI o hps hF R A hξ
    refine ⟨hfree, fun hc => ⟨?_, hbasis hc⟩⟩
    have hL : ∀ c : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0},
        ∃ L, ∃ C ∈ c, IsRelFramingOf I univ ξ L (s '' C) := fun c => by
      obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
      exact (FurtherNotions.ArcFraming.exists_isRelFramingOf_zeroSection hI hps hξ
        (fun i => image_subset_range _ _ (hc i)) hC).imp fun L hL => ⟨C, ⟨hC, rfl⟩, hL⟩
    exact Classical.axiomOfChoice hL
  · obtain ⟨e, he, hDe⟩ := FurtherNotions.Column.exists_isLevelled_plane hps (by simp) hD
    exact ⟨e, hDe.ge, he.contMDiffOn, he.contMDiffOn_symm, fun y hy => (he.level y hy).2⟩
  · obtain ⟨M', hatt, hhomeo, hiso⟩ := FurtherNotions.Column.exists_isTwoHandleAttachment_linearEquiv
      (by simp) hD he.1 he.2.1 he.2.2.1 o R A
    exact ⟨M', hatt, hhomeo, fun n ξ hξ _ hc => hiso (2 * n) ξ hξ hc⟩

end Skein
