import Canon.Slope.EssentialBoundarySlope
import Canon.Slope.BoundarySlopeSet.Sanity
import Canon.Lemmas.Manifold3.BoundaryParallel
import Canon.Lemmas.Slope.EssentialBoundarySlope
import Canon.Lemmas.Slope.TrefoilEssentialSlope
import Canon.Lemmas.Slope.TubeIndependence
import Canon.Lemmas.Slope.UnknotEssentialSlope

/-!
# Tests for the boundary slope of an essential surface

Isotopies of a surface into the boundary with its own boundary fixed: a set in the boundary, the
annulus `{re z = 0}` of the solid torus, which such an isotopy moves into the boundary torus, and
the spanning disc of the solid torus, which none does; what such an isotopy does to arcs and to
loops of the surface; invariance under homeomorphisms; the comparison with boundary-parallel
surfaces in the sense of product regions.

The boundary slope of an essential surface with boundary: the spanning disc of the unknot, of
slope `0`; the cabling annulus of the trefoil, of slope `6`; a meridional annulus of the exterior
of the unknot, which satisfies every condition but the last and has no slope; uniqueness of the
slope; the slope `∞`; the boundary circles bound no disc; tubes that are not canonical;
independence of the tube in the 3-sphere; and the comparison with the boundary slopes of a knot
defined through incompressible and boundary-incompressible surfaces.
-/

namespace Knot.EssentialBoundarySlope.Sanity

open scoped Manifold ContDiff
open Set Metric Topology unitInterval

/-! ### Isotopies into the boundary with the boundary fixed -/

section Isotopy

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- Example: a set of boundary points is isotopic into the boundary, by the constant isotopy. -/
theorem subset_boundary_isIsotopicIntoBoundaryRelBoundary (F : Set M)
    (hF : F ⊆ TopManifold.boundary 3 M) : Manifold3.IsIsotopicIntoBoundaryRelBoundary F :=
  ⟨fun p => p.1, continuous_subtype_val.comp continuous_fst, fun _ => IsEmbedding.subtypeVal,
    fun _ => rfl, fun _ _ _ => rfl, fun x => hF x.2⟩

/-- Example: the annulus `{re z = 0}` of the solid torus `D² × S¹`, the product of a diameter with
the circle, is isotopic into the boundary torus with its two boundary circles fixed. -/
theorem diameterAnnulus_isIsotopicIntoBoundaryRelBoundary :
    Manifold3.IsIsotopicIntoBoundaryRelBoundary Manifold3.BoundaryArcs.diameterAnnulus :=
  Manifold3.BoundaryArcs.isIsotopicIntoBoundaryRelBoundary_diameterAnnulus

/-- Non-example: the spanning disc `D² × {1}` of the solid torus is not isotopic into the boundary
torus with its boundary circle fixed. -/
theorem spanningDisc_not_isIsotopicIntoBoundaryRelBoundary :
    ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary Manifold3.SolidTorus.spanningDisc :=
  Manifold3.SolidTorus.not_isIsotopicIntoBoundaryRelBoundary_spanningDisc

/-- Such an isotopy pushes every arc of the surface between boundary points of the surface into
the boundary of the ambient space, end points fixed. -/
theorem exists_homotopic_of_isIsotopicIntoBoundaryRelBoundary (F : Set M)
    (h : Manifold3.IsIsotopicIntoBoundaryRelBoundary F) (x y : F) (α : Path x y)
    (hx : x ∈ TopManifold.boundary 2 F) (hy : y ∈ TopManifold.boundary 2 F) :
    ∃ β : Path (x : M) (y : M), range β ⊆ TopManifold.boundary 3 M ∧
      (α.map continuous_subtype_val).Homotopic β :=
  h.exists_homotopic α hx hy

/-- Such an isotopy makes every loop of boundary points of the surface that is null-homotopic in
the surface null-homotopic in the boundary of the ambient space. -/
theorem nullhomotopic_of_isIsotopicIntoBoundaryRelBoundary (F : Set M)
    (h : Manifold3.IsIsotopicIntoBoundaryRelBoundary F) (c : C(Circle, F))
    (hc : ∀ u, c u ∈ TopManifold.boundary 2 F) (hnull : c.Nullhomotopic)
    (γ : C(Circle, TopManifold.boundary 3 M)) (hγ : ∀ u, (γ u : M) = c u) :
    γ.Nullhomotopic :=
  h.nullhomotopic rfl c hc hnull γ hγ

/-- The condition is invariant under homeomorphisms of the ambient space. -/
theorem isIsotopicIntoBoundaryRelBoundary_image_iff (e : M ≃ₜ N) (F : Set M) :
    Manifold3.IsIsotopicIntoBoundaryRelBoundary (e '' F) ↔
      Manifold3.IsIsotopicIntoBoundaryRelBoundary F :=
  Manifold3.isIsotopicIntoBoundaryRelBoundary_image_iff e

/-- An annulus with a product neighbourhood is not isotopic into the boundary with its boundary
fixed if an arc across it cannot be pushed into the boundary. -/
theorem range_annulus_not_isIsotopicIntoBoundaryRelBoundary (c : (Circle × I) × ℝ → M)
    (hc : IsOpenEmbedding c) (z₀ : Circle)
    (H : ∀ β : Path (c ((z₀, 0), 0)) (c ((z₀, 1), 0)),
      range β ⊆ TopManifold.boundary 3 M →
        ¬ (Manifold3.annulusArc hc.continuous z₀).Homotopic β) :
    ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary (range fun y : Circle × I => c (y, 0)) :=
  Manifold3.not_isIsotopicIntoBoundaryRelBoundary_range_annulus hc z₀ H

/-- Comparison with product regions: the annulus `{re z = 0}` of the solid torus is
boundary-parallel in the sense of `Manifold3.IsBoundaryParallel`, where the boundary slides in
the boundary torus, and it is isotopic into the boundary with its boundary fixed. -/
theorem diameterAnnulus_isBoundaryParallel_and_isIsotopic :
    Manifold3.IsBoundaryParallel Manifold3.BoundaryArcs.diameterAnnulus ∧
      Manifold3.IsIsotopicIntoBoundaryRelBoundary Manifold3.BoundaryArcs.diameterAnnulus :=
  ⟨Manifold3.BoundaryArcs.isBoundaryParallel_diameterAnnulus,
    Manifold3.BoundaryArcs.isIsotopicIntoBoundaryRelBoundary_diameterAnnulus⟩

/-- Comparison with product regions: the spanning disc of the solid torus is neither
boundary-parallel in the sense of `Manifold3.IsBoundaryParallel` nor isotopic into the boundary
with its boundary fixed. -/
theorem spanningDisc_not_isBoundaryParallel_and_not_isIsotopic :
    ¬ Manifold3.IsBoundaryParallel Manifold3.SolidTorus.spanningDisc ∧
      ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary Manifold3.SolidTorus.spanningDisc :=
  ⟨fun h => Manifold3.SolidTorus.not_isBoundaryParallelRel_spanningDisc
      ((Manifold3.isBoundaryParallel_iff_of_boundary_eq TopManifold.boundary_solidTorus).1 h),
    Manifold3.SolidTorus.not_isIsotopicIntoBoundaryRelBoundary_spanningDisc⟩

end Isotopy

/-! ### The boundary slope of an essential surface -/

section Slope

/-- Example: the spanning disc of the unknot, in the exterior of the standard tube of the great
circle of the 3-sphere, is an essential surface with boundary, of boundary slope `0`. -/
theorem spanningDisc_isBoundarySlopeOf :
    (SphereTube.tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3) SphereTube.spanningDisc
      ((0 : ℚ) : OnePoint ℚ) :=
  SphereTube.isBoundarySlopeOf_spanningDisc

/-- Value: `0` is the only boundary slope of the spanning disc of the unknot; in particular its
slope is not `∞`. -/
theorem spanningDisc_isBoundarySlopeOf_iff (s : OnePoint ℚ) :
    (SphereTube.tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3) SphereTube.spanningDisc
      s ↔ s = ((0 : ℚ) : OnePoint ℚ) :=
  SphereTube.isBoundarySlopeOf_spanningDisc_iff s

/-- Example: the cabling annulus of the trefoil `T(2, 3)`, the part of the Clifford torus in the
exterior of the zero-framed tube, is an essential surface with boundary, of boundary slope
`6`. -/
theorem cliffordAnnulus_isBoundarySlopeOf (h : Int.gcd 2 3 = 1) :
    (TorusKnotTube.tube 2 3 h (-(2 * 3))).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' cliffordTorus) ((6 : ℚ) : OnePoint ℚ) :=
  TorusKnotTube.isBoundarySlopeOf_cliffordAnnulus_two_three h

/-- Value: `6` is the only boundary slope of the cabling annulus of the trefoil; in particular
its slope is not `1/6`, the quotient of the exponent of the longitude by that of the meridian. -/
theorem cliffordAnnulus_isBoundarySlopeOf_iff (h : Int.gcd 2 3 = 1) (s : OnePoint ℚ) :
    (TorusKnotTube.tube 2 3 h (-(2 * 3))).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' cliffordTorus) s ↔ s = ((6 : ℚ) : OnePoint ℚ) :=
  TorusKnotTube.isBoundarySlopeOf_cliffordAnnulus_two_three_iff h s

/-- The annulus that the great 2-sphere `x₀ = 0` cuts out of the exterior of the unknot satisfies
every condition of an essential surface with boundary but the last: it is connected, two-sided
and injective on fundamental groups, and its boundary circles are meridians of the unknot, of
slope `1/0`; but it is isotopic into the boundary torus with its boundary fixed. -/
theorem crossSphere_conditions :
    IsConnected (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      Manifold3.IsTwoSided
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      Manifold3.IsPi1Injective
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' SphereTube.crossSphere) 1 0 ∧
      Manifold3.IsIsotopicIntoBoundaryRelBoundary
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) :=
  ⟨SphereTube.isConnected_preimage_crossSphere, SphereTube.isTwoSided_preimage_crossSphere,
    SphereTube.isPi1Injective_preimage_crossSphere, SphereTube.hasBoundarySlope_crossSphere,
    SphereTube.isIsotopicIntoBoundaryRelBoundary_preimage_crossSphere⟩

/-- Non-example: that meridional annulus of the exterior of the unknot, being parallel to the
boundary, has no boundary slope as an essential surface: not `∞`, the slope of its boundary
circles, nor any other point of `ℚ ∪ {∞}`. -/
theorem crossSphere_not_isBoundarySlopeOf (s : OnePoint ℚ) :
    ¬ (SphereTube.tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
      (Subtype.val ⁻¹' SphereTube.crossSphere) s :=
  SphereTube.not_isBoundarySlopeOf_crossSphere s

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) M 1}

/-- The boundary slope of an essential surface is unique: it depends neither on the boundary
circle chosen nor on the direction in which the circle is run through. -/
theorem isBoundarySlopeOf_unique [T2Space M] (T : Tube K) (o : Manifold.Orientation (𝓡 3) M)
    (F : Set ↥T.exterior) (s s' : OnePoint ℚ) (h : T.IsBoundarySlopeOf o F s)
    (h' : T.IsBoundarySlopeOf o F s') : s = s' :=
  h.unique h'

/-- Value: if the boundary circles of a surface are in the class of `pµ + qλ`, the boundary slope
of the surface as an essential surface can only be the quotient `p/q` of the exponent of the
meridian by that of the longitude. -/
theorem isBoundarySlopeOf_iff_of_hasBoundarySlope [T2Space M] (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) M) (F : Set ↥T.exterior) (p q : ℤ)
    (hF : T.HasBoundarySlope o F p q) (s : OnePoint ℚ) :
    T.IsBoundarySlopeOf o F s ↔ IsConnected F ∧ Manifold3.IsTwoSided F ∧
      Manifold3.IsPi1Injective F ∧ ¬ Manifold3.IsIsotopicIntoBoundaryRelBoundary F ∧
        s = Slope.ofPair p q :=
  Tube.isBoundarySlopeOf_iff_of_hasBoundarySlope hF

/-- Value: the boundary slope of an essential surface is `∞` exactly when its boundary circles
are meridians of the knot. -/
theorem isBoundarySlopeOf_eq_infty_iff [T2Space M] (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) M) (F : Set ↥T.exterior) (s : OnePoint ℚ)
    (h : T.IsBoundarySlopeOf o F s) : s = OnePoint.infty ↔ T.HasBoundarySlope o F 1 0 :=
  h.eq_infty_iff

/-- An essential surface with a boundary slope is properly embedded, connected, two-sided and
injective on fundamental groups, and the tube in which its slope is read is zero-framed and
preserves orientation. -/
theorem isBoundarySlopeOf_properties (T : Tube K) (o : Manifold.Orientation (𝓡 3) M)
    (F : Set ↥T.exterior) (s : OnePoint ℚ) (h : T.IsBoundarySlopeOf o F s) :
    TopManifold.IsProperSubmanifold 3 2 F ∧ IsConnected F ∧ Manifold3.IsTwoSided F ∧
      Manifold3.IsPi1Injective F ∧ T.IsZeroFramed ∧ T.PreservesOrientation o := by
  obtain ⟨a, b, hab, -⟩ := h.exists_hasBoundarySlope
  exact ⟨hab.isProperSubmanifold, h.isConnected, h.isTwoSided, h.isPi1Injective,
    hab.isZeroFramed, hab.preservesOrientation⟩

/-- The boundary of an essential surface with a boundary slope is not empty, and none of its
components bounds a disc in the boundary torus: in the angular coordinates
`(u, w) ↦ T 0 (arg u, w)` of the torus each component is the image of an embedded circle of
`Circle × Circle` that bounds no disc. -/
theorem isBoundarySlopeOf_boundary (T : Tube K) (o : Manifold.Orientation (𝓡 3) M)
    (F : Set ↥T.exterior) (s : OnePoint ℚ) (h : T.IsBoundarySlopeOf o F s) :
    (Subtype.val '' F ∩ T.boundaryTorus 0).Nonempty ∧
      ∀ x ∈ Subtype.val '' F ∩ T.boundaryTorus 0,
        ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
          (range fun u : Circle => T 0 (Complex.arg ((γ u).1 : ℂ), ((γ u).2 : ℂ))) =
            connectedComponentIn (Subtype.val '' F ∩ T.boundaryTorus 0) x ∧
          ¬ Surface.BoundsDisk (range γ) :=
  h.exists_loop_not_boundsDisk

/-- Non-example: in the exterior of a tube of the great circle with a non-zero number of twists
no surface has a boundary slope as an essential surface: the parallel of the tube is not the
longitude. -/
theorem not_isBoundarySlopeOf_tube (k : ℤ) (hk : k ≠ 0) (F : Set ↥(SphereTube.tube k).exterior)
    (s : OnePoint ℚ) :
    ¬ (SphereTube.tube k).IsBoundarySlopeOf (Manifold.sphereOrientation 3) F s := fun h => by
  obtain ⟨a, b, hab, -⟩ := h.exists_hasBoundarySlope
  exact SphereTube.not_hasBoundarySlope_tube hk F b a hab

/-- Non-example: in the exterior of the conjugate of a standard tube of the great circle, which
reverses orientation, no surface has a boundary slope as an essential surface. -/
theorem not_isBoundarySlopeOf_conj_tube (k : ℤ) (F : Set ↥(SphereTube.tube k).conj.exterior)
    (s : OnePoint ℚ) :
    ¬ (SphereTube.tube k).conj.IsBoundarySlopeOf (Manifold.sphereOrientation 3) F s :=
  fun h => by
    obtain ⟨a, b, hab, -⟩ := h.exists_hasBoundarySlope
    exact SphereTube.not_hasBoundarySlope_conj_tube k F b a hab

/-- The source's setting: in the 3-sphere the boundary slope does not depend on the tubular
neighbourhood.  For two zero-framed tubes of a knot that preserve the orientation there is a
homeomorphism of the exteriors that carries every essential surface with boundary to an
essential surface with the same boundary slope. -/
theorem exists_homeomorph_exterior_isBoundarySlopeOf
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (T T' : Tube K)
    (h0 : T.IsZeroFramed) (hT : T.PreservesOrientation o) (h0' : T'.IsZeroFramed)
    (hT' : T'.PreservesOrientation o) :
    ∃ e : ↥T.exterior ≃ₜ ↥T'.exterior, ∀ (F : Set ↥T.exterior) (s : OnePoint ℚ),
      T.IsBoundarySlopeOf o F s → T'.IsBoundarySlopeOf o (e '' F) s := by
  obtain ⟨e, he⟩ := Tube.exists_homeomorph_exterior_hasBoundarySlope h0 hT h0' hT'
  exact ⟨e, fun F s h => h.image e (he F).2⟩

/-! ### Comparison with the boundary slopes of a knot -/

/-- If the boundary slope of a surface, essential in the sense of an injective surface that is
not parallel to the boundary, is `s`, and the surface is also essential in the sense of
incompressibility and boundary-incompressibility, then `s` is the quotient of a pair that is a
boundary slope of the knot in the sense of `Knot.IsBoundarySlope`. -/
theorem exists_isBoundarySlope_of_isBoundarySlopeOf (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) M) (F : Set ↥T.exterior) (s : OnePoint ℚ)
    (h : T.IsBoundarySlopeOf o F s) (hF : Manifold3.IsEssentialSurface F) :
    ∃ p q : ℤ, Knot.IsBoundarySlope o K p q ∧ s = Slope.ofPair p q :=
  h.exists_isBoundarySlope hF

/-- The two descriptions of essential surfaces agree on the spanning disc of the unknot: it is an
essential surface of boundary slope `0/1` in the sense of `Knot.Tube.IsSlopeSurface`, and its
boundary slope as an essential surface is the quotient `0/1`. -/
theorem spanningDisc_isSlopeSurface_and_isBoundarySlopeOf :
    (SphereTube.tube 0).IsSlopeSurface (Manifold.sphereOrientation 3) SphereTube.spanningDisc
        0 1 ∧
      (SphereTube.tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
        SphereTube.spanningDisc (Slope.ofPair 0 1) :=
  ⟨SphereTube.isSlopeSurface_spanningDisc,
    (Tube.isBoundarySlopeOf_iff_of_hasBoundarySlope SphereTube.hasBoundarySlope_spanningDisc).2
      ⟨SphereTube.isConnected_spanningDisc, SphereTube.isTwoSided_spanningDisc,
        SphereTube.isPi1Injective_spanningDisc,
        SphereTube.not_isIsotopicIntoBoundaryRelBoundary_spanningDisc, rfl⟩⟩

/-- The two descriptions agree on the cabling annulus of the trefoil: it is an essential surface
of boundary slope `6/1` in the sense of `Knot.Tube.IsSlopeSurface`, and its boundary slope as an
essential surface is the quotient `6/1`. -/
theorem cliffordAnnulus_isSlopeSurface_and_isBoundarySlopeOf (h : Int.gcd 2 3 = 1) :
    (TorusKnotTube.tube 2 3 h (-(2 * 3))).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) 6 1 ∧
      (TorusKnotTube.tube 2 3 h (-(2 * 3))).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' cliffordTorus) (Slope.ofPair 6 1) := by
  have h1 := (TorusKnotTube.isSlopeSurface_cliffordAnnulus_two_three_iff h 6 1).2
    (Or.inl ⟨rfl, rfl⟩)
  have h6 : Slope.ofPair 6 1 = ((6 : ℚ) : OnePoint ℚ) := by simp [Slope.ofPair]
  exact ⟨h1, h6 ▸ TorusKnotTube.isBoundarySlopeOf_cliffordAnnulus_two_three h⟩

/-- The two descriptions agree on the meridional annulus of the exterior of the unknot: it is not
an essential surface of any boundary slope in the sense of `Knot.Tube.IsSlopeSurface`, and it has
no boundary slope as an essential surface. -/
theorem crossSphere_not_isSlopeSurface_and_not_isBoundarySlopeOf (p q : ℤ) (s : OnePoint ℚ) :
    ¬ (SphereTube.tube 0).IsSlopeSurface (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' SphereTube.crossSphere) p q ∧
      ¬ (SphereTube.tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' SphereTube.crossSphere) s :=
  ⟨SphereTube.not_isSlopeSurface_crossSphere p q, SphereTube.not_isBoundarySlopeOf_crossSphere s⟩

/-- Link with the set `Knot.boundarySlopes` of boundary slopes of a knot of the 3-sphere: the
boundary slope of a surface that is essential in both senses, injective and not parallel to the
boundary as here, incompressible and boundary-incompressible as there, is a point of that set. -/
theorem mem_boundarySlopes_of_isBoundarySlopeOf
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (F : Set ↥T.exterior) (s : OnePoint ℚ)
    (h : T.IsBoundarySlopeOf (Manifold.sphereOrientation 3) F s)
    (hF : Manifold3.IsEssentialSurface F) : s ∈ Knot.boundarySlopes K := by
  obtain ⟨p, q, hpq, rfl⟩ := h.exists_isBoundarySlope hF
  exact (Knot.BoundarySlopeSet.Sanity.ofPair_mem_boundarySlopes_iff K p q hpq.1).2 hpq

/-- The two notions agree on the unknot: the slope `0` of its spanning disc, an essential surface
in the sense of this module, is the only point of `Knot.boundarySlopes`. -/
theorem spanningDisc_slope_mem_boundarySlopes :
    (SphereTube.tube 0).IsBoundarySlopeOf (Manifold.sphereOrientation 3)
        SphereTube.spanningDisc (Slope.ofPair 0 1) ∧
      Knot.boundarySlopes SphereTube.greatCircle = {Slope.ofPair 0 1} := by
  refine ⟨spanningDisc_isSlopeSurface_and_isBoundarySlopeOf.2, ?_⟩
  rw [Knot.BoundarySlopeSet.Sanity.boundarySlopes_greatCircle]
  simp [Slope.ofPair]

end Slope

end Knot.EssentialBoundarySlope.Sanity
