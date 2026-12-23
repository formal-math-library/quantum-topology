/-
Tests of essential surfaces of a given slope and of the ratio `χ / (|∂S| b)`.
-/
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Surface.BoundaryComponents.Sanity
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.TubeExteriorBoundary
import Canon.Lemmas.Manifold3.MoebiusCircle
import Canon.Lemmas.Slope.BoundarySlope
import Canon.Lemmas.Slope.SphereComponents
import Canon.Lemmas.Slope.SphereFree
import Canon.Lemmas.Slope.SurfaceModels
import Canon.Lemmas.Slope.SurfaceRatioBound
import Canon.Lemmas.Slope.TrefoilAnnulus
import Canon.Lemmas.Slope.TrefoilMoebiusBand
import Canon.Lemmas.Slope.TwistedAnnulus
import Canon.Lemmas.Slope.UnknotAnnulus
import Canon.Lemmas.Slope.UnknotMoebiusBand
import Canon.Lemmas.Slope.UnknotSlope
import Canon.Lemmas.Slope.UnknotSlopes
import Canon.Lemmas.Slope.UnreducedDegree
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.TopManifold.Corner
import Canon.Published3.Manifold3.EssentialAnnulus.Sanity

/-!
# Tests of essential surfaces of slope `a/b` and of the ratio `χ(S) / (|∂S| b)`

Essential surfaces of a given slope: the spanning disc of the unknot, of slope `0/1` and of no
other; the cabling annulus of the trefoil `T(2, 3)`, of slope `6/1` and of no other; the Möbius
band bounded by the trefoil, which is one-sided, of the same slope; the Möbius band bounded by the
unknot, which is one-sided and not essential; annuli of the exterior of the unknot that are
incompressible and not essential, of infinite or of finite slope; annuli parallel into the boundary
torus, for every knot; the spanning disc of the unknot beside a small sphere, which has a sphere
component; tubes that are not zero-framed or reverse orientation, in which no slope is read;
surfaces without boundary; the uniqueness of the slope, which is a boundary slope of the knot; and
the boundary circles of such a surface, which are its components on the boundary torus.

The ratio: its values for the disc, the annulus, the Möbius band and the plane, its invariance under
homeomorphisms, its dependence on `b`, its bound `1` for essential surfaces of slope `a/b`, and its
values `1` for the spanning disc of the unknot and `0` for the cabling annulus and the Möbius band
of the trefoil, which are twice the linear terms of the highest degrees `(n - 1) / 2` and
`3 / 2 * n ^ 2 - 3 / 2` of the coloured Jones polynomials of the two knots, as the strong slope
conjecture asks.
-/

namespace Knot

open scoped Manifold
open Set

/-! ### Essential surfaces of a given slope -/

/-- Example: the spanning disc of the unknot is an essential surface of slope `0/1` in the
exterior of the standard tube of the great circle. -/
theorem isEssentialSurfaceOfSlope_spanningDisc :
    IsEssentialSurfaceOfSlope (SphereTube.tube 0) SphereTube.spanningDisc 0 1 := by
  have h := SphereTube.isSlopeSurface_spanningDisc
  have : ConnectedSpace ↥SphereTube.spanningDisc :=
    isConnected_iff_connectedSpace.1 SphereTube.isConnected_spanningDisc
  exact ⟨one_pos, by decide, h.isEssentialSurface, h.hasBoundarySlope.isEmpty_homeomorph_sphere,
    h.hasBoundarySlope⟩

/-- Value: the spanning disc of the unknot has the slope `0/1` and no other; in particular its
slope is not written `0/(-1)`, and it is not the slope `1/0` of the meridian. -/
theorem isEssentialSurfaceOfSlope_spanningDisc_iff (a b : ℤ) :
    IsEssentialSurfaceOfSlope (SphereTube.tube 0) SphereTube.spanningDisc a b ↔
      a = 0 ∧ b = 1 := by
  constructor
  · rintro ⟨hb, -, h1, -, h2⟩
    obtain ⟨ha, hb' | hb'⟩ := (SphereTube.isSlopeSurface_spanningDisc_iff a b).1 ⟨h1, h2⟩
    · exact ⟨ha, hb'⟩
    · omega
  · rintro ⟨rfl, rfl⟩
    exact isEssentialSurfaceOfSlope_spanningDisc

/-- Example: the cabling annulus of the trefoil `T(2, 3)`, the part of the Clifford torus in the
exterior of the zero-framed tube of the knot, is an essential surface of slope `6/1`. -/
theorem isEssentialSurfaceOfSlope_cliffordAnnulus :
    IsEssentialSurfaceOfSlope (TorusKnotTube.tube 2 3 (by decide) (-(2 * 3)))
      (Subtype.val ⁻¹' cliffordTorus) 6 1 := by
  have h := (TorusKnotTube.isSlopeSurface_cliffordAnnulus_two_three_iff (by decide) 6 1).2
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨e⟩ := TorusKnotTube.nonempty_homeomorph_cliffordAnnulus (by decide)
  have := e.surjective.connectedSpace e.continuous
  exact ⟨one_pos, by decide, h.isEssentialSurface, h.hasBoundarySlope.isEmpty_homeomorph_sphere,
    h.hasBoundarySlope⟩

/-- Value: the cabling annulus of the trefoil `T(2, 3)` has the slope `6/1` and no other; in
particular not the slope `-6/1` of the cabling annulus of the mirror image. -/
theorem isEssentialSurfaceOfSlope_cliffordAnnulus_iff (a b : ℤ) :
    IsEssentialSurfaceOfSlope (TorusKnotTube.tube 2 3 (by decide) (-(2 * 3)))
        (Subtype.val ⁻¹' cliffordTorus) a b ↔ a = 6 ∧ b = 1 := by
  constructor
  · rintro ⟨hb, -, h1, -, h2⟩
    rcases (TorusKnotTube.isSlopeSurface_cliffordAnnulus_two_three_iff (by decide) a b).1
      ⟨h1, h2⟩ with h | h
    · exact h
    · omega
  · rintro ⟨rfl, rfl⟩
    exact isEssentialSurfaceOfSlope_cliffordAnnulus

/-- Non-example: a surface that is not essential.  The annulus cut out of the exterior of the
unknot by a great 2-sphere that crosses the great circle is properly embedded and two-sided,
every loop on it that bounds a disc of the exterior bounds a disc on it, and its boundary
circles are meridians; but it is not boundary-incompressible, and it is not an essential surface
of any slope. -/
theorem not_isEssentialSurfaceOfSlope_crossSphere (a b : ℤ) :
    Manifold3.IsProperlyEmbeddedSurface
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      Manifold3.IsTwoSided
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      Manifold3.IsLoopIncompressible
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      ¬ Manifold3.IsEssentialSurface
        (Subtype.val ⁻¹' SphereTube.crossSphere : Set ↥(SphereTube.tube 0).exterior) ∧
      ¬ IsEssentialSurfaceOfSlope (SphereTube.tube 0)
        (Subtype.val ⁻¹' SphereTube.crossSphere) a b :=
  ⟨SphereTube.isProperSubmanifold_preimage_crossSphere,
    SphereTube.isTwoSided_preimage_crossSphere,
    SphereTube.isLoopIncompressible_preimage_crossSphere,
    SphereTube.not_isEssentialSurface_preimage_crossSphere,
    fun h => SphereTube.not_isEssentialSurface_preimage_crossSphere h.2.2.1⟩

/-- Non-example: an incompressible annulus of finite slope.  The torus `Re (z₁ z₂) = 0` cuts the
exterior of the unknot in an annulus whose boundary circles have slope `-1/1` and which satisfies
the loop condition; it is parallel into the boundary, and it is not an essential surface of
slope `-1/1`. -/
theorem not_isEssentialSurfaceOfSlope_twistedAnnulus :
    (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
        SphereTube.twistedAnnulus (-1) 1 ∧
      Manifold3.IsLoopIncompressible SphereTube.twistedAnnulus ∧
      ¬ IsEssentialSurfaceOfSlope (SphereTube.tube 0) SphereTube.twistedAnnulus (-1) 1 :=
  ⟨SphereTube.hasBoundarySlope_twistedAnnulus, SphereTube.isLoopIncompressible_twistedAnnulus,
    fun h => SphereTube.not_isEssentialSurface_twistedAnnulus h.2.2.1⟩

/-- Non-example: a one-sided surface that is not essential.  The great circle bounds a Möbius band;
in the exterior of the great circle this band is one-sided, its boundary circle has slope `2/1`, and
its fundamental group embeds in that of the exterior.  But the boundary of a tubular neighbourhood
of it is parallel into the boundary torus, and the band is not an essential surface of any slope. -/
theorem not_isEssentialSurfaceOfSlope_torusLinkBand (a b : ℤ) :
    ¬ Manifold3.IsTwoSided (Subtype.val ⁻¹' torusLinkBand 1 : Set ↥(SphereTube.tube 0).exterior) ∧
      (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3)
        (Subtype.val ⁻¹' torusLinkBand 1) 2 1 ∧
      Manifold3.IsPi1Injective
        (Subtype.val ⁻¹' torusLinkBand 1 : Set ↥(SphereTube.tube 0).exterior) ∧
      ¬ IsEssentialSurfaceOfSlope (SphereTube.tube 0) (Subtype.val ⁻¹' torusLinkBand 1) a b := by
  refine ⟨SphereTube.not_isTwoSided_torusLinkBand, SphereTube.hasBoundarySlope_torusLinkBand,
    SphereTube.isPi1Injective_torusLinkBand, fun h => ?_⟩
  have h1 := SphereTube.eq_zero_of_isSlopeSurface (SphereTube.tube 0)
    ⟨h.2.2.1, SphereTube.hasBoundarySlope_torusLinkBand⟩
  exact two_ne_zero h1

/-- Non-example: the slope is read against the longitude.  In the exterior of a tube of the
great circle with a non-zero number `k` of twists, whose parallel is not the longitude, no set is
an essential surface of a given slope. -/
theorem not_isEssentialSurfaceOfSlope_twisted_tube (k : ℤ) (hk : k ≠ 0)
    (S : Set ↥(SphereTube.tube k).exterior) (a b : ℤ) :
    ¬ IsEssentialSurfaceOfSlope (SphereTube.tube k) S a b := fun h =>
  SphereTube.not_hasBoundarySlope_tube hk S a b h.2.2.2.2

/-- Non-example: the slope is read against the meridian of the oriented sphere.  In the exterior
of the conjugate `(t, w) ↦ T 0 (t, conj w)` of a standard tube of the great circle, which
reverses orientation, no set is an essential surface of a given slope. -/
theorem not_isEssentialSurfaceOfSlope_conj_tube (k : ℤ)
    (S : Set ↥(SphereTube.tube k).conj.exterior) (a b : ℤ) :
    ¬ IsEssentialSurfaceOfSlope (SphereTube.tube k).conj S a b := fun h =>
  SphereTube.not_hasBoundarySlope_conj_tube k S a b h.2.2.2.2

/-- Non-example: a surface with a sphere component.  The spanning disc of the unknot and a small
sphere beside it form a surface of the exterior of boundary slope `0/1` which is essential in the
sense of `Manifold3.IsEssentialSurface`, where spheres are admitted.  It has Euler characteristic
`3` and one boundary circle, and it is not an essential surface of slope `0/1`. -/
theorem exists_not_isEssentialSurfaceOfSlope_ratio_three :
    ∃ S : Set ↥(SphereTube.tube 0).exterior, Manifold3.IsEssentialSurface S ∧
      (SphereTube.tube 0).HasBoundarySlope (Manifold.sphereOrientation 3) S 0 1 ∧
      eulerSlopeRatio ↥S 1 = 3 ∧ ¬ IsEssentialSurfaceOfSlope (SphereTube.tube 0) S 0 1 := by
  obtain ⟨S, hS, hr⟩ := SphereTube.exists_isSlopeSurface_ratio_three
  exact ⟨S, hS.1, hS.2, hr, fun h => absurd (hr.symm.trans_le (eulerSlopeRatio_le_one h))
    (by norm_num)⟩

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Non-example: a boundary-parallel annulus, whatever the knot and the slope.  An arc across it can
be pushed into the boundary torus, but not inside the annulus into the boundary circles. -/
theorem not_isEssentialSurfaceOfSlope_of_isBoundaryParallel (T : Tube K) {S : Set ↥T.exterior}
    (e : ↥S ≃ₜ Circle × unitInterval) (hS : Manifold3.IsTwoSided S)
    (h : Manifold3.IsBoundaryParallel S) (a b : ℤ) : ¬ IsEssentialSurfaceOfSlope T S a b :=
  fun h' => Published3.IsEssentialAnnulus.not_isBoundaryParallel ⟨⟨e⟩, h'.2.2.1⟩ hS h

/-- Non-example: a surface without boundary, one that does not meet the boundary torus, is not
an essential surface of a given slope; in particular the empty set is not. -/
theorem not_isEssentialSurfaceOfSlope_of_inter_eq_empty (T : Tube K) (S : Set ↥T.exterior)
    (a b : ℤ) (hS : S ∩ Subtype.val ⁻¹' T.boundaryTorus 0 = ∅) :
    ¬ IsEssentialSurfaceOfSlope T S a b := fun h => by
  rw [← Set.not_nonempty_iff_eq_empty] at hS
  exact hS h.2.2.2.2.nonempty_inter

/-- Non-example: the slope of the meridian, `1/0`, and the pairs with `b < 0` are excluded: the
slope is a fraction `a/b` with `b > 0`. -/
theorem not_isEssentialSurfaceOfSlope_of_nonpos (T : Tube K) (S : Set ↥T.exterior) (a b : ℤ)
    (hb : b ≤ 0) : ¬ IsEssentialSurfaceOfSlope T S a b := fun h =>
  absurd h.1 (not_lt.2 hb)

/-- The condition `gcd(a, b) = 1` follows from the others: the set `S` is an essential surface
of slope `a/b` exactly when `b > 0`, `S` is an essential surface of boundary slope `a/b` in
the sense of `Knot.Tube.IsSlopeSurface`, whose boundary circles have the class of a coprime
pair, and no component of `S` is a 2-sphere. -/
theorem isEssentialSurfaceOfSlope_iff_isSlopeSurface (T : Tube K) (S : Set ↥T.exterior)
    (a b : ℤ) :
    IsEssentialSurfaceOfSlope T S a b ↔
      0 < b ∧ T.IsSlopeSurface (Manifold.sphereOrientation 3) S a b ∧ ∀ y : ↥S, IsEmpty
        (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨fun h => ⟨h.1, ⟨h.2.2.1, h.2.2.2.2⟩, h.2.2.2.1⟩,
    fun h => ⟨h.1, Int.isCoprime_iff_gcd_eq_one.1 h.2.1.isCoprime, h.2.1.1, h.2.2, h.2.1.2⟩⟩

/-- The tube of an essential surface of a given slope is zero-framed and preserves the
orientation of the sphere: its meridian and its parallel are the standard meridian and longitude
of the knot. -/
theorem isZeroFramed_of_isEssentialSurfaceOfSlope (T : Tube K) (S : Set ↥T.exterior) (a b : ℤ)
    (h : IsEssentialSurfaceOfSlope T S a b) :
    T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) :=
  ⟨h.2.2.2.2.isZeroFramed, h.2.2.2.2.preservesOrientation⟩

/-- An essential surface of a given slope is compact, and its boundary is not empty: it meets
the boundary torus. -/
theorem isCompact_of_isEssentialSurfaceOfSlope (T : Tube K) (S : Set ↥T.exterior) (a b : ℤ)
    (h : IsEssentialSurfaceOfSlope T S a b) :
    IsCompact S ∧ (S ∩ Subtype.val ⁻¹' T.boundaryTorus 0).Nonempty :=
  ⟨h.2.2.2.2.isCompact, h.2.2.2.2.nonempty_inter⟩

/-- The slope of an essential surface is unique: a set is an essential surface of at most one
slope `a/b` with `b > 0`. -/
theorem isEssentialSurfaceOfSlope_unique (T : Tube K) (S : Set ↥T.exterior) (a b a' b' : ℤ)
    (h : IsEssentialSurfaceOfSlope T S a b) (h' : IsEssentialSurfaceOfSlope T S a' b') :
    a' = a ∧ b' = b := by
  have hb := h.1
  have hb' := h'.1
  rcases h.2.2.2.2.eq_or_eq_neg h'.2.2.2.2 with h1 | ⟨-, h2⟩
  · exact h1
  · omega

/-- The slope of an essential surface of slope `a/b` is a boundary slope of the knot. -/
theorem isBoundarySlope_of_isEssentialSurfaceOfSlope (T : Tube K) (S : Set ↥T.exterior)
    (a b : ℤ) (h : IsEssentialSurfaceOfSlope T S a b) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K a b :=
  Tube.IsSlopeSurface.isBoundarySlope ⟨h.2.2.1, h.2.2.2.2⟩

/-- Example: a one-sided surface.  The trefoil `T(2, 3)` bounds a band with three half twists, and
the part of it in the exterior of the zero-framed tube is a Möbius band.  It is one-sided, and it is
an essential surface of slope `6/1`, and of no other slope. -/
theorem isEssentialSurfaceOfSlope_torusLinkBand_iff (a b : ℤ) :
    ¬ Manifold3.IsTwoSided (Subtype.val ⁻¹' torusLinkBand 3 :
        Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) ∧
      (IsEssentialSurfaceOfSlope (TorusKnotTube.tube 2 3 (by decide) (-(2 * 3)))
        (Subtype.val ⁻¹' torusLinkBand 3) a b ↔ a = 6 ∧ b = 1) := by
  have h : IsEssentialSurfaceOfSlope (TorusKnotTube.tube 2 3 (by decide) (-(2 * 3)))
      (Subtype.val ⁻¹' torusLinkBand 3) 6 1 := by
    obtain ⟨e⟩ := TrefoilBand.nonempty_homeomorph_moebiusBandIn
    have := isConnected_iff_connectedSpace.1 Manifold3.isConnected_moebiusBandIn_closedBall
    have := e.symm.surjective.connectedSpace e.symm.continuous
    have h := TrefoilBand.isSlopeSurface_torusLinkBand
    exact (isEssentialSurfaceOfSlope_iff_isSlopeSurface _ _ _ _).2
      ⟨one_pos, h, h.hasBoundarySlope.isEmpty_homeomorph_sphere⟩
  refine ⟨TrefoilBand.not_isTwoSided_torusLinkBand,
    fun h' => isEssentialSurfaceOfSlope_unique _ _ _ _ _ _ h h', ?_⟩
  rintro ⟨rfl, rfl⟩
  exact h

/-- Value: every essential surface of a given slope in the exterior of the unknot has the slope
`0/1`, whatever the tube. -/
theorem isEssentialSurfaceOfSlope_greatCircle (T : Tube SphereTube.greatCircle)
    (S : Set ↥T.exterior) (a b : ℤ) (h : IsEssentialSurfaceOfSlope T S a b) : a = 0 ∧ b = 1 := by
  have ha : a = 0 := SphereTube.eq_zero_of_isSlopeSurface T ⟨h.2.2.1, h.2.2.2.2⟩
  have hb := h.1
  have hco := h.2.2.2.2.isCoprime
  rw [ha] at hco
  rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hco) with h1 | h1
  · exact ⟨ha, h1⟩
  · omega

/-- The boundary circles of an essential surface of a given slope are its connected components
on the boundary torus: their number `|∂S|` is the number of connected components of the
intersection of `S` with the boundary torus of the tube. -/
theorem numBoundaryComponents_of_isEssentialSurfaceOfSlope (T : Tube K) (S : Set ↥T.exterior)
    (a b : ℤ) (h : IsEssentialSurfaceOfSlope T S a b) :
    Surface.numBoundaryComponents ↥S =
      Nat.card (ConnectedComponents ↥(S ∩ Subtype.val ⁻¹' T.boundaryTorus 0)) := by
  rw [Surface.BoundaryComponentsSanity.numBoundaryComponents_of_isProperSubmanifold
    h.2.2.2.2.isProperSubmanifold, T.boundary_exterior_knot]

/-! ### The ratio -/

open AlgebraicTopology

/-- Value: the closed disc has Euler characteristic `1` and one boundary circle, and the ratio
`1 / b`. -/
theorem eulerSlopeRatio_closedBall (b : ℤ) :
    eulerSlopeRatio (Metric.closedBall (0 : ℂ) 1) b = 1 / b := by
  unfold eulerSlopeRatio
  rw [Surface.eulerCharacteristic_closedBall_complex,
    Surface.numBoundaryComponents_closedBall_complex]
  norm_num

/-- Value: the annulus `S¹ × [0, 1]` has Euler characteristic `0` and two boundary circles, and
the ratio `0`. -/
theorem eulerSlopeRatio_annulus (b : ℤ) : eulerSlopeRatio (Circle × unitInterval) b = 0 := by
  unfold eulerSlopeRatio
  rw [EulerCharacteristicSanity.eulerCharacteristic_annulus]
  norm_num

/-- Value: the disjoint union of a disc and an annulus has Euler characteristic `1`, three
boundary circles and two components, and the ratio `1 / (3 b)`: the Euler characteristic is
divided by the number of boundary circles, not by the number of components and not left
undivided. -/
theorem eulerSlopeRatio_disc_sum_annulus (b : ℤ) :
    eulerSlopeRatio (Metric.closedBall (0 : ℂ) 1 ⊕ Circle × unitInterval) b = 1 / (3 * b) := by
  set D := Metric.closedBall (0 : ℂ) 1
  have hI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hD : ContractibleSpace D :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hU := (AlgebraicTopology.isHomologyFinite_of_contractibleSpace (X := Unit)).prod_sphere 1
  have hC : AlgebraicTopology.IsHomologyFinite Circle 3 :=
    hU.1.of_homeomorph ((Homeomorph.punitProd _).trans Circle.homeomorphEuclideanSphere.symm)
  have hA := (hC.prod_of_contractibleSpace (Y := unitInterval)).1
  have hχ := ((AlgebraicTopology.isHomologyFinite_of_contractibleSpace (X := D)).mono
    (by norm_num : 1 ≤ 3)).sum hA
  have hb : Surface.numBoundaryComponents (D ⊕ Circle × unitInterval) = 3 := by
    let C : Option Bool → Set (D ⊕ Circle × unitInterval) := fun o =>
      o.elim (Sum.inl '' {z : D | ‖(z : ℂ)‖ = 1}) fun e =>
        Set.range fun u : Circle => Sum.inr (u, if e then (1 : unitInterval) else 0)
    have hconn : ∀ o, IsConnected (C o) := by
      rintro (_ | e)
      · exact (TopManifold.boundary_complexClosedBall ▸
          TopManifold.isConnected_boundary_complexClosedBall).image _ continuous_inl.continuousOn
      · exact isConnected_range (by fun_prop)
    have hcl : ∀ o, IsClosed (C o) := by
      rintro (_ | e)
      · exact Topology.IsClosedEmbedding.inl.isClosedMap _
          (isClosed_eq (by fun_prop) continuous_const)
      · exact (isCompact_range (by fun_prop)).isClosed
    have hd : Pairwise (Function.onFun Disjoint C) := by
      rintro (_ | _ | _) (_ | _ | _) h <;> first
        | exact absurd rfl h
        | exact Set.disjoint_left.2 fun x hx hy => by
            simp only [C, Option.elim_none, Option.elim_some, Set.mem_image, Set.mem_range,
              Bool.false_eq_true, if_false, if_true] at hx hy
            obtain ⟨_, _, rfl⟩ := hx
            simp at hy
    have hbd : TopManifold.boundary 2 (D ⊕ Circle × unitInterval) = ⋃ o, C o := by
      ext (z | ⟨u, t⟩)
      · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inl,
          TopManifold.boundary_complexClosedBall]
        simp only [C, Option.exists, Option.elim_none, Option.elim_some, Set.mem_iUnion,
          Set.mem_image, Sum.inl.injEq, exists_eq_right, Set.mem_range, reduceCtorEq, exists_false,
          or_false]
        exact Iff.rfl
      · rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding Topology.IsOpenEmbedding.inr,
          TopManifold.boundary_circle_prod_unitInterval]
        simp [C, Option.exists, Bool.exists_bool, eq_comm]
    rw [Surface.BoundaryComponentsSanity.numBoundaryComponents_eq_card_of_pieces hconn hcl hd
      hbd]
    simp
  unfold eulerSlopeRatio
  rw [hb, hχ.2, AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv
      (ContractibleSpace.hequiv_unit D).some,
    EulerCharacteristicSanity.eulerCharacteristic_point,
    EulerCharacteristicSanity.eulerCharacteristic_annulus]
  norm_num

/-- The ratio of an essential surface of slope `a/b` is at most `1`, the ratio of the spanning disc
of the unknot: each component, not being a 2-sphere, has at most as large an Euler characteristic
as it has boundary circles. -/
theorem eulerSlopeRatio_le_one_of_isEssentialSurfaceOfSlope (T : Tube K) (S : Set ↥T.exterior)
    (a b : ℤ) (h : IsEssentialSurfaceOfSlope T S a b) : eulerSlopeRatio ↥S b ≤ 1 :=
  eulerSlopeRatio_le_one h

/-- Outside the domain: a surface without boundary circles, such as the plane, of Euler
characteristic `1`, has the ratio `0`; the number of boundary circles is not the number of
components of the surface. -/
theorem eulerSlopeRatio_plane (b : ℤ) : eulerSlopeRatio (EuclideanSpace ℝ (Fin 2)) b = 0 := by
  unfold eulerSlopeRatio
  rw [Surface.BoundaryComponentsSanity.numBoundaryComponents_plane]
  norm_num

/-- Outside the domain: for `b = 0` the ratio is `0`. -/
theorem eulerSlopeRatio_zero (S : Type*) [TopologicalSpace S] : eulerSlopeRatio S 0 = 0 := by
  unfold eulerSlopeRatio
  norm_num

/-- The ratio times `|∂S| b` is the Euler characteristic, when the surface has a boundary circle
and `b ≠ 0`. -/
theorem eulerSlopeRatio_mul (S : Type*) [TopologicalSpace S] (b : ℤ)
    (hS : Surface.numBoundaryComponents S ≠ 0) (hb : b ≠ 0) :
    eulerSlopeRatio S b * ((Surface.numBoundaryComponents S : ℚ) * b) =
      eulerCharacteristic S := by
  unfold eulerSlopeRatio
  have h1 : (Surface.numBoundaryComponents S : ℚ) ≠ 0 := by exact_mod_cast hS
  have h2 : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  field_simp

/-- The ratio is inversely proportional to `b`: for a positive integer `b` it is the ratio for
`b = 1`, the Euler characteristic divided by the number of boundary circles, divided by `b`. -/
theorem eulerSlopeRatio_eq_div (S : Type*) [TopologicalSpace S] (b : ℤ) :
    eulerSlopeRatio S b = eulerSlopeRatio S 1 / b := by
  unfold eulerSlopeRatio
  rw [Int.cast_one, mul_one, div_div]

/-- Homeomorphic surfaces have the same ratio. -/
theorem eulerSlopeRatio_eq_of_homeomorph {S S' : Type} [TopologicalSpace S]
    [TopologicalSpace S'] (e : S ≃ₜ S') (b : ℤ) : eulerSlopeRatio S b = eulerSlopeRatio S' b := by
  unfold eulerSlopeRatio
  rw [eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv,
    Surface.numBoundaryComponents_eq_of_homeomorph e]

/-- Value: the spanning disc of the unknot, an essential surface of slope `0/1`
(`isEssentialSurfaceOfSlope_spanningDisc`), has the ratio `χ / (|∂S| b) = 1 / (1 * 1) = 1`. -/
theorem eulerSlopeRatio_spanningDisc : eulerSlopeRatio ↥SphereTube.spanningDisc 1 = 1 := by
  unfold eulerSlopeRatio
  rw [SphereTube.eulerCharacteristic_spanningDisc, SphereTube.numBoundaryComponents_spanningDisc]
  norm_num

/-- Value: the cabling annulus of the trefoil `T(2, 3)`, an essential surface of slope `6/1`
(`isEssentialSurfaceOfSlope_cliffordAnnulus`), has the ratio `χ / (|∂S| b) = 0 / (2 * 1) = 0`,
with its two boundary circles. -/
theorem eulerSlopeRatio_cliffordAnnulus :
    eulerSlopeRatio ↥(Subtype.val ⁻¹' cliffordTorus :
      Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) 1 = 0 ∧
    Surface.numBoundaryComponents ↥(Subtype.val ⁻¹' cliffordTorus :
      Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) = 2 := by
  obtain ⟨e⟩ := TorusKnotTube.nonempty_homeomorph_cliffordAnnulus (by decide)
  rw [← eulerSlopeRatio_eq_of_homeomorph e, ← Surface.numBoundaryComponents_eq_of_homeomorph e]
  exact ⟨eulerSlopeRatio_annulus 1,
    Surface.BoundaryComponentsSanity.numBoundaryComponents_annulus⟩

/-- Value: the Möbius band bounded by the trefoil `T(2, 3)`, a one-sided essential surface of slope
`6/1` (`isEssentialSurfaceOfSlope_torusLinkBand_iff`), has Euler characteristic `0` and one boundary
circle, and the ratio `χ / (|∂S| b) = 0 / (1 * 1) = 0`, as the cabling annulus of the same slope. -/
theorem eulerSlopeRatio_torusLinkBand :
    eulerSlopeRatio ↥(Subtype.val ⁻¹' torusLinkBand 3 :
      Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) 1 = 0 ∧
    Surface.numBoundaryComponents ↥(Subtype.val ⁻¹' torusLinkBand 3 :
      Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) = 1 := by
  obtain ⟨e⟩ := TrefoilBand.nonempty_homeomorph_moebiusBandIn
  obtain ⟨e'⟩ := Manifold3.nonempty_homotopyEquiv_moebiusBandIn_circle
  rw [eulerSlopeRatio_eq_of_homeomorph e, Surface.numBoundaryComponents_eq_of_homeomorph e]
  refine ⟨?_, Manifold3.moebiusBandIn_eq _ ▸
    Surface.BoundaryComponentsSanity.numBoundaryComponents_moebiusBand⟩
  unfold eulerSlopeRatio
  rw [eulerCharacteristic_eq_of_homotopyEquiv e',
    EulerCharacteristicSanity.eulerCharacteristic_circle]
  norm_num

open LinkPoly in
/-- The strong slope conjecture for the unknot.  The highest power of `q` in the coloured Jones
polynomial `[n]` of the round circle is `a n ^ 2 + b n + c` with `4 a = 0 / 1` and
`2 b = 1`: the slope `0/1` is that of the spanning disc, an essential surface of slope `0/1`,
and `2 b` is its ratio. -/
theorem maxQDegree_coloredJones_roundCircle (o : roundCircle.Orientation) (n : ℕ) (hn : 1 ≤ n) :
    maxQDegree (toRatFunc (coloredJones roundCircle o n)) =
      (0 / 1 : ℚ) / 4 * (n : ℚ) ^ 2 + eulerSlopeRatio ↥SphereTube.spanningDisc 1 / 2 * n -
        1 / 2 := by
  rw [(Slope.qDegree_coloredJones_roundCircle o hn).1, eulerSlopeRatio_spanningDisc]
  ring

open LinkPoly Diagram in
/-- The strong slope conjecture for the trefoil, for the highest degrees.  The highest power of
`q` in the coloured Jones polynomial of colour `n` of the standard diagram of the right-handed
trefoil is `a n ^ 2 + b n + c` with `4 a = 6 / 1` and `2 b = 0`: the slope `6/1` is that of the
cabling annulus of `T(2, 3)`, an essential surface of slope `6/1`, and `2 b` is its ratio. -/
theorem maxQDegree_coloredJones_trefoilCode (n : ℕ) (hn : 1 ≤ n) :
    maxQDegree (toRatFunc (coloredJones (Example.trefoilCode false)
        (Example.trefoilCodeOrientation false) n)) =
      (6 / 1 : ℚ) / 4 * (n : ℚ) ^ 2 +
        eulerSlopeRatio ↥(Subtype.val ⁻¹' cliffordTorus :
          Set ↥(TorusKnotTube.tube 2 3 (by decide) (-(2 * 3))).exterior) 1 / 2 * n - 3 / 2 := by
  have h := Slope.two_mul_maxQDegree_coloredJones_of_isBAdequate (Example.trefoilCode false)
    (Example.trefoilCodeOrientation false) (by decide) (by decide) (by decide) hn
  have h1 : (Finset.univ.filter fun c : Fin (Example.trefoilCode false).numCrossings =>
      (Example.trefoilCode false).sign (Example.trefoilCodeOrientation false) c = 1).card = 3 := by
    decide
  have h2 : (Finset.univ.filter fun c : Fin (Example.trefoilCode false).numCrossings =>
      (Example.trefoilCode false).sign (Example.trefoilCodeOrientation false) c = -1).card =
        0 := by
    decide
  have h3 : ((Example.trefoilCode false).numCircles
      fun _ : Fin (Example.trefoilCode false).numCrossings => true) = 3 := by
    decide
  have h4 : (Example.trefoilCode false).numCrossings = 3 := rfl
  rw [h1, h2, h3, h4] at h
  rw [eulerSlopeRatio_cliffordAnnulus.1]
  push_cast at h
  linarith

end Knot
