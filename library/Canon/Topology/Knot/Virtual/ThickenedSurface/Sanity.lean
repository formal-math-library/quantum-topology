/-
Tests: destabilisation, stable equivalence and irreducibility of links in thickened surfaces.
-/
import Canon.Topology.Knot.Virtual.ThickenedSurface
import Canon.Virtual.StableEquivalence.Sanity
import Canon.Lemmas.Topology.UnitInterval

/-!
# Tests: destabilisation, stable equivalence and irreducibility

The pairs of these tests are the explicit ones of `Canon.Virtual.StableEquivalence.Sanity`: the
unit sphere of `ℝ³` with circles of latitude or with its equator, two copies of the sphere, the
torus `Circle × Circle` with its meridian, with an oval, or with the meridian over the longitude
(the virtual Hopf link), and the Hopf link in the thickened sphere.

Destabilisation is tested on three cuts: along a curve of the torus which does not separate it
(the genus drops from one to zero), along the equator of a sphere with a circle in each hemisphere
(the surface falls into two spheres), and along an annulus which is not vertical (two circles on
the sphere whose projections cross).  It is not symmetric, it keeps the number of components of
the link, and a sphere with a single knot admits none, since one of the two new spheres would
carry no link.

Stable equivalence is an equivalence relation which contains the three moves (the end of an
ambient isotopy, a diffeomorphism of the surfaces times the identity, a destabilisation or a
stabilisation), and it is the least equivalence relation which contains the isomorphisms of pairs
and the destabilisations.  The oval and the meridian of the torus are stably equivalent without
being isomorphic.  The virtual Hopf link and the Hopf link of the sphere are not stably
equivalent to two unlinked circles, and a knot is not stably equivalent to a link of two
components.  The orientations of the components do not count.

Irreducibility: every knot in the thickened sphere is irreducible; the meridian of the torus, the
sphere with a circle in each hemisphere and the two circles whose projections cross are not.  The
meridian of the torus is stably equivalent to an irreducible pair, the equator of the sphere, to
which it is not isomorphic.
-/

namespace ThickenedSurfaceLink

open scoped Manifold ContDiff
open Virtual Virtual.SurfaceLink

/-! ### Destabilisation and stabilisation -/

/-- Example of a destabilisation along a curve which does not separate.  The torus with its
meridian is cut along a parallel of the meridian and capped: the result is the sphere with its
equator, at the same level.  The genus of the surface drops from one to zero. -/
theorem isDestabilization_meridianOnTorus : IsDestabilization meridianOnTorus equatorOnSphere :=
  isDestabilisation_meridianOnTorus

/-- The relation is the destabilisation of `Canon.Virtual.StableEquivalence`, for the same
pairs. -/
theorem isDestabilization_iff {P Q : SurfaceLink} :
    IsDestabilization P Q ↔ IsDestabilisation P Q :=
  Iff.rfl

/-- The descent ends after one step: the torus with its meridian destabilises to the sphere with
its equator, and the sphere with its equator is irreducible, so it is not a stabilisation of
anything it could destabilise to. -/
theorem isDestabilization_meridianOnTorus_isIrreducible :
    IsDestabilization meridianOnTorus equatorOnSphere ∧ IsIrreducible equatorOnSphere :=
  ⟨isDestabilisation_meridianOnTorus, Virtual.SurfaceLink.isIrreducible_equatorOnSphere⟩

/-- Example of a destabilisation along a curve which separates.  The sphere with a circle of
latitude in each hemisphere is cut along the equator and capped: the result is two spheres with
one circle each.  Both sides of the equator carry a component of the link. -/
theorem isDestabilization_sphereCircles :
    IsDestabilization (sphereCircles (1 / 2) (by norm_num)) (twoSpheres (1 / 2) (by norm_num)) :=
  isDestabilisation_circlesPair

/-- Example of a destabilisation along an annulus which is not vertical.  Two circles on the
sphere at two levels, whose projections cross, destabilise to two spheres with one circle each,
and no destabilisation of this pair cuts along a vertical annulus: every simple closed curve which
misses the projection of the link cuts off a disc without link. -/
theorem isDestabilization_sphereCrossing :
    IsDestabilization sphereCrossing twoSpheresLevels ∧
      ∀ Q : SurfaceLink, ¬ IsVerticalDestabilisation sphereCrossing Q :=
  ⟨isDestabilisation_sphereCrossing, not_isVerticalDestabilisation_sphereCrossing⟩

/-- A vertical annulus is allowed: a destabilisation along the vertical annulus over a simple
closed curve which the projection of the link does not meet is a destabilisation. -/
theorem isDestabilization_of_isVerticalDestabilisation {P Q : SurfaceLink}
    (h : IsVerticalDestabilisation P Q) : IsDestabilization P Q :=
  isDestabilisation_of_isVerticalDestabilisation h

/-- Every destabilisation is a destabilisation along a vertical annulus, up to isomorphisms of
pairs: the annulus is moved back to a vertical one by the end of the isotopy. -/
theorem IsDestabilization.exists_isVerticalDestabilisation {P Q : SurfaceLink}
    (h : IsDestabilization P Q) :
    ∃ P' Q' : SurfaceLink, IsIsomorphic P P' ∧ IsVerticalDestabilisation P' Q' ∧
      IsIsomorphic Q' Q :=
  IsDestabilisation.exists_isVerticalDestabilisation h

/-- Stabilisation is the converse move and is not a destabilisation.  The torus with its meridian
is a stabilisation of the sphere with its equator, a handle being added to the sphere; the sphere
with its equator is not a stabilisation of the torus with its meridian. -/
theorem not_isDestabilization_equatorOnSphere :
    IsDestabilization meridianOnTorus equatorOnSphere ∧
      ¬ IsDestabilization equatorOnSphere meridianOnTorus :=
  ⟨isDestabilisation_meridianOnTorus, fun h => isIrreducible_equatorOnSphere ⟨_, h⟩⟩

/-- The feet of the handle of a stabilisation may lie on one component of the surface or on two.
The torus with its meridian is a stabilisation of one sphere, and the sphere with a circle in
each hemisphere is a stabilisation of two spheres, which the handle joins. -/
theorem exists_isDestabilization_connected_and_disconnected :
    (IsDestabilization meridianOnTorus equatorOnSphere ∧ ConnectedSpace equatorOnSphere.S) ∧
      IsDestabilization (sphereCircles (1 / 2) (by norm_num)) (twoSpheres (1 / 2) (by norm_num)) ∧
        ¬ ConnectedSpace (twoSpheres (1 / 2) (by norm_num)).S := by
  have hS : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(equatorOnSphere.link (0 : Fin 1) 0).1⟩
  exact ⟨⟨isDestabilisation_meridianOnTorus, Virtual.Witnesses.connectedSpace_S2⟩,
    isDestabilisation_circlesPair, not_connectedSpace_sum _ _⟩

/-- No component of the new surface may be left without link: a sphere with a single knot admits
no destabilisation at all.  A cut of the sphere gives two spheres, and one of them would carry no
part of the knot. -/
theorem not_isDestabilization_sphereKnot (Q : SurfaceLink) :
    ¬ IsDestabilization (sphereKnot (1 / 2) (by norm_num)) Q :=
  fun h => isIrreducible_sphereKnot ⟨Q, h⟩

/-- A link on the sphere never destabilises to a link on the sphere: the sphere cut along a
simple closed curve and capped is not a sphere. -/
theorem not_isDestabilization_onSphere {n n' : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n)
    (L' : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n')
    (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) (i₀' : Fin n') :
    ¬ IsDestabilization (onSphere L hL i₀) (onSphere L' hL' i₀') :=
  not_isDestabilisation_onSphere L hL i₀ L' hL' i₀'

/-- A destabilisation keeps the number of components of the link: the cut misses the link. -/
theorem IsDestabilization.n_eq {P Q : SurfaceLink} (h : IsDestabilization P Q) : P.n = Q.n :=
  IsDestabilisation.n_eq h

/-- The caps of a destabilisation: the new surface contains two disjoint smooth closed discs
which the projection of the new link does not meet, each of them compact, connected, with more
than one point and not the whole surface. -/
theorem IsDestabilization.exists_caps {P Q : SurfaceLink} (h : IsDestabilization P Q) :
    ∃ D₁ D₂ : Set Q.S, IsSmoothDisc Q.model D₁ ∧ IsSmoothDisc Q.model D₂ ∧ Disjoint D₁ D₂ ∧
      (IsCompact D₁ ∧ IsConnected D₁ ∧ D₁.Nontrivial ∧ D₁ ≠ Set.univ) ∧
      (IsCompact D₂ ∧ IsConnected D₂ ∧ D₂.Nontrivial ∧ D₂ ≠ Set.univ) ∧
      ∀ p ∈ Q.link.carrier, p.1 ∉ D₁ ∪ D₂ :=
  IsDestabilisation.exists_caps h

/-- A destabilisation changes the surface: the torus with its meridian and the sphere with its
equator, which is a destabilisation of it, are not isomorphic. -/
theorem not_isIsomorphic_of_isDestabilization_meridianOnTorus :
    IsDestabilization meridianOnTorus equatorOnSphere ∧
      ¬ IsIsomorphic meridianOnTorus equatorOnSphere :=
  ⟨isDestabilisation_meridianOnTorus, not_isIsomorphic_meridianOnTorus⟩

/-! ### Stable equivalence -/

/-- The relation is the stable equivalence of `Canon.Virtual.StableEquivalence`, for links as
subsets. -/
theorem stablyEquivalent_iff {P Q : SurfaceLink} :
    StablyEquivalent P Q ↔ Virtual.SurfaceLink.StablyEquivalent P Q :=
  Iff.rfl

/-- Stable equivalence is an equivalence relation. -/
theorem stablyEquivalent_equivalence : Equivalence StablyEquivalent :=
  Virtual.SurfaceLink.stablyEquivalent_equivalence

/-- The third move: a pair is stably equivalent to each of its destabilisations and to each of its
stabilisations. -/
theorem stablyEquivalent_of_isDestabilization {P Q : SurfaceLink} (h : IsDestabilization P Q) :
    StablyEquivalent P Q ∧ StablyEquivalent Q P :=
  ⟨Relation.EqvGen.rel _ _ (Or.inr h),
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr h))⟩

/-- The first move: links which differ by an ambient isotopy of their thickened surface are stably
equivalent.  The isotopy is a smooth family of diffeomorphisms of the thickened surface which
starts at the identity, and its end carries the first link onto the second. -/
theorem stablyEquivalent_of_ambient_isotopy (P : SurfaceLink)
    (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hL : ψ 1 '' P.link.carrier = L.carrier) : StablyEquivalent P (P.withLink L h₁ h₂) :=
  stablyEquivalent_withLink_of_isotopy P ψ hψ h0 L h₁ h₂ hL

/-- The second move: if an orientation-preserving diffeomorphism `f` of the surface of `P` onto
the surface of `Q`, times the identity of the interval, carries the link of `P` onto the link of
`Q`, then the two pairs are stably equivalent. -/
theorem stablyEquivalent_of_diffeomorph {P Q : SurfaceLink} (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S)
    (hf : P.orientation.Preserves Q.orientation f)
    (hL : (fun p : P.S × unitInterval => (f p.1, p.2)) '' P.link.carrier = Q.link.carrier) :
    StablyEquivalent P Q :=
  Relation.EqvGen.rel _ _ (Or.inl
    ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞),
      Manifold.Orientation.Preserves.prodMap hf
        (Manifold.Orientation.Preserves.id (Manifold.Orientation.icc 0 1))
        (f.mdifferentiable (by simp)) mdifferentiable_id,
      fun _ => Iff.rfl, hL⟩)

/-- Stable equivalence is the least equivalence relation which contains the isomorphisms of pairs
and the destabilisations. -/
theorem StablyEquivalent.of_equivalence {R : SurfaceLink → SurfaceLink → Prop}
    (hR : Equivalence R) (hiso : ∀ P Q, IsIsomorphic P Q → R P Q)
    (hdes : ∀ P Q, IsDestabilization P Q → R P Q) {P Q : SurfaceLink}
    (h : StablyEquivalent P Q) : R P Q := by
  induction h with
  | rel P Q h => exact h.elim (hiso P Q) (hdes P Q)
  | refl P => exact hR.refl P
  | symm P Q _ ih => exact hR.symm ih
  | trans P Q T _ _ ih₁ ih₂ => exact hR.trans ih₁ ih₂

/-- Isomorphic pairs are stably equivalent. -/
theorem stablyEquivalent_of_isIsomorphic {P Q : SurfaceLink} (h : IsIsomorphic P Q) :
    StablyEquivalent P Q :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- Example. The torus with its meridian is stably equivalent to the sphere with its equator. -/
theorem stablyEquivalent_meridianOnTorus : StablyEquivalent meridianOnTorus equatorOnSphere :=
  Virtual.SurfaceLink.stablyEquivalent_meridianOnTorus

/-- Example of the source.  On the torus, the oval, a simple closed curve which is
null-homotopic, and the meridian, which is not, are stably equivalent; and they are not
isomorphic, so a stabilisation is needed. -/
theorem stablyEquivalent_ovalOnTorus :
    StablyEquivalent ovalOnTorus meridianOnTorus ∧ ¬ IsIsomorphic ovalOnTorus meridianOnTorus :=
  ⟨Virtual.SurfaceLink.stablyEquivalent_ovalOnTorus, not_isIsomorphic_ovalOnTorus⟩

/-- Example. The two circles on the sphere whose projections cross are stably equivalent to two
spheres with one circle each. -/
theorem stablyEquivalent_sphereCrossing : StablyEquivalent sphereCrossing twoSpheresLevels :=
  Virtual.SurfaceLink.stablyEquivalent_sphereCrossing

/-- The number of components of the link is an invariant of stable equivalence. -/
theorem StablyEquivalent.n_eq {P Q : SurfaceLink} (h : StablyEquivalent P Q) : P.n = Q.n :=
  Virtual.SurfaceLink.StablyEquivalent.n_eq h

/-- A knot on the sphere is not stably equivalent to the link of two circles on the sphere. -/
theorem not_stablyEquivalent_sphereKnot_sphereCircles :
    ¬ StablyEquivalent (sphereKnot (1 / 2) (by norm_num)) (sphereCircles (1 / 2) (by norm_num)) :=
  not_stablyEquivalent_circlePair

/-- The virtual Hopf link, the meridian of the torus passing once over its longitude, is not
stably equivalent to two circles of latitude on the sphere at two levels, although both links
have two components. -/
theorem not_stablyEquivalent_hopfOnTorus_sphereTwoLevels :
    hopfOnTorus.n = 2 ∧ sphereTwoLevels.n = 2 ∧ ¬ StablyEquivalent hopfOnTorus sphereTwoLevels :=
  Virtual.SurfaceLink.not_stablyEquivalent_hopfOnTorus_sphereTwoLevels

/-- The Hopf link in the thickened sphere is not stably equivalent to two circles of latitude at
two levels of the same thickened sphere. -/
theorem not_stablyEquivalent_hopfOnSphere_sphereTwoLevels :
    ¬ StablyEquivalent hopfOnSphere sphereTwoLevels :=
  Virtual.SurfaceLink.not_stablyEquivalent_hopfOnSphere_sphereTwoLevels.2.2.2

/-- The links are compared as subsets: two parallel circles on the torus over the longitude, and
the same circles with one of the two parallel circles reversed, are stably equivalent, although
they are not stably equivalent as oriented links. -/
theorem stablyEquivalent_twoMeridiansOnTorus_reversed :
    StablyEquivalent twoMeridiansOnTorus twoMeridiansOnTorusReversed ∧
      ¬ OrientedStablyEquivalent twoMeridiansOnTorus twoMeridiansOnTorusReversed :=
  ⟨not_orientedStablyEquivalent_twoMeridiansOnTorus_reversed.2.2.1,
    not_orientedStablyEquivalent_twoMeridiansOnTorus_reversed.2.2.2⟩

/-! ### Irreducibility -/

/-- The property is the irreducibility of `Canon.Virtual.StableEquivalence`. -/
theorem isIrreducible_iff_surfaceLink {P : SurfaceLink} :
    IsIrreducible P ↔ Virtual.SurfaceLink.IsIrreducible P :=
  Iff.rfl

/-- A pair is irreducible exactly if no pair is a destabilisation of it. -/
theorem isIrreducible_iff {P : SurfaceLink} :
    IsIrreducible P ↔ ∀ Q : SurfaceLink, ¬ IsDestabilization P Q :=
  not_exists

/-- Example. Every knot in the thickened sphere is irreducible, by the Jordan curve theorem: a
cut of the sphere would leave a sphere without link. -/
theorem isIrreducible_onSphere_knot
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) 1)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) :
    IsIrreducible (onSphere L hL 0) :=
  Virtual.SurfaceLink.isIrreducible_onSphere_knot L hL

/-- Example. The sphere with its equator is irreducible. -/
theorem isIrreducible_equatorOnSphere : IsIrreducible equatorOnSphere :=
  Virtual.SurfaceLink.isIrreducible_equatorOnSphere

/-- The torus with its meridian is not irreducible. -/
theorem not_isIrreducible_meridianOnTorus : ¬ IsIrreducible meridianOnTorus :=
  Virtual.SurfaceLink.not_isIrreducible_meridianOnTorus

/-- The sphere with a circle of latitude in each hemisphere is not irreducible. -/
theorem not_isIrreducible_sphereCircles :
    ¬ IsIrreducible (sphereCircles (1 / 2) (by norm_num)) :=
  not_isIrreducible_circlesPair

/-- The two circles on the sphere whose projections cross are not irreducible, although no
vertical annulus misses them: irreducibility excludes the annuli isotopic to vertical ones as
well. -/
theorem not_isIrreducible_sphereCrossing :
    ¬ IsIrreducible sphereCrossing ∧
      ∀ Q : SurfaceLink, ¬ IsVerticalDestabilisation sphereCrossing Q :=
  ⟨Virtual.SurfaceLink.not_isIrreducible_sphereCrossing,
    not_isVerticalDestabilisation_sphereCrossing⟩

/-- A pair whose surface is empty, with the empty link, is irreducible. -/
theorem isIrreducible_of_isEmpty (P : SurfaceLink) [IsEmpty P.S] : IsIrreducible P :=
  Virtual.SurfaceLink.isIrreducible_of_isEmpty P

/-- An irreducible representative of a class.  The torus with its meridian is stably equivalent
to an irreducible pair, the sphere with its equator, and is not isomorphic to it. -/
theorem exists_isIrreducible_stablyEquivalent_meridianOnTorus :
    ∃ Q : SurfaceLink, StablyEquivalent meridianOnTorus Q ∧ IsIrreducible Q ∧
      ¬ IsIsomorphic meridianOnTorus Q :=
  ⟨equatorOnSphere, Virtual.SurfaceLink.stablyEquivalent_meridianOnTorus,
    Virtual.SurfaceLink.isIrreducible_equatorOnSphere, not_isIsomorphic_meridianOnTorus⟩

/-- Irreducibility is not an invariant of stable equivalence: the torus with its meridian is
stably equivalent to the sphere with its equator, and only the second pair is irreducible. -/
theorem stablyEquivalent_not_isIrreducible :
    StablyEquivalent meridianOnTorus equatorOnSphere ∧ ¬ IsIrreducible meridianOnTorus ∧
      IsIrreducible equatorOnSphere :=
  ⟨Virtual.SurfaceLink.stablyEquivalent_meridianOnTorus,
    Virtual.SurfaceLink.not_isIrreducible_meridianOnTorus,
    Virtual.SurfaceLink.isIrreducible_equatorOnSphere⟩

end ThickenedSurfaceLink
