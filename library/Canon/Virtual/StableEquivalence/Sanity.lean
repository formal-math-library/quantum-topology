/-
Tests of the moves of stable equivalence of links in thickened surfaces.
-/
import Canon.Virtual.StableEquivalence
import Canon.Virtual.GaussDiagramOf
import Canon.Lemmas.Virtual.StablePairs
import Canon.Lemmas.Virtual.GaussDiagramMap
import Canon.Lemmas.GaussDiagram.Crossings
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Virtual.ExampleIsotopies
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold.Orientation.Interval.Sanity
import Canon.Lemmas.Virtual.TorusCut
import Canon.Lemmas.Virtual.SphereLift
import Canon.Lemmas.Virtual.TorusOval
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Lemmas.Virtual.OverLinkedPairs
import Canon.Lemmas.Virtual.OverLinkedHopf
import Canon.Lemmas.Virtual.TwoMeridiansCoherent
import Canon.Lemmas.Virtual.TorusIrreducible

/-!
# Tests: stable equivalence of links in thickened surfaces

The pairs on which the moves are tested are declared here, with explicit surfaces and curves:
the unit sphere of `ℝ³` with one or two circles of latitude at one level of the interval, two
copies of the sphere with one circle on each, the sphere with two circles at two levels whose
projections cross, and, at the end of the file, the torus with its meridian and the sphere with
its equator.

The main example is the sphere with two parallel circles of latitude, one in each hemisphere.
Cutting along the equator and capping gives two spheres with one circle each; this is a
destabilisation, so the sphere with the two circles is not irreducible.  Every knot in the
thickened sphere is irreducible, by the Jordan curve theorem.  The caps of a destabilisation are
two disjoint smooth closed discs which the new link does not meet.  The meridian of the torus
destabilises to the equator of the sphere, along a curve which does not separate the torus.

A destabilisation may need an isotopy first: two circles on the sphere whose projections cross
are met by every vertical annulus which could be cut, and they destabilise to two spheres after
the upper circle is turned away.  Still, isomorphisms and destabilisations along vertical annuli
generate the same equivalence relation as isomorphisms and all destabilisations.

The identifications are tested on the same pairs.  The two circles at the level one half and at
the level one third are isotopic, and isomorphic by a change of levels, but no diffeomorphism of
product form relates them.  The number of components of the link is an invariant of stable
equivalence.  Turning the thickened sphere over preserves its orientation and the equator, and
exchanges the two boundary spheres: the clause on the lower boundary surface excludes it.  The
reflection of the sphere in the plane of the equator, times the identity of the interval, keeps
the boundary spheres and the equator and reverses the orientation: the clause on the orientation
excludes it.

The next two sections are on orientation and on classical links.  A rotation of the sphere is a
diffeomorphism of product form, and an orientation-reversing diffeomorphism is not, as the sign
of a crossing shows.  Every link of `ℝ³`, wrapped into the thickened torus, destabilises to a link
in the thickened sphere with the same Gauss diagrams; the cut has to preserve orientation.

The section on the example of the source follows: on the torus, a simple closed curve which is
null-homotopic and the meridian are stably equivalent, although no diffeomorphism of the torus
followed by an isotopy relates them.

The last section separates links with the same number of components.  The virtual Hopf link,
the meridian of the torus passing once over its longitude, and the Hopf link of the thickened
sphere are not stably equivalent to two circles on the sphere whose projections are disjoint:
whether some components of a link are passed over by the others is an invariant of stable
equivalence, by the lifting of homotopies through the exponential map.  It is an invariant of
the oriented relation as well: the links of two isotopic pairs are carried one onto the other by
a homeomorphism of the thickened surface which fixes both boundary surfaces.

The orientations of the components count for the oriented relation only.  On the torus, two
parallel circles which pass over the longitude in the same direction, and the same three circles
with one of the two parallel circles reversed, are stably equivalent as subsets, by the identity,
and are not stably equivalent as oriented links: whether some component is passed over once, and
in the same direction, by each of the others is an invariant of the oriented relation.

The file ends with irreducible links on a surface of positive genus.  The virtual Hopf link
admits no destabilisation, although its surface is a torus: an annulus which misses the link,
after any isotopy, is vertical over a curve which the projections of the two components miss up
to homotopy, and a curve on the torus which is not null-homotopic is crossed by the meridian or
by the longitude, while a null-homotopic curve bounds a disc without link.  The same holds for
every link in the thickened torus with a component homotopic to the meridian, a component
homotopic to the longitude and no null-homotopic component.
-/

namespace Virtual

namespace SurfaceLink

open scoped Manifold ContDiff
open Module Virtual.Witnesses

noncomputable section

/-- The unit sphere of `ℝ³`, with its standard orientation, and a link in the interior of its
thickening. -/
def onSphere {n : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2
  n := n
  link := L
  mem_interior := hL
  meets := (spherePair L hL i₀).meets

/-- The unit sphere with the circle of latitude at height `3/5`, at the level `a` of the
interval. -/
def sphereKnot (a : ℝ) (ha : 0 < a ∧ a < 1) : SurfaceLink :=
  onSphere
    { toFun := fun _ t =>
        (⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 3 / 5], latitudeAux_mem (by norm_num) t⟩,
          ⟨a, ha.1.le, ha.2.le⟩)
      contMDiff' := (circleLink ⟨a, ha.1.le, ha.2.le⟩).contMDiff'
      periodic' := (circleLink ⟨a, ha.1.le, ha.2.le⟩).periodic'
      mfderiv_ne_zero' := (circleLink ⟨a, ha.1.le, ha.2.le⟩).mfderiv_ne_zero'
      injective' := (circleLink ⟨a, ha.1.le, ha.2.le⟩).injective' }
    (fun _ _ => ha) 0

/-- The unit sphere with the circles of latitude at heights `3/5` and `-3/5`, both at the level
`a` of the interval. -/
def sphereCircles (a : ℝ) (ha : 0 < a ∧ a < 1) : SurfaceLink :=
  onSphere
    { toFun := fun i t =>
        (⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)],
            latitudeAux_mem (splitHeight_sq i) t⟩,
          ⟨a, ha.1.le, ha.2.le⟩)
      contMDiff' := (circlesLink ⟨a, ha.1.le, ha.2.le⟩).contMDiff'
      periodic' := (circlesLink ⟨a, ha.1.le, ha.2.le⟩).periodic'
      mfderiv_ne_zero' := (circlesLink ⟨a, ha.1.le, ha.2.le⟩).mfderiv_ne_zero'
      injective' := (circlesLink ⟨a, ha.1.le, ha.2.le⟩).injective' }
    (fun _ _ => ha) 0

/-- Two copies of the unit sphere, with the circle of latitude at height `3/5` on the first and
the circle of latitude at height `-3/5` on the second, both at the level `a` of the interval. -/
def twoSpheres (a : ℝ) (ha : 0 < a ∧ a < 1) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)
  n := 2
  link :=
    { toFun := fun i t =>
        (if i = 0 then
            Sum.inl ⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)],
              latitudeAux_mem (splitHeight_sq i) t⟩
          else
            Sum.inr ⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)],
              latitudeAux_mem (splitHeight_sq i) t⟩,
          ⟨a, ha.1.le, ha.2.le⟩)
      contMDiff' := (twoSpheresLink ⟨a, ha.1.le, ha.2.le⟩).contMDiff'
      periodic' := (twoSpheresLink ⟨a, ha.1.le, ha.2.le⟩).periodic'
      mfderiv_ne_zero' := (twoSpheresLink ⟨a, ha.1.le, ha.2.le⟩).mfderiv_ne_zero'
      injective' := (twoSpheresLink ⟨a, ha.1.le, ha.2.le⟩).injective' }
  mem_interior := fun _ _ => ha
  meets := (twoSpheresPair ⟨a, ha.1.le, ha.2.le⟩ ha).meets

/-- The unit sphere with the circle of latitude at height `3/5` at the level `1/3` of the
interval and the circle of latitude at height `-3/5` at the level `2/3`. -/
def sphereTwoLevels : SurfaceLink :=
  onSphere
    { toFun := fun i t =>
        (⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)],
            latitudeAux_mem (splitHeight_sq i) t⟩,
          if i = 0 then ⟨1 / 3, by norm_num, by norm_num⟩ else ⟨2 / 3, by norm_num, by norm_num⟩)
      contMDiff' := twoLevelLink.contMDiff'
      periodic' := twoLevelLink.periodic'
      mfderiv_ne_zero' := twoLevelLink.mfderiv_ne_zero'
      injective' := twoLevelLink.injective' }
    (fun i _ => by
      fin_cases i
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩) 0

/-- The unit sphere with two circles whose projections cross: the circle of latitude at height
`3/5` at the level `1/3` of the interval and, above it at the level `2/3`, the circle
`t ↦ (4/5 cos t, 3/5, 4/5 sin t)` about the second axis. -/
def sphereCrossing : SurfaceLink :=
  onSphere
    { toFun := fun i t =>
        if i = 0 then
          (⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 3 / 5], latitudeAux_mem (by norm_num) t⟩,
            ⟨1 / 3, by norm_num, by norm_num⟩)
        else
          (⟨!₂[4 / 5 * Real.cos t, 3 / 5, 4 / 5 * Real.sin t], crossingPoint_mem t⟩,
            ⟨2 / 3, by norm_num, by norm_num⟩)
      contMDiff' := crossingLink.contMDiff'
      periodic' := crossingLink.periodic'
      mfderiv_ne_zero' := crossingLink.mfderiv_ne_zero'
      injective' := crossingLink.injective' }
    (fun i _ => by
      fin_cases i
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num⟩) 0

/-- Two copies of the unit sphere, with the circle of latitude at height `3/5` on the first at
the level `1/3` of the interval and the circle of latitude at height `-3/5` on the second at the
level `2/3`. -/
def twoSpheresLevels : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := (Manifold.sphereOrientation 2).sum (Manifold.sphereOrientation 2)
  n := 2
  link :=
    { toFun := fun i t =>
        (if i = 0 then
            Sum.inl ⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)],
              latitudeAux_mem (splitHeight_sq i) t⟩
          else
            Sum.inr ⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, if i = 0 then 3 / 5 else -(3 / 5)],
              latitudeAux_mem (splitHeight_sq i) t⟩,
          if i = 0 then ⟨1 / 3, by norm_num, by norm_num⟩ else ⟨2 / 3, by norm_num, by norm_num⟩)
      contMDiff' := twoSpheresLevelLink.contMDiff'
      periodic' := twoSpheresLevelLink.periodic'
      mfderiv_ne_zero' := twoSpheresLevelLink.mfderiv_ne_zero'
      injective' := twoSpheresLevelLink.injective' }
  mem_interior := twoSpheresLevelPair.mem_interior
  meets := twoSpheresLevelPair.meets

end

/-- The sphere with two parallel circles destabilises, along the vertical annulus over the
equator, to two spheres with one circle each. -/
theorem isVerticalDestabilisation_circlesPair :
    IsVerticalDestabilisation (sphereCircles (1 / 2) (by norm_num))
      (twoSpheres (1 / 2) (by norm_num)) := by
  refine ⟨equatorLink, sphereCut Sum.inl, rfl, sphereCut_spec _, ?_, ?_⟩
  · intro (i : Fin 2) t
    refine not_mem_carrier_equatorLink
      (x := latitude (4 / 5) (splitHeight i) (splitHeight_sq i) t) ?_
    rw [heightS2_latitude]
    fin_cases i <;> norm_num [splitHeight]
  · intro (i : Fin 2) t
    fin_cases i
    · refine Prod.ext ?_ rfl
      refine (sphereCut_apply_of_pos Sum.inl
        (x := latitude (4 / 5) (splitHeight 0) (splitHeight_sq 0) t) ?_).symm
      rw [heightS2_latitude, splitHeight_zero]
      norm_num
    · refine Prod.ext ?_ rfl
      refine (sphereCut_apply_of_neg Sum.inl
        (x := latitude (4 / 5) (splitHeight 1) (splitHeight_sq 1) t) ?_).symm
      rw [heightS2_latitude, splitHeight_one]
      norm_num

/-- A destabilisation along a vertical annulus is a destabilisation: the annulus need not be
moved. -/
theorem isDestabilisation_of_isVerticalDestabilisation {P Q : SurfaceLink}
    (h : IsVerticalDestabilisation P Q) : IsDestabilisation P Q := by
  obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
  refine ⟨c, fun _ => Diffeomorph.refl _ _ _, g, contMDiff_snd, rfl, ?_, hcut, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩ hmem
    obtain ⟨i, t, hit⟩ := Knot.Link.mem_carrier.1 hmem
    refine hmiss i t ?_
    rw [hit]
    exact hx
  · ext q
    constructor
    · rintro ⟨p, ⟨p', hp', rfl⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp'
      exact Knot.Link.mem_carrier.2 ⟨Fin.cast hn i, t, hlink i t⟩
    · intro hq
      obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hq
      refine ⟨P.link (Fin.cast hn.symm j) t,
        ⟨_, Knot.Link.mem_carrier.2 ⟨_, t, rfl⟩, rfl⟩, ?_⟩
      have h1 := hlink (Fin.cast hn.symm j) t
      rw [Fin.cast_cast, Fin.cast_eq_self] at h1
      exact h1.symm

/-- A diffeomorphism of product form is an isomorphism of pairs. -/
theorem isIsomorphic_of_isProductIsomorphic {P Q : SurfaceLink} (h : IsProductIsomorphic P Q) :
    IsIsomorphic P Q := by
  obtain ⟨f, hn, hf, hlink⟩ := h
  refine ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞), ?_, fun p => Iff.rfl, ?_⟩
  · exact Manifold.Orientation.Preserves.prodMap hf
      (Manifold.Orientation.Preserves.id (Manifold.Orientation.icc 0 1))
      (f.mdifferentiable (by simp)) mdifferentiable_id
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      exact Knot.Link.mem_carrier.2 ⟨Fin.cast hn i, t, hlink i t⟩
    · intro hq
      obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hq
      refine ⟨P.link (Fin.cast hn.symm j) t, Knot.Link.mem_carrier.2 ⟨_, t, rfl⟩, ?_⟩
      have h1 := hlink (Fin.cast hn.symm j) t
      rw [Fin.cast_cast, Fin.cast_eq_self] at h1
      exact h1.symm

/-- The sphere with two parallel circles destabilises to two spheres with one circle each, also
in the sense in which the annulus may be moved by an isotopy. -/
theorem isDestabilisation_circlesPair :
    IsDestabilisation (sphereCircles (1 / 2) (by norm_num)) (twoSpheres (1 / 2) (by norm_num)) :=
  isDestabilisation_of_isVerticalDestabilisation isVerticalDestabilisation_circlesPair

/-- The sphere with two parallel circles, one in each hemisphere, is not irreducible. -/
theorem not_isIrreducible_circlesPair : ¬ IsIrreducible (sphereCircles (1 / 2) (by norm_num)) :=
  fun h => h ⟨_, isDestabilisation_circlesPair⟩

/-- A pair which admits a destabilisation is not irreducible. -/
theorem not_isIrreducible_of_isDestabilisation {P Q : SurfaceLink} (h : IsDestabilisation P Q) :
    ¬ IsIrreducible P :=
  fun hP => hP ⟨Q, h⟩

/-- An irreducible pair admits no destabilisation along a vertical annulus either. -/
theorem IsIrreducible.not_isVerticalDestabilisation {P : SurfaceLink} (hP : IsIrreducible P)
    (Q : SurfaceLink) : ¬ IsVerticalDestabilisation P Q :=
  fun h => hP ⟨Q, isDestabilisation_of_isVerticalDestabilisation h⟩

/-- Both stable equivalences are equivalence relations. -/
theorem orientedStablyEquivalent_equivalence : Equivalence OrientedStablyEquivalent :=
  Relation.EqvGen.is_equivalence _

theorem stablyEquivalent_equivalence : Equivalence StablyEquivalent :=
  Relation.EqvGen.is_equivalence _

/-- The sphere with two parallel circles is stably equivalent to two spheres with one circle
each. -/
theorem orientedStablyEquivalent_circlesPair :
    OrientedStablyEquivalent (sphereCircles (1 / 2) (by norm_num))
      (twoSpheres (1 / 2) (by norm_num)) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr isVerticalDestabilisation_circlesPair))

/-- Stabilisation: two spheres with one circle each are stably equivalent to the sphere obtained
by joining them with a handle, with the two circles on it. -/
theorem orientedStablyEquivalent_stabilisation :
    OrientedStablyEquivalent (twoSpheres (1 / 2) (by norm_num))
      (sphereCircles (1 / 2) (by norm_num)) :=
  Relation.EqvGen.symm _ _ orientedStablyEquivalent_circlesPair

theorem stablyEquivalent_circlesPair :
    StablyEquivalent (sphereCircles (1 / 2) (by norm_num)) (twoSpheres (1 / 2) (by norm_num)) :=
  Relation.EqvGen.rel _ _ (Or.inr isDestabilisation_circlesPair)

theorem stablyEquivalent_stabilisation :
    StablyEquivalent (twoSpheres (1 / 2) (by norm_num)) (sphereCircles (1 / 2) (by norm_num)) :=
  Relation.EqvGen.symm _ _ stablyEquivalent_circlesPair

/-- Stably equivalent oriented links have the same number of components. -/
theorem OrientedStablyEquivalent.n_eq {P Q : SurfaceLink} (h : OrientedStablyEquivalent P Q) :
    P.n = Q.n := by
  induction h with
  | rel P Q h =>
    rcases h with ⟨L, h₁, h₂, -, rfl⟩ | ⟨f, hn, -⟩ | ⟨c, g, hn, -⟩
    · rfl
    · exact hn
    · exact hn
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A knot on the sphere is not stably equivalent to a link of two components. -/
theorem not_orientedStablyEquivalent_circlePair :
    ¬ OrientedStablyEquivalent (sphereKnot (1 / 2) (by norm_num))
      (sphereCircles (1 / 2) (by norm_num)) := by
  intro h
  have h1 : (1 : ℕ) = 2 := h.n_eq
  exact absurd h1 (by decide)

/-- A diffeomorphism of product form keeps every component of the link at its level: the two
circles at level one half are not carried to the two circles at level one third. -/
theorem not_isProductIsomorphic_levels :
    ¬ IsProductIsomorphic (sphereCircles (1 / 2) (by norm_num))
      (sphereCircles (1 / 3) (by norm_num)) := by
  rintro ⟨f, hn, -, hlink⟩
  have h1 := congrArg Prod.snd (hlink (0 : Fin 2) 0)
  exact third_ne_half h1

/-- Example. Lowering the two circles from the level one half to the level one third is an
isotopy of links in the thickened sphere. -/
theorem isIsotopic_sphereCircles_levels :
    IsIsotopic (sphereCircles (1 / 2) (by norm_num)) (sphereCircles (1 / 3) (by norm_num)) := by
  refine ⟨circlesLink third, fun _ _ => third_interior,
    (circlesPair third third_interior).meets, ?_, rfl⟩
  have hF : Knot.Link.IsSmoothFamily fun u : ℝ => circlesLink (levelPath u) := fun i =>
    ((contMDiff_latitude _ _ _).comp contMDiff_snd).prodMk
      (contMDiff_levelPath.comp contMDiff_fst)
  have h := Knot.Link.isotopic_of_isSmoothFamily hF 0 1
  rw [levelPath_zero, levelPath_one] at h
  exact ⟨1, h⟩

/-- The two pairs are stably equivalent as oriented links, by the isotopy, although no
diffeomorphism of product form carries the one to the other. -/
theorem orientedStablyEquivalent_sphereCircles_levels :
    OrientedStablyEquivalent (sphereCircles (1 / 2) (by norm_num))
      (sphereCircles (1 / 3) (by norm_num)) :=
  Relation.EqvGen.rel _ _ (Or.inl isIsotopic_sphereCircles_levels)

/-- A destabilisation along a vertical annulus keeps every component of the link at its level. -/
theorem not_isVerticalDestabilisation_levels :
    ¬ IsVerticalDestabilisation (sphereCircles (1 / 2) (by norm_num))
      (twoSpheres (1 / 3) (by norm_num)) := by
  rintro ⟨c, g, hn, -, -, hlink⟩
  have h1 := congrArg Prod.snd (hlink (0 : Fin 2) 0)
  exact third_ne_half h1

/-- A diffeomorphism of product form keeps the Gauss diagram of the projection: the crossings, the
branch which is over, and the signs, since the diffeomorphism of the surfaces preserves
orientation. -/
theorem IsProductIsomorphic.hasGaussDiagram {P Q : SurfaceLink} (hPQ : IsProductIsomorphic P Q)
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    ∃ h : P.n = Q.n, Q.HasGaussDiagram (h ▸ G) := by
  obtain ⟨f, h, hf, hl⟩ := hPQ
  exact ⟨h, hG.of_diffeomorph f h hf hl⟩

/-- A destabilisation along a vertical annulus keeps the Gauss diagram of the projection: the cut
misses the projection of the link, and the surface is capped with its orientation. -/
theorem IsVerticalDestabilisation.hasGaussDiagram {P Q : SurfaceLink}
    (hPQ : IsVerticalDestabilisation P Q) {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    ∃ h : P.n = Q.n, Q.HasGaussDiagram (h ▸ G) := by
  obtain ⟨c, g, h, ⟨hsrc, -, ho⟩, hmiss, hl⟩ := hPQ
  exact ⟨h, hG.of_partialDiffeomorph g h (fun i t => by rw [hsrc]; exact hmiss i t) ho hl⟩

/-- The number of crossings of the projection and its writhe, the sum of the signs of the
crossings, do not change under a diffeomorphism of product form.  A diffeomorphism which
reverses the orientation of the surface changes every sign. -/
theorem IsProductIsomorphic.arrows_eq_and_writhe_eq {P Q : SurfaceLink}
    (hPQ : IsProductIsomorphic P Q) {G : GaussDiagramB P.n} {G' : GaussDiagramB Q.n}
    (hG : P.HasGaussDiagram G) (hG' : Q.HasGaussDiagram G') :
    G.arrows = G'.arrows ∧ G.writhe = G'.writhe := by
  obtain ⟨h, hQ⟩ := hPQ.hasGaussDiagram hG
  obtain ⟨h1, h2⟩ := hQ.writhe_eq hG'
  obtain ⟨h3, h4⟩ := GaussDiagramB.arrows_cast_and_writhe_cast h G
  exact ⟨h3.symm.trans h1, h4.symm.trans h2⟩

/-- The number of crossings of the projection and its writhe do not change under a
destabilisation along a vertical annulus. -/
theorem IsVerticalDestabilisation.arrows_eq_and_writhe_eq {P Q : SurfaceLink}
    (hPQ : IsVerticalDestabilisation P Q) {G : GaussDiagramB P.n} {G' : GaussDiagramB Q.n}
    (hG : P.HasGaussDiagram G) (hG' : Q.HasGaussDiagram G') :
    G.arrows = G'.arrows ∧ G.writhe = G'.writhe := by
  obtain ⟨h, hQ⟩ := hPQ.hasGaussDiagram hG
  obtain ⟨h1, h2⟩ := hQ.writhe_eq hG'
  obtain ⟨h3, h4⟩ := GaussDiagramB.arrows_cast_and_writhe_cast h G
  exact ⟨h3.symm.trans h1, h4.symm.trans h2⟩

/-- An isomorphism of pairs carries a connected link to a connected link. -/
theorem IsIsomorphic.isPreconnected_carrier {P Q : SurfaceLink} (h : IsIsomorphic P Q)
    (hP : IsPreconnected P.link.carrier) : IsPreconnected Q.link.carrier := by
  obtain ⟨Φ, -, -, hΦ⟩ := h
  rw [← hΦ]
  exact hP.image _ Φ.continuous.continuousOn

/-- A knot on the sphere is not isomorphic to a link of two circles. -/
theorem not_isIsomorphic_circlePair :
    ¬ IsIsomorphic (sphereKnot (1 / 2) (by norm_num)) (sphereCircles (1 / 2) (by norm_num)) :=
  fun h => not_isPreconnected_carrier_circlesLink half
    (h.isPreconnected_carrier (isPreconnected_carrier_of_one (circleLink half)))

/-- The diffeomorphism `s ↦ (2 s² + s) / 3` of the unit interval preserves its orientation. -/
theorem preserves_levelShift :
    (Manifold.Orientation.icc 0 1).Preserves (Manifold.Orientation.icc 0 1) levelShift := by
  intro z
  refine Manifold.Orientation.icc_preservesAt_icc_of_pos 0 1 0 1 levelPoly
    (contDiff_levelPoly.of_le (by simp)) (fun t ht => levelPoly_mem ht) z ?_
  have h1 : HasDerivAt (fun s : ℝ => 2 * s ^ 2 + s)
      (2 * ((2 : ℕ) * (z : ℝ) ^ (2 - 1)) + 1) z :=
    ((hasDerivAt_pow 2 (z : ℝ)).const_mul 2).add (hasDerivAt_id (z : ℝ))
  have hder : deriv levelPoly z = (2 * ((2 : ℕ) * (z : ℝ) ^ (2 - 1)) + 1) / 3 :=
    (h1.div_const 3).deriv
  rw [hder]
  have := z.2.1
  positivity

/-- Example. The two circles at the level one half and the two circles at the level one third
are isomorphic pairs, by the diffeomorphism `(x, s) ↦ (x, (2 s² + s) / 3)` of the thickened
sphere, which is not of product form; no diffeomorphism of product form carries the one pair to
the other. -/
theorem isIsomorphic_sphereCircles_levels :
    IsIsomorphic (sphereCircles (1 / 2) (by norm_num)) (sphereCircles (1 / 3) (by norm_num)) := by
  refine ⟨(Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr
    levelShift, ?_, ?_, ?_⟩
  · exact Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl _) preserves_levelShift
      mdifferentiable_id (levelShift.mdifferentiable (by simp))
  · rintro ⟨x, s⟩
    exact levelShift_eq_zero_iff s
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
      exact Knot.Link.mem_carrier.2 ⟨i, t, Prod.ext rfl levelShift_half.symm⟩
    · intro hq
      obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hq
      exact ⟨circlesLink half i t, Knot.Link.apply_mem_carrier _ i t,
        Prod.ext rfl levelShift_half⟩

/-- The two pairs are stably equivalent, by the isomorphism. -/
theorem stablyEquivalent_sphereCircles_levels :
    StablyEquivalent (sphereCircles (1 / 2) (by norm_num))
      (sphereCircles (1 / 3) (by norm_num)) :=
  Relation.EqvGen.rel _ _ (Or.inl isIsomorphic_sphereCircles_levels)

/-- An isomorphism of pairs restricts to a homeomorphism of the lower boundary surfaces, so
isomorphic pairs have homeomorphic surfaces. -/
theorem IsIsomorphic.nonempty_homeomorph {P Q : SurfaceLink} (h : IsIsomorphic P Q) :
    Nonempty (P.S ≃ₜ Q.S) := by
  obtain ⟨Φ, -, hlow, -⟩ := h
  have h0 : ∀ x : P.S, Φ (x, 0) = ((Φ (x, 0)).1, 0) := fun x =>
    Prod.ext rfl ((hlow (x, 0)).2 rfl)
  have h0' : ∀ y : Q.S, Φ.symm (y, 0) = ((Φ.symm (y, 0)).1, 0) := fun y => by
    have h1 := hlow (Φ.symm (y, 0))
    rw [Φ.apply_symm_apply] at h1
    exact Prod.ext rfl (h1.1 rfl)
  exact ⟨{ toFun := fun x => (Φ (x, 0)).1
           invFun := fun y => (Φ.symm (y, 0)).1
           left_inv := fun x => by
            show (Φ.symm ((Φ (x, 0)).1, 0)).1 = x
            rw [← h0 x, Φ.symm_apply_apply]
           right_inv := fun y => by
            show (Φ ((Φ.symm (y, 0)).1, 0)).1 = y
            rw [← h0' y, Φ.apply_symm_apply]
           continuous_toFun :=
            continuous_fst.comp (Φ.continuous.comp (Continuous.prodMk_left 0))
           continuous_invFun :=
            continuous_fst.comp (Φ.symm.continuous.comp (Continuous.prodMk_left 0)) }⟩

/-- A destabilisation carries a connected link to a connected link: the cut misses the link. -/
theorem IsDestabilisation.isPreconnected_carrier {P Q : SurfaceLink} (h : IsDestabilisation P Q)
    (hP : IsPreconnected P.link.carrier) : IsPreconnected Q.link.carrier := by
  obtain ⟨c, ψ, g, -, -, hdisj, ⟨hsrc, -, -⟩, hlink⟩ := h
  rw [← hlink]
  refine isPreconnected_image_prod (U := g.source) g.contMDiffOn.continuousOn
    (hP.image _ (ψ 1).symm.continuous.continuousOn) ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [hsrc]
  intro hc
  refine Set.disjoint_left.1 hdisj ⟨(ψ 1).symm q, ⟨hc, Set.mem_univ _⟩, ?_⟩ hq
  exact (ψ 1).apply_symm_apply q

/-- A knot on the sphere does not destabilise to two spheres with one circle each: cutting does
not create components of the link. -/
theorem not_isDestabilisation_circlePair :
    ¬ IsDestabilisation (sphereKnot (1 / 2) (by norm_num)) (twoSpheres (1 / 2) (by norm_num)) :=
  fun h => not_isPreconnected_carrier_twoSpheresLink half
    (h.isPreconnected_carrier (isPreconnected_carrier_of_one (circleLink half)))

/-- A pair whose surface is empty is irreducible: there is no curve to cut along. -/
theorem isIrreducible_of_isEmpty (P : SurfaceLink) [IsEmpty P.S] : IsIrreducible P := by
  rintro ⟨Q, c, -⟩
  exact isEmptyElim (c 0 0)

/-- Example. Every knot in the thickened sphere is irreducible.  A destabilisation would cut the
sphere along a simple closed curve, which separates the sphere by the Jordan curve theorem; but
the new surface carries a connected link which meets each of its components, so it is connected,
and so is the complement of the two caps, the image of the complement of the curve. -/
theorem isIrreducible_onSphere_knot
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) 1)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) :
    IsIrreducible (onSphere L hL 0) := by
  rintro ⟨Q, hQ⟩
  have hK : IsPreconnected Q.link.carrier :=
    hQ.isPreconnected_carrier (isPreconnected_carrier_of_one L)
  obtain ⟨c, ψ, g, -, -, hdisj, ⟨hsrc, ⟨D₁, D₂, hD₁, hD₂, hD, htgt⟩, -⟩, -⟩ := hQ
  have hN : ((ψ 1).symm (L 0 0)).1 ∉ c.carrier := fun h =>
    Set.disjoint_left.1 hdisj
      ⟨(ψ 1).symm (L 0 0), ⟨h, Set.mem_univ _⟩, (ψ 1).apply_symm_apply _⟩
      (Knot.Link.apply_mem_carrier _ _ _)
  exact not_isPreconnected_carrier_of_cut_S2 Q c hN g.toOpenPartialHomeomorph hsrc
    hD₁ hD₂ hD htgt hK

/-- Example. The unknot of the thickened sphere, a circle of latitude at the middle level, is
irreducible. -/
theorem isIrreducible_sphereKnot : IsIrreducible (sphereKnot (1 / 2) (by norm_num)) :=
  isIrreducible_onSphere_knot _ _

/-- Being isomorphic by a diffeomorphism of product form is reflexive, symmetric and
transitive. -/
theorem isProductIsomorphic_refl (P : SurfaceLink) : IsProductIsomorphic P P :=
  ⟨Diffeomorph.refl _ _ _, rfl, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ _ => rfl⟩

theorem IsProductIsomorphic.symm {P Q : SurfaceLink} (h : IsProductIsomorphic P Q) :
    IsProductIsomorphic Q P := by
  obtain ⟨f, hn, hf, hlink⟩ := h
  refine ⟨f.symm, hn.symm, hf.diffeomorph_symm, fun j t => ?_⟩
  have h1 := hlink (Fin.cast hn.symm j) t
  rw [Fin.cast_cast, Fin.cast_eq_self] at h1
  rw [h1]
  exact Prod.ext (f.symm_apply_apply _).symm rfl

theorem IsProductIsomorphic.trans {P Q R : SurfaceLink} (h : IsProductIsomorphic P Q)
    (h' : IsProductIsomorphic Q R) : IsProductIsomorphic P R := by
  obtain ⟨f, hn, hf, hlink⟩ := h
  obtain ⟨f', hn', hf', hlink'⟩ := h'
  refine ⟨f.trans f', hn.trans hn', hf.diffeomorph_trans hf', fun i t => ?_⟩
  have h1 := hlink' (Fin.cast hn i) t
  rw [Fin.cast_cast] at h1
  rw [h1, hlink i t]
  rfl

/-- Being isomorphic is reflexive, symmetric and transitive. -/
theorem isIsomorphic_refl (P : SurfaceLink) : IsIsomorphic P P :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => Iff.rfl,
    Set.image_id _⟩

theorem IsIsomorphic.symm {P Q : SurfaceLink} (h : IsIsomorphic P Q) : IsIsomorphic Q P := by
  obtain ⟨Φ, hΦ, hbot, hlink⟩ := h
  refine ⟨Φ.symm, hΦ.diffeomorph_symm, fun q => ?_, ?_⟩
  · have h1 := hbot (Φ.symm q)
    rw [Φ.apply_symm_apply] at h1
    exact h1.symm
  · rw [← hlink]
    exact Φ.symm_image_image _

theorem IsIsomorphic.trans {P Q R : SurfaceLink} (h : IsIsomorphic P Q) (h' : IsIsomorphic Q R) :
    IsIsomorphic P R := by
  obtain ⟨Φ, hΦ, hbot, hlink⟩ := h
  obtain ⟨Φ', hΦ', hbot', hlink'⟩ := h'
  refine ⟨Φ.trans Φ', hΦ.diffeomorph_trans hΦ', fun p => (hbot' (Φ p)).trans (hbot p), ?_⟩
  rw [Diffeomorph.coe_trans, Set.image_comp, hlink, hlink']

/-- An isomorphism carries the upper boundary surface of the first thickened surface onto the
upper boundary surface of the second, and the notion is the same when the diffeomorphism is asked
to do this instead of carrying the lower boundary surface onto the lower one: a diffeomorphism
carries boundary to boundary. -/
theorem isIsomorphic_iff_upper {P Q : SurfaceLink} :
    IsIsomorphic P Q ↔
      ∃ Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯
          (Q.S × unitInterval),
        P.thickenedOrientation.Preserves Q.thickenedOrientation Φ ∧
          (∀ p, (Φ p).2 = 1 ↔ p.2 = 1) ∧ Φ '' P.link.carrier = Q.link.carrier := by
  constructor
  · rintro ⟨Φ, h1, h2, h3⟩
    exact ⟨Φ, h1, (lower_iff_upper Φ).1 h2, h3⟩
  · rintro ⟨Φ, h1, h2, h3⟩
    exact ⟨Φ, h1, (lower_iff_upper Φ).2 h2, h3⟩

/-- The end of an ambient isotopy is an isomorphism: if a smooth isotopy of the thickened surface
of `P`, which starts at the identity, carries the link of `P` onto the link `L` at time one, then
`P` is isomorphic to the pair with the link `L` in the same thickened surface.  The
diffeomorphisms of the isotopy preserve the orientation and keep the lower boundary surface in
place, by continuity in the time. -/
theorem isIsomorphic_withLink_of_isotopy (P : SurfaceLink)
    (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hL : ψ 1 '' P.link.carrier = L.carrier) : IsIsomorphic P (P.withLink L h₁ h₂) :=
  ⟨ψ 1, preserves_of_isotopy P ψ hψ h0 1, lower_of_isotopy P ψ hψ.continuous h0 1, hL⟩

/-- Links which differ by an ambient isotopy of their thickened surface are stably equivalent. -/
theorem stablyEquivalent_withLink_of_isotopy (P : SurfaceLink)
    (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hL : ψ 1 '' P.link.carrier = L.carrier) : StablyEquivalent P (P.withLink L h₁ h₂) :=
  Relation.EqvGen.rel _ _ (Or.inl (isIsomorphic_withLink_of_isotopy P ψ hψ h0 L h₁ h₂ hL))

/-- A destabilisation identifies the two links, as subsets, by a homeomorphism: the first link is
connected if and only if the second one is. -/
theorem IsDestabilisation.isPreconnected_carrier_iff {P Q : SurfaceLink}
    (h : IsDestabilisation P Q) :
    IsPreconnected P.link.carrier ↔ IsPreconnected Q.link.carrier := by
  refine ⟨h.isPreconnected_carrier, fun hQ => ?_⟩
  obtain ⟨c, ψ, g, -, -, hdisj, ⟨hsrc, -, -⟩, hlink⟩ := h
  have hsource : ∀ p ∈ (ψ 1).symm '' P.link.carrier, p.1 ∈ g.source := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hsrc]
    intro hc
    refine Set.disjoint_left.1 hdisj ⟨(ψ 1).symm q, ⟨hc, Set.mem_univ _⟩, ?_⟩ hq
    exact (ψ 1).apply_symm_apply q
  have key : P.link.carrier =
      ψ 1 '' ((fun q : Q.S × unitInterval => (g.symm q.1, q.2)) '' Q.link.carrier) := by
    rw [← hlink]
    ext x
    constructor
    · intro hx
      have hp : (ψ 1).symm x ∈ (ψ 1).symm '' P.link.carrier := ⟨x, hx, rfl⟩
      refine ⟨(ψ 1).symm x, ⟨_, ⟨_, hp, rfl⟩, ?_⟩, (ψ 1).apply_symm_apply x⟩
      exact Prod.ext (g.left_inv (hsource _ hp)) rfl
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      have h1 : (g.symm (g p.1), p.2) = p := Prod.ext (g.left_inv (hsource p hp)) rfl
      obtain ⟨x, hx, rfl⟩ := hp
      show ψ 1 (g.symm (g ((ψ 1).symm x).1), ((ψ 1).symm x).2) ∈ P.link.carrier
      rw [h1, (ψ 1).apply_symm_apply]
      exact hx
  rw [key]
  refine (isPreconnected_image_prod (U := g.target) g.symm.contMDiffOn.continuousOn hQ
    ?_).image _ (ψ 1).continuous.continuousOn
  intro q hq
  rw [← hlink] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  exact g.map_source (hsource p hp)

/-- Stably equivalent links are connected together: connectedness of the link, as a subset of the
thickened surface, is an invariant of stable equivalence. -/
theorem StablyEquivalent.isPreconnected_carrier_iff {P Q : SurfaceLink}
    (h : StablyEquivalent P Q) :
    IsPreconnected P.link.carrier ↔ IsPreconnected Q.link.carrier := by
  induction h with
  | rel P Q h =>
    rcases h with h | h
    · exact ⟨h.isPreconnected_carrier, h.symm.isPreconnected_carrier⟩
    · exact h.isPreconnected_carrier_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A knot on the sphere is not stably equivalent to the link of two parallel circles on the
sphere: no sequence of isomorphisms, destabilisations and stabilisations changes the number of
components of a link from one to two. -/
theorem not_stablyEquivalent_circlePair :
    ¬ StablyEquivalent (sphereKnot (1 / 2) (by norm_num))
      (sphereCircles (1 / 2) (by norm_num)) :=
  fun h => not_isPreconnected_carrier_circlesLink half
    (h.isPreconnected_carrier_iff.1 (isPreconnected_carrier_of_one (circleLink half)))

/-- Nor is it stably equivalent to the two spheres with one circle each. -/
theorem not_stablyEquivalent_circlePair_twoSpheresPair :
    ¬ StablyEquivalent (sphereKnot (1 / 2) (by norm_num)) (twoSpheres (1 / 2) (by norm_num)) :=
  fun h => not_isPreconnected_carrier_twoSpheresLink half
    (h.isPreconnected_carrier_iff.1 (isPreconnected_carrier_of_one (circleLink half)))

/-- Isomorphic pairs have links with the same number of components. -/
theorem IsIsomorphic.n_eq {P Q : SurfaceLink} (h : IsIsomorphic P Q) : P.n = Q.n := by
  obtain ⟨Φ, -, -, hΦ⟩ := h
  refine numComponents_eq_of_carrier_equiv P.link Q.link Φ Φ.symm Φ.continuous.continuousOn
    Φ.symm.continuous.continuousOn ?_ ?_ (fun x _ => Φ.symm_apply_apply x)
    (fun y _ => Φ.apply_symm_apply y)
  · intro x hx
    rw [← hΦ]
    exact ⟨x, hx, rfl⟩
  · intro y hy
    rw [← hΦ] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Φ.symm_apply_apply]
    exact hx

/-- A destabilisation keeps the number of components of the link: the cut misses the link. -/
theorem IsDestabilisation.n_eq {P Q : SurfaceLink} (h : IsDestabilisation P Q) : P.n = Q.n := by
  obtain ⟨c, ψ, g, -, -, hdisj, ⟨hsrc, -, -⟩, hlink⟩ := h
  have hsource : ∀ x ∈ P.link.carrier, ((ψ 1).symm x).1 ∈ g.source := by
    intro x hx
    rw [hsrc]
    intro hc
    refine Set.disjoint_left.1 hdisj ⟨(ψ 1).symm x, ⟨hc, Set.mem_univ _⟩, ?_⟩ hx
    exact (ψ 1).apply_symm_apply x
  have hmem : ∀ x ∈ P.link.carrier,
      (g ((ψ 1).symm x).1, ((ψ 1).symm x).2) ∈ Q.link.carrier := by
    intro x hx
    rw [← hlink]
    exact ⟨(ψ 1).symm x, ⟨x, hx, rfl⟩, rfl⟩
  have hback : ∀ x ∈ P.link.carrier,
      ψ 1 (g.symm (g ((ψ 1).symm x).1), ((ψ 1).symm x).2) = x := by
    intro x hx
    have h1 : (g.symm (g ((ψ 1).symm x).1), ((ψ 1).symm x).2) = (ψ 1).symm x :=
      Prod.ext (g.left_inv (hsource x hx)) rfl
    rw [h1]
    exact (ψ 1).apply_symm_apply x
  have hQ : ∀ y ∈ Q.link.carrier, ∃ x ∈ P.link.carrier,
      y = (g ((ψ 1).symm x).1, ((ψ 1).symm x).2) := by
    intro y hy
    rw [← hlink] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  refine numComponents_eq_of_carrier_equiv P.link Q.link
    (fun x => (g ((ψ 1).symm x).1, ((ψ 1).symm x).2)) (fun y => ψ 1 (g.symm y.1, y.2))
    ?_ ?_ hmem ?_ hback ?_
  · refine ContinuousOn.prodMk ?_ (continuous_snd.comp (ψ 1).symm.continuous).continuousOn
    exact g.contMDiffOn.continuousOn.comp
      (continuous_fst.comp (ψ 1).symm.continuous).continuousOn hsource
  · refine (ψ 1).continuous.comp_continuousOn (ContinuousOn.prodMk ?_ continuous_snd.continuousOn)
    refine g.symm.contMDiffOn.continuousOn.comp continuous_fst.continuousOn ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hQ y hy
    exact g.map_source (hsource x hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hQ y hy
    show ψ 1 (g.symm (g ((ψ 1).symm x).1), ((ψ 1).symm x).2) ∈ P.link.carrier
    rw [hback x hx]
    exact hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hQ y hy
    show (g ((ψ 1).symm (ψ 1 (g.symm (g ((ψ 1).symm x).1), ((ψ 1).symm x).2))).1,
      ((ψ 1).symm (ψ 1 (g.symm (g ((ψ 1).symm x).1), ((ψ 1).symm x).2))).2) = _
    rw [hback x hx]

/-- The number of components of the link is an invariant of stable equivalence. -/
theorem StablyEquivalent.n_eq {P Q : SurfaceLink} (h : StablyEquivalent P Q) : P.n = Q.n := by
  induction h with
  | rel P Q h =>
    rcases h with h | h
    · exact h.n_eq
    · exact h.n_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A knot is not stably equivalent to a link of two components, whatever the surfaces. -/
theorem not_stablyEquivalent_of_n_ne {P Q : SurfaceLink} (h : P.n ≠ Q.n) :
    ¬ StablyEquivalent P Q :=
  fun hPQ => h hPQ.n_eq

/-! ### Vertical annuli suffice -/

/-- Moved back by the isotopy, a destabilisation is a destabilisation along a vertical annulus:
if `Q` is a destabilisation of `P`, then a pair isomorphic to `P` destabilises along a vertical
annulus to a pair isomorphic to `Q`. -/
theorem IsDestabilisation.exists_isVerticalDestabilisation {P Q : SurfaceLink}
    (h : IsDestabilisation P Q) :
    ∃ P' Q' : SurfaceLink, IsIsomorphic P P' ∧ IsVerticalDestabilisation P' Q' ∧
      IsIsomorphic Q' Q := by
  obtain ⟨c, ψ, g, hψ, hψ0, hdisj, hcut, himg⟩ := h
  have hsrc := hcut.1
  -- the link moved back by the end of the isotopy
  have h₁ : ∀ i t, (((P.link.mapDiffeo (ψ 1).symm) i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i t
    have hP := P.mem_interior i t
    have hiff := snd_diffeomorph_mem_iff (P := P) (Q := P) (ψ 1).symm (P.link i t)
    have h0 : ((ψ 1).symm (P.link i t)).2 ≠ 0 := fun h =>
      (hiff.1 (Or.inl h)).elim (fun h' => hP.1.ne' (congrArg Subtype.val h'))
        (fun h' => hP.2.ne (congrArg Subtype.val h'))
    have h1 : ((ψ 1).symm (P.link i t)).2 ≠ 1 := fun h =>
      (hiff.1 (Or.inr h)).elim (fun h' => hP.1.ne' (congrArg Subtype.val h'))
        (fun h' => hP.2.ne (congrArg Subtype.val h'))
    exact ⟨lt_of_le_of_ne ((ψ 1).symm (P.link i t)).2.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne ((ψ 1).symm (P.link i t)).2.2.2 fun h => h1 (Subtype.ext h)⟩
  have h₂ : ∀ x : P.S × unitInterval,
      ∃ i t, (P.link.mapDiffeo (ψ 1).symm) i t ∈ connectedComponent x := by
    intro x
    obtain ⟨i, t, hit⟩ := P.meets (ψ 1 x)
    refine ⟨i, t, ?_⟩
    have h := (ψ 1).symm.continuous.image_connectedComponent_subset (ψ 1 x) ⟨_, hit, rfl⟩
    rwa [(ψ 1).symm_apply_apply] at h
  have hmiss : ∀ i t, ((P.link.mapDiffeo (ψ 1).symm) i t).1 ∉ c.carrier := by
    intro i t hc
    exact Set.disjoint_left.1 hdisj
      ⟨(ψ 1).symm (P.link i t), ⟨hc, Set.mem_univ _⟩, (ψ 1).apply_symm_apply _⟩
      (P.link.apply_mem_carrier i t)
  have hsrc' : ∀ i t, ((P.link.mapDiffeo (ψ 1).symm) i t).1 ∈ g.source := by
    intro i t
    rw [hsrc]
    exact hmiss i t
  have hcar : (cutLink (P.link.mapDiffeo (ψ 1).symm) g hsrc').carrier = Q.link.carrier := by
    rw [carrier_cutLink, Knot.Link.carrier_mapDiffeo]
    exact himg
  refine ⟨P.withLink (P.link.mapDiffeo (ψ 1).symm) h₁ h₂,
    { Q with
      n := P.n
      link := cutLink (P.link.mapDiffeo (ψ 1).symm) g hsrc'
      mem_interior := h₁
      meets := fun x => by
        obtain ⟨j, s, hjs⟩ := Q.meets x
        have hmem : Q.link j s ∈ (cutLink (P.link.mapDiffeo (ψ 1).symm) g hsrc').carrier := by
          rw [hcar]
          exact Q.link.apply_mem_carrier j s
        obtain ⟨i, t, hit⟩ := Knot.Link.mem_carrier.1 hmem
        exact ⟨i, t, by rw [hit]; exact hjs⟩ }, ?_, ?_, ?_⟩
  · refine IsIsomorphic.symm ⟨ψ 1, preserves_of_isotopy P ψ hψ hψ0 1,
      lower_of_isotopy P ψ hψ.continuous hψ0 1, ?_⟩
    show ψ 1 '' (P.link.mapDiffeo (ψ 1).symm).carrier = P.link.carrier
    rw [Knot.Link.carrier_mapDiffeo, Set.image_image]
    simp
  · exact ⟨c, g, rfl, hcut, hmiss, fun i t => rfl⟩
  · refine ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
      fun p => Iff.rfl, ?_⟩
    rw [Diffeomorph.coe_refl, Set.image_id]
    exact hcar

/-- It is equivalent to allow destabilisations along vertical annuli only, or along all annuli
isotopic to vertical ones: together with the isomorphisms of pairs, they generate the same
equivalence relation. -/
theorem stablyEquivalent_iff_eqvGen_vertical {P Q : SurfaceLink} :
    StablyEquivalent P Q ↔
      Relation.EqvGen (fun P Q => IsIsomorphic P Q ∨ IsVerticalDestabilisation P Q) P Q := by
  constructor
  · intro h
    induction h with
    | rel P Q h =>
      rcases h with h | h
      · exact Relation.EqvGen.rel _ _ (Or.inl h)
      · obtain ⟨P', Q', h1, h2, h3⟩ := h.exists_isVerticalDestabilisation
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h1))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h2))
            (Relation.EqvGen.rel _ _ (Or.inl h3)))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel P Q h =>
      rcases h with h | h
      · exact Relation.EqvGen.rel _ _ (Or.inl h)
      · exact Relation.EqvGen.rel _ _ (Or.inr (isDestabilisation_of_isVerticalDestabilisation h))
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ### Smooth discs and cuts -/

/-- The closed unit disc of the plane is a smooth closed disc. -/
theorem isSmoothDisc_closedBall :
    IsSmoothDisc (𝓡 2) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨id, contMDiff_id, Function.injective_id, fun z => by
    rw [mfderiv_id]
    exact Function.injective_id, Set.image_id _⟩

/-- The closed southern hemisphere of the unit sphere of `ℝ³` is a smooth closed disc. -/
theorem isSmoothDisc_southernHemisphere :
    IsSmoothDisc (𝓡 2) {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      (y : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} := by
  obtain ⟨d, hd, hinj, himm, him⟩ := exists_disc_hemisphere northPole
  refine ⟨d, hd, hinj, himm, ?_⟩
  rw [him]
  ext y
  simp only [Set.mem_ofPred_eq, inner_northPole]
  rfl

/-- A smooth closed disc is compact and connected. -/
theorem isCompact_of_isSmoothDisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {D : Set M} (h : IsSmoothDisc I D) :
    IsCompact D := by
  obtain ⟨d, hd, -, -, rfl⟩ := h
  exact (isCompact_closedBall _ _).image hd.continuous

theorem isConnected_of_isSmoothDisc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {D : Set M} (h : IsSmoothDisc I D) :
    IsConnected D := by
  obtain ⟨d, hd, -, -, rfl⟩ := h
  exact (Metric.isConnected_closedBall zero_le_one).image _ hd.continuous.continuousOn

/-- The open unit disc of the plane is not a smooth closed disc: it is not compact. -/
theorem not_isSmoothDisc_ball :
    ¬ IsSmoothDisc (𝓡 2) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro h
  have h2 : IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (isCompact_of_isSmoothDisc h).isClosed
  have h3 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball _ one_ne_zero]
    simp
  rw [h2.closure_eq] at h3
  simp at h3

/-- A smooth closed disc is not the whole manifold: the immersion of the plane is injective, so
the points outside the closed unit disc go outside the disc. -/
theorem not_isSmoothDisc_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] : ¬ IsSmoothDisc I (Set.univ : Set M) := by
  rintro ⟨d, -, hinj, -, hD⟩
  have h2 : d (EuclideanSpace.single 0 2) ∈ d '' Metric.closedBall 0 1 := by
    rw [hD]
    exact Set.mem_univ _
  obtain ⟨w, hw, hw2⟩ := h2
  rw [hinj hw2] at hw
  simp at hw

/-- A point is not a smooth closed disc. -/
theorem not_isSmoothDisc_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (x : M) : ¬ IsSmoothDisc I ({x} : Set M) := by
  rintro ⟨d, -, hinj, -, hD⟩
  have h0 : d 0 ∈ ({x} : Set M) := by
    rw [← hD]
    exact ⟨0, by simp, rfl⟩
  have h1 : d (EuclideanSpace.single 0 1) ∈ ({x} : Set M) := by
    rw [← hD]
    exact ⟨_, by simp, rfl⟩
  have h := hinj (h0.trans h1.symm)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h2

/-- Example. The sphere with the two parallel circles is cut along the equator, and capped, to
the two spheres with one circle each. -/
theorem exists_isCutAlong_sphereCircles (a : ℝ) (ha : 0 < a ∧ a < 1) :
    ∃ (c : Knot.Link (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1)
      (g : PartialDiffeomorph (𝓡 2) (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊕
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞),
      (∀ t, (c 0 t : EuclideanSpace ℝ (Fin 3)) = !₂[1 * Real.cos t, 1 * Real.sin t, 0]) ∧
        IsCutAlong (sphereCircles a ha) (twoSpheres a ha) c g :=
  ⟨equatorLink, sphereCut Sum.inl, fun _ => rfl, sphereCut_spec _⟩

/-- The sphere cut along a simple closed curve and capped is never a sphere again.  By the
Jordan curve theorem the curve separates the sphere, while the complement of two disjoint
closed discs in a sphere is connected. -/
theorem not_isCutAlong_onSphere {n n' : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n)
    (L' : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n')
    (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) (i₀' : Fin n')
    (c : Knot.Link (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1)
    (g : PartialDiffeomorph (𝓡 2) (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) :
    ¬ IsCutAlong (onSphere L hL i₀) (onSphere L' hL' i₀') c g := by
  rintro ⟨hsrc, ⟨D₁, D₂, hD₁, hD₂, hdisj, htgt⟩, -⟩
  exact false_of_cut_S2_S2 c g.toOpenPartialHomeomorph hsrc hD₁ hD₂ hdisj htgt

/-- A link on the sphere never destabilises to a link on the sphere, along a vertical annulus or
along an annulus isotopic to a vertical one. -/
theorem not_isVerticalDestabilisation_onSphere {n n' : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n)
    (L' : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n')
    (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) (i₀' : Fin n') :
    ¬ IsVerticalDestabilisation (onSphere L hL i₀) (onSphere L' hL' i₀') := by
  rintro ⟨c, g, -, hcut, -⟩
  exact not_isCutAlong_onSphere L hL i₀ L' hL' i₀' c g hcut

theorem not_isDestabilisation_onSphere {n n' : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n)
    (L' : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n')
    (hL' : ∀ i t, 0 < ((L' i t).2 : ℝ) ∧ ((L' i t).2 : ℝ) < 1) (i₀' : Fin n') :
    ¬ IsDestabilisation (onSphere L hL i₀) (onSphere L' hL' i₀') := by
  rintro ⟨c, ψ, g, -, -, -, hcut, -⟩
  exact not_isCutAlong_onSphere L hL i₀ L' hL' i₀' c g hcut

/-- The caps of a destabilisation.  The new surface contains two disjoint smooth closed discs
which the projection of the new link does not meet.  Each of them is compact and connected, has
more than one point and is not the whole surface. -/
theorem IsDestabilisation.exists_caps {P Q : SurfaceLink} (h : IsDestabilisation P Q) :
    ∃ D₁ D₂ : Set Q.S, IsSmoothDisc Q.model D₁ ∧ IsSmoothDisc Q.model D₂ ∧ Disjoint D₁ D₂ ∧
      (IsCompact D₁ ∧ IsConnected D₁ ∧ D₁.Nontrivial ∧ D₁ ≠ Set.univ) ∧
      (IsCompact D₂ ∧ IsConnected D₂ ∧ D₂.Nontrivial ∧ D₂ ≠ Set.univ) ∧
      ∀ p ∈ Q.link.carrier, p.1 ∉ D₁ ∪ D₂ := by
  obtain ⟨c, ψ, g, -, -, hdisj, ⟨hsrc, ⟨D₁, D₂, hD₁, hD₂, hD, htgt⟩, -⟩, himg⟩ := h
  have key : ∀ D : Set Q.S, IsSmoothDisc Q.model D →
      IsCompact D ∧ IsConnected D ∧ D.Nontrivial ∧ D ≠ Set.univ := fun D hD =>
    ⟨isCompact_of_isSmoothDisc hD, isConnected_of_isSmoothDisc hD,
      ((isConnected_of_isSmoothDisc hD).nonempty.exists_eq_singleton_or_nontrivial).resolve_left
        (fun ⟨x, hx⟩ => not_isSmoothDisc_singleton x (hx ▸ hD)),
      fun hu => not_isSmoothDisc_univ (hu ▸ hD)⟩
  refine ⟨D₁, D₂, hD₁, hD₂, hD, key D₁ hD₁, key D₂ hD₂, ?_⟩
  rw [← himg]
  rintro _ ⟨q, ⟨p, hp, rfl⟩, rfl⟩
  have hq : ((ψ 1).symm p).1 ∈ g.source := by
    rw [hsrc]
    intro hc
    exact Set.disjoint_left.1 hdisj ⟨(ψ 1).symm p, ⟨hc, Set.mem_univ _⟩, by simp⟩ hp
  have h2 := g.toOpenPartialHomeomorph.map_source hq
  rw [show g.toOpenPartialHomeomorph.target = g.target from rfl, htgt] at h2
  exact h2

/-! ### A destabilisation along an annulus which is not vertical -/

/-- Moving the link by an isotopy of the thickened surface does not change the pairs to which it
destabilises: the annulus of the destabilisation is moved along.  So the link is only considered
up to isotopy, and the annulus need not be vertical. -/
theorem IsDestabilisation.withLink_of_isotopy {P Q : SurfaceLink} (h : IsDestabilisation P Q)
    (φ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => φ p.1 p.2))
    (hφ0 : φ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hL : L.carrier = φ 1 '' P.link.carrier) :
    IsDestabilisation (P.withLink L h₁ h₂) Q := by
  obtain ⟨c, ψ, g, hψ, hψ0, hdisj, hcut, himg⟩ := h
  refine ⟨c, fun u => (ψ u).trans (φ u), g, hφ.comp (contMDiff_fst.prodMk hψ), ?_, ?_, hcut, ?_⟩
  · show (ψ 0).trans (φ 0) = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞
    rw [hψ0, hφ0]
    rfl
  · show Disjoint (((ψ 1).trans (φ 1)) '' (c.carrier ×ˢ Set.univ)) L.carrier
    rw [Diffeomorph.coe_trans, Set.image_comp, hL]
    exact (Set.disjoint_image_iff (φ 1).injective).2 hdisj
  · have h1 : ((ψ 1).trans (φ 1)).symm '' L.carrier = (ψ 1).symm '' P.link.carrier := by
      rw [hL]
      ext x
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by simp⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨φ 1 p, ⟨p, hp, rfl⟩, by simp⟩
    show (fun p : P.S × unitInterval => (g p.1, p.2)) '' (((ψ 1).trans (φ 1)).symm '' L.carrier) =
      Q.link.carrier
    rw [h1]
    exact himg

/-- The two circles of latitude at the levels `1/3` and `2/3`, before the upper one is turned:
they destabilise, along the vertical annulus over the equator, to two spheres. -/
theorem isVerticalDestabilisation_sphereTwoLevels :
    IsVerticalDestabilisation sphereTwoLevels twoSpheresLevels := by
  refine ⟨equatorLink, sphereCut Sum.inl, rfl, sphereCut_spec _, ?_, ?_⟩
  · intro (i : Fin 2) t
    refine not_mem_carrier_equatorLink
      (x := latitude (4 / 5) (splitHeight i) (splitHeight_sq i) t) ?_
    rw [heightS2_latitude]
    fin_cases i <;> norm_num [splitHeight]
  · intro (i : Fin 2) t
    fin_cases i
    · refine Prod.ext ?_ rfl
      refine (sphereCut_apply_of_pos Sum.inl
        (x := latitude (4 / 5) (splitHeight 0) (splitHeight_sq 0) t) ?_).symm
      rw [heightS2_latitude, splitHeight_zero]
      norm_num
    · refine Prod.ext ?_ rfl
      refine (sphereCut_apply_of_neg Sum.inl
        (x := latitude (4 / 5) (splitHeight 1) (splitHeight_sq 1) t) ?_).symm
      rw [heightS2_latitude, splitHeight_one]
      norm_num

/-- Example. The two circles whose projections cross destabilise to two spheres with one circle
each: the upper circle is turned back by an isotopy of the thickened sphere, which moves the
vertical annulus over the equator to an annulus which is not vertical. -/
theorem isDestabilisation_sphereCrossing : IsDestabilisation sphereCrossing twoSpheresLevels :=
  (isDestabilisation_of_isVerticalDestabilisation
    isVerticalDestabilisation_sphereTwoLevels).withLink_of_isotopy levelTwist contMDiff_levelTwist
    levelTwist_zero crossingLink sphereCrossing.mem_interior sphereCrossing.meets
    carrier_crossingLink

/-- Turning the upper circle is an isotopy of links in the thickened sphere: the two circles
whose projections cross are isotopic to the two parallel circles at the same levels. -/
theorem isIsotopic_sphereTwoLevels_sphereCrossing : IsIsotopic sphereTwoLevels sphereCrossing :=
  ⟨crossingLink, sphereCrossing.mem_interior, sphereCrossing.meets,
    isotopic_twoLevelLink_crossingLink.equivalent, rfl⟩

/-- The end of the isotopy is an isomorphism of the two pairs, which is not of product form. -/
theorem isIsomorphic_sphereTwoLevels_sphereCrossing :
    IsIsomorphic sphereTwoLevels sphereCrossing :=
  isIsomorphic_withLink_of_isotopy sphereTwoLevels levelTwist contMDiff_levelTwist
    levelTwist_zero crossingLink sphereCrossing.mem_interior sphereCrossing.meets
    carrier_crossingLink.symm

/-- The two circles whose projections cross and the two spheres with one circle each are stably
equivalent as oriented links: by the isotopy and a destabilisation along a vertical annulus. -/
theorem orientedStablyEquivalent_sphereCrossing :
    OrientedStablyEquivalent sphereCrossing twoSpheresLevels :=
  Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inl isIsotopic_sphereTwoLevels_sphereCrossing)))
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inr isVerticalDestabilisation_sphereTwoLevels)))

theorem stablyEquivalent_sphereCrossing : StablyEquivalent sphereCrossing twoSpheresLevels :=
  Relation.EqvGen.rel _ _ (Or.inr isDestabilisation_sphereCrossing)

/-- A link on the sphere whose projection to the sphere is connected admits no destabilisation
along a vertical annulus: a curve which misses the projection cuts off a disc without link. -/
theorem not_isVerticalDestabilisation_of_isPreconnected_shadow {n : ℕ}
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) (i₀ : Fin n)
    (hproj : IsPreconnected (Prod.fst '' L.carrier)) (Q : SurfaceLink) :
    ¬ IsVerticalDestabilisation (onSphere L hL i₀) Q := by
  rintro ⟨c, g, hn, ⟨hsrc, ⟨D₁, D₂, hD₁, hD₂, hdisj, htgt⟩, -⟩, hmiss, hlink⟩
  have hn' : n = Q.n := hn
  have hmiss' : ∀ (i : Fin n) (t : ℝ), (L i t).1 ∉ c.carrier := hmiss
  have hlink' : ∀ (i : Fin n) (t : ℝ), Q.link (Fin.cast hn' i) t = (g (L i t).1, (L i t).2) :=
    hlink
  have hsub : Prod.fst '' L.carrier ⊆ g.source := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    rw [hsrc]
    exact hmiss' i t
  have himg : Prod.fst '' Q.link.carrier = g '' (Prod.fst '' L.carrier) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hq
      have h1 := hlink' (Fin.cast hn'.symm j) t
      rw [Fin.cast_cast, Fin.cast_eq_self] at h1
      exact ⟨(L (Fin.cast hn'.symm j) t).1, ⟨_, L.apply_mem_carrier _ _, rfl⟩, by rw [h1]⟩
    · rintro ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := (Knot.Link.mem_carrier (L := L)).1 hp
      exact ⟨Q.link (Fin.cast hn' i) t, Q.link.apply_mem_carrier _ _, by rw [hlink' i t]⟩
  have hQ : IsPreconnected (Prod.fst '' Q.link.carrier) := by
    rw [himg]
    exact hproj.image _ (g.toOpenPartialHomeomorph.continuousOn.mono hsub)
  have := Q.preconnectedSpace_of_isPreconnected_shadow hQ
  exact false_of_cut_S2_of_preconnectedSpace Q c (hmiss' i₀ 0) g.toOpenPartialHomeomorph hsrc
    hD₁ hD₂ hdisj htgt

/-- The two circles whose projections cross admit no destabilisation along a vertical annulus,
but they are not irreducible: the annulus of a destabilisation has to be moved by an isotopy. -/
theorem not_isVerticalDestabilisation_sphereCrossing (Q : SurfaceLink) :
    ¬ IsVerticalDestabilisation sphereCrossing Q :=
  not_isVerticalDestabilisation_of_isPreconnected_shadow _ _ _ isPreconnected_shadow_crossingLink Q

theorem not_isIrreducible_sphereCrossing : ¬ IsIrreducible sphereCrossing :=
  fun h => h ⟨_, isDestabilisation_sphereCrossing⟩

/-- The knot on the sphere is not stably equivalent to the two circles whose projections cross:
the numbers of components differ. -/
theorem not_stablyEquivalent_sphereKnot_sphereCrossing :
    ¬ StablyEquivalent (sphereKnot (1 / 2) (by norm_num)) sphereCrossing :=
  fun h => absurd (show (1 : ℕ) = 2 from h.n_eq) (by decide)

/-! ### A destabilisation which lowers the genus -/

noncomputable section

/-- The torus `Circle × Circle`, with its standard orientation, and the meridian
`t ↦ (exp (i t), 1)` at the level `1/2` of the interval. -/
def meridianOnTorus : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := 1
  link :=
    { toFun := fun _ t => ((Circle.exp t, 1), ⟨1 / 2, by norm_num, by norm_num⟩)
      contMDiff' := torusMeridianLink.contMDiff'
      periodic' := torusMeridianLink.periodic'
      mfderiv_ne_zero' := torusMeridianLink.mfderiv_ne_zero'
      injective' := torusMeridianLink.injective' }
  mem_interior := fun _ _ => ⟨one_half_pos, one_half_lt_one⟩
  meets := fun _ => ⟨0, 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

/-- The unit sphere with the equator `t ↦ (cos t, sin t, 0)` at the level `1/2` of the
interval. -/
def equatorOnSphere : SurfaceLink :=
  onSphere
    { toFun := fun _ t =>
        (⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
      contMDiff' := equatorKnot.contMDiff'
      periodic' := equatorKnot.periodic'
      mfderiv_ne_zero' := equatorKnot.mfderiv_ne_zero'
      injective' := equatorKnot.injective' }
    (fun _ _ => ⟨one_half_pos, one_half_lt_one⟩) 0

end

/-- Example. The meridian knot of the thickened torus destabilises to the unknot of the thickened
sphere: the torus is cut along a parallel of the meridian, which the knot does not meet, the two
boundary circles are capped by discs, and the meridian becomes the equator, at the same level. -/
theorem isVerticalDestabilisation_meridianOnTorus :
    IsVerticalDestabilisation meridianOnTorus equatorOnSphere := by
  obtain ⟨ε, hε, hcut⟩ := exists_torusCut
  exact ⟨torusParallelLink, torusCut ε hε, rfl, hcut, fun _ t => meridian_notMem_carrier t,
    fun _ t => Prod.ext (torusCut_meridian hε t).symm rfl⟩

/-- A destabilisation can lower the genus of the surface: a knot in a thickened torus
destabilises to a knot in a thickened sphere. -/
theorem exists_isVerticalDestabilisation_torus_sphere :
    ∃ P Q : SurfaceLink, Nonempty (P.S ≃ₜ Circle × Circle) ∧
      Nonempty (Q.S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ P.n = 1 ∧
      IsVerticalDestabilisation P Q :=
  ⟨_, _, ⟨Homeomorph.refl _⟩, ⟨Homeomorph.refl _⟩, rfl,
    isVerticalDestabilisation_meridianOnTorus⟩

/-- Example of a destabilisation along an annulus which does not separate: the vertical annulus
over a parallel of the torus. The result is connected, a sphere, and carries the equator. -/
theorem isDestabilisation_meridianOnTorus : IsDestabilisation meridianOnTorus equatorOnSphere :=
  isDestabilisation_of_isVerticalDestabilisation isVerticalDestabilisation_meridianOnTorus

/-- The meridian knot of the thickened torus is not irreducible, and the equator of the
thickened sphere, to which it destabilises, is irreducible. -/
theorem not_isIrreducible_meridianOnTorus : ¬ IsIrreducible meridianOnTorus :=
  not_isIrreducible_of_isDestabilisation isDestabilisation_meridianOnTorus

theorem isIrreducible_equatorOnSphere : IsIrreducible equatorOnSphere :=
  isIrreducible_onSphere_knot _ _

/-- The meridian knot of the thickened torus and the equator of the thickened sphere are not
isomorphic, although they are stably equivalent: a torus is not homeomorphic to a sphere. -/
theorem not_isIsomorphic_meridianOnTorus : ¬ IsIsomorphic meridianOnTorus equatorOnSphere :=
  fun h => h.nonempty_homeomorph.elim fun e =>
    (Circle.isEmpty_homeomorph_prod_sphere Circle).false e

/-- The meridian knot of the thickened torus is stably equivalent to the equator of the thickened
sphere, as an oriented knot and as a subset. -/
theorem orientedStablyEquivalent_meridianOnTorus :
    OrientedStablyEquivalent meridianOnTorus equatorOnSphere :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr isVerticalDestabilisation_meridianOnTorus))

theorem stablyEquivalent_meridianOnTorus : StablyEquivalent meridianOnTorus equatorOnSphere :=
  Relation.EqvGen.rel _ _ (Or.inr isDestabilisation_meridianOnTorus)

/-! ### Diffeomorphisms of product form: a rotation, and the orientation of the surface -/

noncomputable section

attribute [local instance] fact_finrank_three

/-- The cyclic permutation `(x, y, z) ↦ (z, x, y)` of the coordinates of `ℝ³`: the rotation by a
third of a turn about the diagonal. -/
def cycleCoords : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

theorem cycleCoords_apply (x : EuclideanSpace ℝ (Fin 3)) :
    cycleCoords x = !₂[x 2, x 0, x 1] := by
  ext i
  fin_cases i
  · simp [cycleCoords, LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  · simp [cycleCoords, LinearIsometryEquiv.piLpCongrLeft_apply]
  · simp [cycleCoords, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem det_cycleCoords :
    LinearMap.det (cycleCoords.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (cycleCoords.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [cycleCoords_apply]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The rotation `(x, y, z) ↦ (z, x, y)` of the unit sphere of `ℝ³`, as a diffeomorphism. -/
def sphereTurn : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := Manifold.sphereEquiv cycleCoords
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) cycleCoords).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) cycleCoords.symm).of_le le_top

/-- A rotation preserves the orientation of the sphere: its determinant is `1`. -/
theorem preserves_sphereTurn :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) sphereTurn :=
  (Manifold.preserves_sphereEquiv_iff 2 cycleCoords).2 (by rw [det_cycleCoords]; exact one_pos)

theorem turnedPoint_mem (t : ℝ) :
    !₂[3 / 5, 4 / 5 * Real.cos t, 4 / 5 * Real.sin t] ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The rotation carries the circle of latitude at height `3/5` to the circle
`t ↦ (3/5, 4/5 cos t, 4/5 sin t)`, parameter by parameter. -/
theorem sphereTurn_latitude (t : ℝ) :
    sphereTurn ⟨!₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 3 / 5],
        latitudeAux_mem (by norm_num) t⟩ =
      ⟨!₂[3 / 5, 4 / 5 * Real.cos t, 4 / 5 * Real.sin t], turnedPoint_mem t⟩ := by
  apply Subtype.ext
  show cycleCoords !₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 3 / 5] = _
  rw [cycleCoords_apply]
  simp

theorem turnedCurve_eq (a : unitInterval) :
    (fun (_ : Fin 1) (t : ℝ) =>
      ((⟨!₂[3 / 5, 4 / 5 * Real.cos t, 4 / 5 * Real.sin t], turnedPoint_mem t⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), a)) =
      ((circleLink a).mapDiffeo
        (sphereTurn.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).toFun := by
  funext i t
  exact Prod.ext (sphereTurn_latitude t).symm rfl

/-- The unit sphere with the circle `t ↦ (3/5, 4/5 cos t, 4/5 sin t)` at the level `a` of the
interval.  The rotation `(x, y, z) ↦ (z, x, y)` of the sphere carries the circle of latitude of
`sphereKnot a` to this circle. -/
def sphereKnotTurned (a : ℝ) (ha : 0 < a ∧ a < 1) : SurfaceLink :=
  onSphere
    { toFun := fun _ t =>
        (⟨!₂[3 / 5, 4 / 5 * Real.cos t, 4 / 5 * Real.sin t], turnedPoint_mem t⟩,
          ⟨a, ha.1.le, ha.2.le⟩)
      contMDiff' := fun i => by
        have h := ((circleLink ⟨a, ha.1.le, ha.2.le⟩).mapDiffeo
          (sphereTurn.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).contMDiff' i
        rw [← turnedCurve_eq] at h
        exact h
      periodic' := fun i => by
        have h := ((circleLink ⟨a, ha.1.le, ha.2.le⟩).mapDiffeo
          (sphereTurn.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).periodic' i
        rw [← turnedCurve_eq] at h
        exact h
      mfderiv_ne_zero' := fun i => by
        have h := ((circleLink ⟨a, ha.1.le, ha.2.le⟩).mapDiffeo
          (sphereTurn.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).mfderiv_ne_zero' i
        rw [← turnedCurve_eq] at h
        exact h
      injective' := by
        have h := ((circleLink ⟨a, ha.1.le, ha.2.le⟩).mapDiffeo
          (sphereTurn.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).injective'
        rw [← turnedCurve_eq] at h
        exact h }
    (fun _ _ => ha) 0

end

/-- Example. A rotation of the sphere gives a diffeomorphism of product form which is not the
identity: the rotation `(x, y, z) ↦ (z, x, y)` preserves the orientation of the sphere and
carries the circle of latitude `t ↦ (4/5 cos t, 4/5 sin t, 3/5)` to the circle
`t ↦ (3/5, 4/5 cos t, 4/5 sin t)`, parameter by parameter, and the levels agree. -/
theorem isProductIsomorphic_sphereKnot_turned (a : ℝ) (ha : 0 < a ∧ a < 1) :
    IsProductIsomorphic (sphereKnot a ha) (sphereKnotTurned a ha) :=
  ⟨sphereTurn, rfl, preserves_sphereTurn, fun _ t => Prod.ext (sphereTurn_latitude t).symm rfl⟩

/-- The two circles are stably equivalent as oriented knots, by the rotation. -/
theorem orientedStablyEquivalent_sphereKnot_turned (a : ℝ) (ha : 0 < a ∧ a < 1) :
    OrientedStablyEquivalent (sphereKnot a ha) (sphereKnotTurned a ha) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl (isProductIsomorphic_sphereKnot_turned a ha)))

/-- The diffeomorphism of the surfaces has to preserve orientation.  Let `f` be an
orientation-reversing diffeomorphism from the surface of `P` onto the surface of `Q` such that
`f × id` carries each component of the link of `P` to the component of the link of `Q` with the
same label.  If `P` has a Gauss diagram of nonzero writhe, then `P` and `Q` are not related by a
diffeomorphism of product form: such a diffeomorphism keeps the writhe, and `f × id` changes its
sign. -/
theorem not_isProductIsomorphic_of_orientation_reversing {P Q : SurfaceLink}
    (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S) (h : P.n = Q.n)
    (hf : P.orientation.Reverses Q.orientation f)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (f (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) (hw : G.writhe ≠ 0) :
    ¬ IsProductIsomorphic P Q := by
  intro hPQ
  obtain ⟨h', hQ⟩ := hPQ.hasGaussDiagram hG
  exact hw (HasGaussDiagram.writhe_eq_zero_of_changeSigns h' h hQ
    (hG.of_reversing_diffeomorph f h hf hl))

/-- Example. The virtual Hopf link in the thickened torus and the same link in the torus with the
reversed orientation are not related by a diffeomorphism of product form.  The pair `hopfPair` is
the torus `Circle × Circle` with its standard orientation and the meridian `t ↦ (e^{it}, 1)` at
height `2/3` over the longitude `t ↦ (1, e^{it})` at height `1/3`; the pair
`hopfPair.reverseSurface` is the same torus with the opposite orientation and the same two curves.
The identity of the torus matches the links and reverses orientation; the one crossing is positive
in the first pair and negative in the second, and a diffeomorphism of product form keeps the sign
of a crossing. -/
theorem not_isProductIsomorphic_hopf_reverseSurface :
    hopfPair.orientation = Surface.torusOrientation ∧
      hopfPair.reverseSurface.orientation = -Surface.torusOrientation ∧
      (∀ t : ℝ, hopfPair.proj (0 : Fin 2) t = (Circle.exp t, 1) ∧
        hopfPair.height (0 : Fin 2) t = 2 / 3) ∧
      (∀ t : ℝ, hopfPair.proj (1 : Fin 2) t = (1, Circle.exp t) ∧
        hopfPair.height (1 : Fin 2) t = 1 / 3) ∧
      (∀ (i : Fin 2) (t : ℝ), hopfPair.reverseSurface.link i t = hopfPair.link i t) ∧
      ¬ IsProductIsomorphic hopfPair hopfPair.reverseSurface :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    not_isProductIsomorphic_of_orientation_reversing
      (Diffeomorph.refl hopfPair.model hopfPair.S ∞) rfl (reverses_refl_reverseSurface hopfPair)
      (fun _ _ => rfl) hopfPair_hasGaussDiagram (by decide)⟩

/-- The cut of a destabilisation has to preserve orientation.  Let `g` be an orientation-reversing
diffeomorphism from an open subset of the surface of `P` that contains the projection of the link
of `P` onto an open subset of the surface of `Q`, such that `g × id` carries each component of the
link of `P` to the component of the link of `Q` with the same label.  If `P` has a Gauss diagram
of nonzero writhe, then `Q` is not a destabilisation of `P` along a vertical annulus. -/
theorem not_isVerticalDestabilisation_of_orientation_reversing {P Q : SurfaceLink}
    (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (h : P.n = Q.n)
    (hsrc : ∀ i t, (P.link i t).1 ∈ g.source)
    (ho : ∀ x ∈ g.source, P.orientation.PreservesAt (-Q.orientation) g x)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) (hw : G.writhe ≠ 0) :
    ¬ IsVerticalDestabilisation P Q := by
  intro hPQ
  obtain ⟨h', hQ⟩ := hPQ.hasGaussDiagram hG
  exact hw (HasGaussDiagram.writhe_eq_zero_of_changeSigns h' h hQ
    (hG.of_reversing_partialDiffeomorph g h hsrc ho hl))

/-! ### The lower boundary surface: turning the thickened sphere over -/

noncomputable section

attribute [local instance] fact_finrank_three

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of the unit sphere of `ℝ³` in the plane of the
equator, as a diffeomorphism. -/
def sphereMirror : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := Manifold.sphereEquiv
    (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) _).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) _).of_le le_top

/-- The reflection in the plane of the equator reverses the orientation of the sphere. -/
theorem reverses_sphereMirror :
    (Manifold.sphereOrientation 2).Reverses (Manifold.sphereOrientation 2) sphereMirror := by
  refine (Manifold.reverses_sphereEquiv_iff 2 _).2 ?_
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
  have h : LinearMap.det ((Submodule.span ℝ
      {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := h1
  rw [h]
  norm_num

/-- The reflection fixes the points of the equator. -/
theorem sphereMirror_equator (t : ℝ) :
    sphereMirror ⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩ =
      ⟨!₂[Real.cos t, Real.sin t, 0], equatorPoint_mem t⟩ := by
  apply Subtype.ext
  show (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ.reflection
    !₂[Real.cos t, Real.sin t, 0] = !₂[Real.cos t, Real.sin t, 0]
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_single_left]

end

/-- The reversal of the unit interval reverses its orientation. -/
theorem reverses_levelFlip :
    (Manifold.Orientation.icc 0 1).Reverses (Manifold.Orientation.icc 0 1) levelFlip := by
  intro z
  refine Manifold.Orientation.icc_preservesAt_neg_icc_of_neg 0 1 0 1 (fun t => 1 - t)
    (contDiff_const.sub contDiff_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) z ?_
  have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := by
    simpa using (hasDerivAt_id (z : ℝ)).const_sub 1
  rw [hd.deriv]
  exact neg_one_lt_zero

/-- The clause on the lower boundary surface is independent of the other clauses of an
isomorphism.  The equator of the thickened sphere at the level one half is isomorphic to itself.
Turning the thickened sphere over, by the reflection `(x, y, z) ↦ (x, y, -z)` of the sphere times
the reversal `s ↦ 1 - s` of the interval, preserves the orientation of the thickened sphere and
carries the equator onto itself, but it carries the upper boundary sphere onto the lower one:
among the clauses of an isomorphism, only the one on the lower boundary surface excludes it. -/
theorem isIsomorphic_equatorOnSphere_lower_clause :
    IsIsomorphic equatorOnSphere equatorOnSphere ∧
      ∃ Φ : (equatorOnSphere.S × unitInterval) ≃ₘ⟮equatorOnSphere.model.prod (𝓡∂ 1),
          equatorOnSphere.model.prod (𝓡∂ 1)⟯ (equatorOnSphere.S × unitInterval),
        equatorOnSphere.thickenedOrientation.Preserves equatorOnSphere.thickenedOrientation Φ ∧
          Φ '' equatorOnSphere.link.carrier = equatorOnSphere.link.carrier ∧
          (∀ p, (Φ p).2 = 0 ↔ p.2 = 1) ∧ ¬ ∀ p, (Φ p).2 = 0 ↔ p.2 = 0 := by
  have hfix : ∀ p ∈ equatorOnSphere.link.carrier, sphereMirror.prodCongr levelFlip p = p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    refine Prod.ext (sphereMirror_equator t) (Subtype.ext ?_)
    show (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  have htop : ∀ p : equatorOnSphere.S × unitInterval,
      (sphereMirror.prodCongr levelFlip p).2 = 0 ↔ p.2 = 1 := by
    rintro ⟨x, s⟩
    show levelFlip s = 0 ↔ s = 1
    constructor
    · intro h
      have h1 : (levelFlip s : ℝ) = 0 := by rw [h]; rfl
      rw [levelFlip_coe] at h1
      exact Subtype.ext (by show (s : ℝ) = 1; linarith)
    · rintro rfl
      exact Subtype.ext (by rw [levelFlip_coe]; simp)
  refine ⟨isIsomorphic_refl _, sphereMirror.prodCongr levelFlip, ?_, ?_, htop, ?_⟩
  · have h := Manifold.Orientation.Preserves.prodMap reverses_sphereMirror reverses_levelFlip
      (sphereMirror.mdifferentiable (by simp)) (levelFlip.mdifferentiable (by simp))
    rw [Manifold.Orientation.neg_prod_neg] at h
    exact h
  · exact (Set.image_congr (g := id) hfix).trans (Set.image_id _)
  · intro h
    have h1 := (htop (⟨!₂[Real.cos 0, Real.sin 0, 0], equatorPoint_mem 0⟩, 1)).2 rfl
    have h2 := (h _).1 h1
    exact zero_ne_one h2.symm

/-- The clause on the orientation is independent of the other clauses of an isomorphism.  The
equator of the thickened sphere at the level one half is isomorphic to itself.  The reflection
`(x, y, z) ↦ (x, y, -z)` of the sphere times the identity of the interval carries the lower
boundary sphere onto itself and the equator onto itself, but it reverses the orientation of the
thickened sphere: among the clauses of an isomorphism, only the one on the orientation excludes
it. -/
theorem isIsomorphic_equatorOnSphere_orientation_clause :
    IsIsomorphic equatorOnSphere equatorOnSphere ∧
      ∃ Φ : (equatorOnSphere.S × unitInterval) ≃ₘ⟮equatorOnSphere.model.prod (𝓡∂ 1),
          equatorOnSphere.model.prod (𝓡∂ 1)⟯ (equatorOnSphere.S × unitInterval),
        (∀ p, (Φ p).2 = 0 ↔ p.2 = 0) ∧
          Φ '' equatorOnSphere.link.carrier = equatorOnSphere.link.carrier ∧
          ¬ equatorOnSphere.thickenedOrientation.Preserves
            equatorOnSphere.thickenedOrientation Φ := by
  have hfix' : ∀ p ∈ equatorOnSphere.link.carrier,
      sphereMirror.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞) p = p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    exact Prod.ext (sphereMirror_equator t) rfl
  refine ⟨isIsomorphic_refl _, sphereMirror.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞),
    fun _ => Iff.rfl, ?_, ?_⟩
  · exact (Set.image_congr (g := id) hfix').trans (Set.image_id _)
  · intro h
    have h' := Manifold.Orientation.Preserves.prodMap reverses_sphereMirror
      (Manifold.Orientation.preserves_diffeomorph_refl (Manifold.Orientation.icc 0 1))
      (sphereMirror.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).mdifferentiable (by simp))
    rw [Manifold.Orientation.neg_prod] at h'
    exact (h (⟨!₂[Real.cos 0, Real.sin 0, 0], equatorPoint_mem 0⟩, 0)).not_neg (h' _)

/-! ### Classical links in the thickened torus -/

/-- Example. Every link of `ℝ³` sits in a thickened torus, and there it destabilises to a link
in the thickened sphere.  The pair `torusLift L` is the torus `Circle × Circle` with its
standard orientation and the image of the link `L` under the map
`(x, y, z) ↦ ((e^{i 2 arctan x}, e^{i 2 arctan y}), 1/2 + arctan z / π)`, which wraps the plane
around the torus.  The projection of this link does not meet the parallel `w = -1` of the
meridian, and the torus cut along this parallel and capped is the sphere.  So the pair
destabilises, along the vertical annulus over the parallel, to a link in the thickened sphere,
which has the Gauss diagrams of the link in the thickened torus. -/
theorem exists_isVerticalDestabilisation_torusLift {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    (torusLift L).orientation = Surface.torusOrientation ∧
      (∀ (i : Fin (n + 1)) (t : ℝ),
        ((torusLift L).link i t).1 =
            (Circle.exp (2 * Real.arctan (L i t 0)), Circle.exp (2 * Real.arctan (L i t 1))) ∧
          (((torusLift L).link i t).2 : ℝ) = 1 / 2 + Real.arctan (L i t 2) / Real.pi) ∧
      ∃ (K : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) (n + 1))
        (hK : ∀ i t, 0 < ((K i t).2 : ℝ) ∧ ((K i t).2 : ℝ) < 1),
        IsVerticalDestabilisation (torusLift L) (onSphere K hK 0) ∧
          ∀ G : GaussDiagramB (n + 1), (torusLift L).HasGaussDiagram G →
            (onSphere K hK 0).HasGaussDiagram G := by
  obtain ⟨ε, hε, ho⟩ := exists_preservesAt_torusCut
  obtain ⟨⟨hsrc, hdisc⟩, hmem, hmiss, hl⟩ := torusLift_cut_spec hε L
  have h : IsVerticalDestabilisation (torusLift L)
      (onSphere (sphereLiftLink ε hε L) (fun i t => liftLevel_mem_Ioo (L i t 2)) 0) :=
    ⟨torusParallelLink, torusCut ε hε, rfl, ⟨hsrc, hdisc, ho⟩, hmiss, hl⟩
  exact ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, sphereLiftLink ε hε L,
    fun i t => liftLevel_mem_Ioo (L i t 2), h,
    fun G hG => HasGaussDiagram.of_partialDiffeomorph (P := torusLift L)
      (Q := onSphere (sphereLiftLink ε hε L) (fun i t => liftLevel_mem_Ioo (L i t 2)) 0)
      (torusCut ε hε) rfl hmem ho hl hG⟩

/-- Every link of `ℝ³`, wrapped into the thickened torus as the pair `torusLift L` of the last
example, is stably equivalent to a link in the thickened sphere, as an oriented link and as a
subset. -/
theorem exists_stablyEquivalent_torusLift {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ∃ (K : Knot.Link ((𝓡 2).prod (𝓡∂ 1))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval) (n + 1))
      (hK : ∀ i t, 0 < ((K i t).2 : ℝ) ∧ ((K i t).2 : ℝ) < 1),
      OrientedStablyEquivalent (torusLift L) (onSphere K hK 0) ∧
        StablyEquivalent (torusLift L) (onSphere K hK 0) := by
  obtain ⟨-, -, K, hK, h, -⟩ := exists_isVerticalDestabilisation_torusLift L
  exact ⟨K, hK, Relation.EqvGen.rel _ _ (Or.inr (Or.inr h)),
    Relation.EqvGen.rel _ _ (Or.inr (isDestabilisation_of_isVerticalDestabilisation h))⟩

/-- Example. The cut of a destabilisation has to preserve orientation: there are two pairs, a
simple closed curve on the surface of the first, and a diffeomorphism `g` from the complement of
the curve onto the complement of two disjoint smooth closed discs in the surface of the second,
such that the projection of the first link does not meet the curve and the second link is the
first link carried along by `g` at the same levels, but `g` reverses orientation, and the second
pair is not a destabilisation of the first along a vertical annulus.  The first pair is a knot
with one positive crossing in the thickened torus, the curve is a parallel of the meridian which
the knot does not meet, and the second pair is a knot in the thickened sphere whose crossing is
negative. -/
theorem exists_reversing_cut_not_isVerticalDestabilisation :
    ∃ (P Q : SurfaceLink) (c : Knot.Link P.model P.S 1)
      (g : PartialDiffeomorph P.model Q.model P.S Q.S ∞) (h : P.n = Q.n),
      g.source = c.carrierᶜ ∧
        (∃ D₁ D₂ : Set Q.S, IsSmoothDisc Q.model D₁ ∧ IsSmoothDisc Q.model D₂ ∧ Disjoint D₁ D₂ ∧
          g.target = (D₁ ∪ D₂)ᶜ) ∧
        (∀ x ∈ g.source, P.orientation.PreservesAt (-Q.orientation) g x) ∧
        (∀ i t, (P.link i t).1 ∉ c.carrier) ∧
        (∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2)) ∧
        ¬ IsVerticalDestabilisation P Q := by
  obtain ⟨L, G, hG, hw⟩ := exists_torusLift_gaussDiagram_writhe_one
  obtain ⟨ε, hε, ho⟩ := exists_reversesAt_torusCut
  obtain ⟨⟨hsrc, hdisc⟩, hmem, hmiss, hl⟩ := torusLift_cut_spec hε L
  exact ⟨torusLift L, sphereLift ε hε L, torusParallelLink, torusCut ε hε, rfl, hsrc, hdisc, ho,
    hmiss, hl, not_isVerticalDestabilisation_of_orientation_reversing (torusCut ε hε) rfl hmem ho
      hl hG fun h0 => one_ne_zero (hw.symm.trans h0)⟩

/-! ### The example of the source: a circle which bounds a disc and the meridian of the torus -/

noncomputable section

/-- The torus `Circle × Circle`, with its standard orientation, and the small circle
`t ↦ (exp (i cos t), exp (i sin t))` at the level `1/2` of the interval.  The small circle is the
image of the unit circle of the plane under the covering map `(x, y) ↦ (exp (i x), exp (i y))` of
the torus by the plane: a simple closed curve which is null-homotopic. -/
def smallCircleOnTorus : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := 1
  link :=
    { toFun := fun _ t =>
        ((Circle.exp (Real.cos t), Circle.exp (Real.sin t)), ⟨1 / 2, by norm_num, by norm_num⟩)
      contMDiff' := smallCircleLink.contMDiff'
      periodic' := smallCircleLink.periodic'
      mfderiv_ne_zero' := smallCircleLink.mfderiv_ne_zero'
      injective' := smallCircleLink.injective' }
  mem_interior := fun _ _ => ⟨one_half_pos, one_half_lt_one⟩
  meets := fun _ => ⟨0, 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

end

/-- The example of the source.  On the torus, the small circle, which is null-homotopic, and the
meridian, which is not, are stably equivalent.  The small circle is isotopic to an oval which the
cut of the torus along a parallel of the meridian carries to a round circle of the sphere; a
rotation of the sphere carries the round circle to a circle of latitude; the circle of latitude
is isotopic to the equator; and the equator is a destabilisation of the meridian of the torus. -/
theorem orientedStablyEquivalent_smallCircleOnTorus :
    OrientedStablyEquivalent smallCircleOnTorus meridianOnTorus := by
  obtain ⟨ε, hε, hcut⟩ := exists_torusCut
  have h1 : smallCircleOnTorus.IsIsotopic (torusPair (ovalLink 1) (ovalLink_mem_interior 1)) :=
    ⟨ovalLink 1, ovalLink_mem_interior 1, _, isotopic_smallCircleLink_ovalLink.equivalent, rfl⟩
  have h2 : IsVerticalDestabilisation (torusPair (ovalLink 1) (ovalLink_mem_interior 1))
      (onSphere (roundKnot ε hε) (roundKnot_mem_interior hε) 0) :=
    ⟨torusParallelLink, torusCut ε hε, rfl, hcut, ovalLink_notMem_carrier, roundKnot_apply hε⟩
  have h3 : IsProductIsomorphic (onSphere (roundKnot ε hε) (roundKnot_mem_interior hε) 0)
      (onSphere (latitudeKnot (ε * (4 / 3))) (latitudeKnot_mem_interior _) 0) :=
    ⟨sphereSignTurn ε hε, rfl, preserves_sphereSignTurn hε, latitudeKnot_apply_eq hε⟩
  have h4 : (onSphere (latitudeKnot (ε * (4 / 3))) (latitudeKnot_mem_interior _) 0).IsIsotopic
      equatorOnSphere :=
    ⟨equatorKnot, _, _, (isotopic_latitudeKnot_equatorKnot _).equivalent, rfl⟩
  have e := orientedStablyEquivalent_equivalence
  exact e.trans (e.trans (e.trans (e.trans (Relation.EqvGen.rel _ _ (Or.inl h1))
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inr h2)))) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl h3))))
    (Relation.EqvGen.rel _ _ (Or.inl h4))) (e.symm orientedStablyEquivalent_meridianOnTorus)

/-- In the example of the source the two curves are not related on the torus itself: no
orientation-preserving diffeomorphism of the torus carries the small circle to a knot which is
isotopic to the meridian in the thickened torus.  A destabilisation is needed. -/
theorem not_isProductIsomorphic_isIsotopic_smallCircleOnTorus :
    ¬ ∃ Q, IsProductIsomorphic smallCircleOnTorus Q ∧ Q.IsIsotopic meridianOnTorus := by
  rintro ⟨Q, hPQ, hQ⟩
  have hQ' : meridianOnTorus.IsIsotopic Q := by
    obtain ⟨L, h₁, h₂, he, heq⟩ := hQ
    rw [heq]
    exact ⟨Q.link, Q.mem_interior, Q.meets, he.symm, rfl⟩
  obtain ⟨L, h₁, h₂, hL, rfl⟩ := hQ'
  obtain ⟨f, h, -, hl⟩ := hPQ
  exact not_equivalent_torusMeridianLink_of_map f.continuous
    (fun t => congrArg Prod.fst (hl (0 : Fin 1) t)) hL

/-- In the example of the source the two pairs are not isomorphic either: no diffeomorphism of
the thickened torus carries the small circle onto the meridian.  The small circle is the image of
a closed curve of the plane, so it is null-homotopic in the thickened torus, and the meridian is
not. -/
theorem not_isIsomorphic_smallCircleOnTorus :
    ¬ IsIsomorphic smallCircleOnTorus meridianOnTorus := by
  rintro ⟨Φ, -, -, hΦ⟩
  exact not_image_carrier_subset_torusMeridianLink (K := smallCircleLink) Real.continuous_cos
    Real.continuous_sin Real.cos_periodic Real.sin_periodic (fun _ => rfl) Φ.continuous
    Φ.injective hΦ.subset

/-! ### The two relations have their moves in common -/

/-- An ambient isotopy is a move of both relations.  If a smooth isotopy of the thickened surface
of `P`, which starts at the identity, carries the link of `P` to the link `L` at time one,
parameter by parameter, then the pair with the link `L` is isotopic to `P`, as an oriented link,
and isomorphic to `P`. -/
theorem isIsotopic_and_isIsomorphic_of_isotopy (P : SurfaceLink)
    (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hL : ∀ i t, ψ 1 (P.link i t) = L i t) :
    P.IsIsotopic (P.withLink L h₁ h₂) ∧ IsIsomorphic P (P.withLink L h₁ h₂) := by
  have h1 : P.link.mapDiffeo (ψ 1) = L := Knot.Link.ext fun i t => hL i t
  refine ⟨⟨L, h₁, h₂, ?_, rfl⟩, isIsomorphic_withLink_of_isotopy P ψ hψ h0 L h₁ h₂ ?_⟩
  · have hF : Knot.Link.IsSmoothFamily fun u : ℝ => P.link.mapDiffeo (ψ u) := fun i =>
      hψ.comp (contMDiff_fst.prodMk ((P.link.contMDiff i).comp contMDiff_snd))
    have h := Knot.Link.isotopic_of_isSmoothFamily hF 0 1
    have h0' : P.link.mapDiffeo (ψ 0) = P.link := by
      refine Knot.Link.ext fun i t => ?_
      rw [Knot.Link.mapDiffeo_apply, h0]
      rfl
    rw [h0', h1] at h
    exact h.equivalent
  · rw [← h1, Knot.Link.carrier_mapDiffeo]

/-- The pair `Q` arises from the pair `P` by an ambient isotopy: there is a smooth family `ψ` of
diffeomorphisms of the thickened surface of `P`, with `ψ 0` the identity, such that `Q` is the
pair with the surface of `P` and the link `ψ 1 ∘ P.link`, parameter by parameter. -/
def IsAmbientIsotopic (P Q : SurfaceLink) : Prop :=
  ∃ (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval))
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x),
    ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
        (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞ ∧
      (∀ i t, ψ 1 (P.link i t) = L i t) ∧ Q = P.withLink L h₁ h₂

/-- The two relations of stable equivalence have their moves in common, up to the difference
between an isotopy of the link and an isotopy of the thickened surface: the equivalence relation
generated by ambient isotopies, by isomorphisms of product form and by destabilisations along
vertical annuli is contained in `OrientedStablyEquivalent` and in `StablyEquivalent`. -/
theorem orientedStablyEquivalent_and_stablyEquivalent_of_eqvGen {P Q : SurfaceLink}
    (h : Relation.EqvGen (fun P Q : SurfaceLink =>
      IsAmbientIsotopic P Q ∨ IsProductIsomorphic P Q ∨ IsVerticalDestabilisation P Q) P Q) :
    OrientedStablyEquivalent P Q ∧ StablyEquivalent P Q := by
  have eo := orientedStablyEquivalent_equivalence
  have es := stablyEquivalent_equivalence
  induction h with
  | rel P Q h =>
    rcases h with ⟨ψ, L, h₁, h₂, hψ, h0, hL, rfl⟩ | h | h
    · obtain ⟨hi, hm⟩ := isIsotopic_and_isIsomorphic_of_isotopy P ψ hψ h0 L h₁ h₂ hL
      exact ⟨Relation.EqvGen.rel _ _ (Or.inl hi), Relation.EqvGen.rel _ _ (Or.inl hm)⟩
    · exact ⟨Relation.EqvGen.rel _ _ (Or.inr (Or.inl h)),
        Relation.EqvGen.rel _ _ (Or.inl (isIsomorphic_of_isProductIsomorphic h))⟩
    · exact ⟨Relation.EqvGen.rel _ _ (Or.inr (Or.inr h)),
        Relation.EqvGen.rel _ _ (Or.inr (isDestabilisation_of_isVerticalDestabilisation h))⟩
  | refl P => exact ⟨eo.refl P, es.refl P⟩
  | symm P Q _ ih => exact ⟨eo.symm ih.1, es.symm ih.2⟩
  | trans P Q R _ _ ih₁ ih₂ => exact ⟨eo.trans ih₁.1 ih₂.1, es.trans ih₁.2 ih₂.2⟩

/-! ### The example of the source, for links as subsets -/

/-- Example of an isomorphism which is not an isometry of the sphere: the circle of latitude at
the height `3/5` and the equator give isomorphic pairs.  The maps
`(x, y, z) ↦ (x, y, z cosh u - sinh u) / (cosh u - z sinh u)` of the sphere, applied at every
level, form an isotopy of the thickened sphere, and for `sinh u = 3/4` the map carries the circle
of latitude onto the equator. -/
theorem isIsomorphic_sphereKnot_equatorOnSphere :
    IsIsomorphic (sphereKnot (1 / 2) (by norm_num)) equatorOnSphere := by
  have key : sphereBoost (1 * Real.arsinh (3 / 5 / (4 / 5))) ''
      (circleLink ⟨1 / 2, by norm_num, by norm_num⟩).carrier = equatorKnot.carrier := by
    rw [← Knot.Link.carrier_mapDiffeo, one_mul]
    congr 1
    refine Knot.Link.ext fun i t => ?_
    rw [Knot.Link.mapDiffeo_apply]
    exact Prod.ext (Subtype.ext (boost_arsinh_latitudeAux (by norm_num) (by norm_num) t))
      (Subtype.ext rfl)
  exact isIsomorphic_withLink_of_isotopy (sphereKnot (1 / 2) (by norm_num))
    (fun u => sphereBoost (u * Real.arsinh (3 / 5 / (4 / 5)))) (contMDiff_sphereBoost_mul _)
    (by rw [zero_mul]; exact sphereBoost_zero) equatorKnot equatorOnSphere.mem_interior
    equatorOnSphere.meets key

noncomputable section

/-- The torus `Circle × Circle`, with its standard orientation, and the oval
`t ↦ (exp (i arctan (3 cos t / 4)), exp (12 i sin t / 5))` at the level `1/2` of the interval.
The oval is the image of a closed curve of the plane, an oval around the origin, under the
covering map `(x, y) ↦ (exp (i x), exp (i y))` of the torus by the plane: a simple closed curve
which is null-homotopic, like the small circle. -/
def ovalOnTorus : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := 1
  link :=
    { toFun := fun _ t =>
        ((Circle.exp (Real.arctan (3 * Real.cos t / 4)), Circle.exp (12 / 5 * Real.sin t)),
          ⟨1 / 2, by norm_num, by norm_num⟩)
      contMDiff' := ovalKnot.contMDiff'
      periodic' := ovalKnot.periodic'
      mfderiv_ne_zero' := ovalKnot.mfderiv_ne_zero'
      injective' := ovalKnot.injective' }
  mem_interior := fun _ _ => ⟨one_half_pos, one_half_lt_one⟩
  meets := fun _ => ⟨0, 0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

end

/-- The example of the source, for stable equivalence of links as subsets.  On the torus, the
oval, which is null-homotopic, and the meridian, which is not, are stably equivalent.  The cut of
the torus along a parallel of the meridian, which the oval does not meet, carries the oval to a
round circle of the sphere; a rotation of the sphere carries the round circle to a circle of
latitude; an isotopy of the thickened sphere carries the circle of latitude onto the equator; and
the equator is a destabilisation of the meridian of the torus. -/
theorem stablyEquivalent_ovalOnTorus : StablyEquivalent ovalOnTorus meridianOnTorus := by
  obtain ⟨ε, hε, hcut⟩ := exists_torusCut
  have h2 : IsVerticalDestabilisation ovalOnTorus
      (onSphere (roundKnot ε hε) (roundKnot_mem_interior hε) 0) :=
    ⟨torusParallelLink, torusCut ε hε, rfl, hcut, ovalKnot_notMem_carrier,
      roundKnot_apply_ovalKnot hε⟩
  have h3 : IsProductIsomorphic (onSphere (roundKnot ε hε) (roundKnot_mem_interior hε) 0)
      (onSphere (latitudeKnot (ε * (4 / 3))) (latitudeKnot_mem_interior _) 0) :=
    ⟨sphereSignTurn ε hε, rfl, preserves_sphereSignTurn hε, latitudeKnot_apply_eq hε⟩
  have h4 : IsIsomorphic (onSphere (latitudeKnot (ε * (4 / 3))) (latitudeKnot_mem_interior _) 0)
      equatorOnSphere :=
    isIsomorphic_withLink_of_isotopy
      (onSphere (latitudeKnot (ε * (4 / 3))) (latitudeKnot_mem_interior _) 0)
      (fun u => sphereBoost (u * Real.arsinh (ε * (4 / 3)))) (contMDiff_sphereBoost_mul _)
      (by rw [zero_mul]; exact sphereBoost_zero) equatorKnot equatorOnSphere.mem_interior
      equatorOnSphere.meets (sphereBoost_image_latitudeKnot _)
  have e := stablyEquivalent_equivalence
  exact e.trans (e.trans (e.trans
    (Relation.EqvGen.rel _ _ (Or.inr (isDestabilisation_of_isVerticalDestabilisation h2)))
    (Relation.EqvGen.rel _ _ (Or.inl (isIsomorphic_of_isProductIsomorphic h3))))
    (Relation.EqvGen.rel _ _ (Or.inl h4))) (e.symm stablyEquivalent_meridianOnTorus)

/-- In the example of the source the two pairs are not isomorphic: no diffeomorphism of the
thickened torus carries the oval onto the meridian.  The oval is the image of a closed curve of
the plane, so it is null-homotopic in the thickened torus, and the meridian is not.  A
destabilisation is needed. -/
theorem not_isIsomorphic_ovalOnTorus : ¬ IsIsomorphic ovalOnTorus meridianOnTorus := by
  rintro ⟨Φ, -, -, hΦ⟩
  exact not_image_carrier_subset_torusMeridianLink (K := ovalKnot)
    (x := fun t => Real.arctan (3 * Real.cos t / 4)) (y := fun t => 12 / 5 * Real.sin t)
    (by fun_prop) (by fun_prop) (fun t => by simp) (fun t => by simp) (fun _ => rfl)
    Φ.continuous Φ.injective hΦ.subset

/-! ### Two linked components: the virtual Hopf link and the Hopf link -/

noncomputable section

/-- The virtual Hopf link: the torus `Circle × Circle`, with its standard orientation, the
meridian `t ↦ (exp (i t), 1)` at the level `2/3` of the interval and the longitude
`t ↦ (1, exp (i t))` at the level `1/3`.  The two curves cross once on the torus, at the point
`(1, 1)`, where the meridian passes over the longitude. -/
def hopfOnTorus : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := 2
  link :=
    { toFun := fun i t =>
        ((if i = 0 then fun s : ℝ => (Circle.exp s, 1) else fun s : ℝ => (1, Circle.exp s)) t,
          if i = 0 then ⟨2 / 3, by norm_num, by norm_num⟩ else ⟨1 / 3, by norm_num, by norm_num⟩)
      contMDiff' := hopfPair.link.contMDiff'
      periodic' := hopfPair.link.periodic'
      mfderiv_ne_zero' := hopfPair.link.mfderiv_ne_zero'
      injective' := hopfPair.link.injective' }
  mem_interior := hopfPair.mem_interior
  meets := hopfPair.meets

end

/-- The virtual Hopf link is over-linked: the meridian passes over the longitude once.  A map
from the complement of the longitude to the punctured plane which is `1` on the lower boundary
torus winds once around the origin along the meridian. -/
theorem isOverLinked_hopfOnTorus : hopfOnTorus.IsOverLinked :=
  isOverLinked_hopfPair

/-- Isomorphic pairs are over-linked together: in both or in neither, some union of components of
the link is passed over by the rest. -/
theorem IsIsomorphic.isOverLinked_iff {P Q : SurfaceLink} (h : IsIsomorphic P Q) :
    P.IsOverLinked ↔ Q.IsOverLinked :=
  ⟨h.isOverLinked, h.symm.isOverLinked⟩

/-- An invariant of stable equivalence which is not determined by the number of components:
whether some union of components of the link is passed over by the rest.  A pair is over-linked
when a continuous map from the complement of some components to the punctured plane, equal to `1`
on the lower boundary surface, has no continuous logarithm on the other components.  Isomorphisms
carry such a map along, and at a destabilisation along a vertical annulus the map can be made
equal to `1` near the annulus, so that it passes to the capped surface, and back. -/
theorem StablyEquivalent.isOverLinked_iff {P Q : SurfaceLink} (h : StablyEquivalent P Q) :
    P.IsOverLinked ↔ Q.IsOverLinked := by
  rw [stablyEquivalent_iff_eqvGen_vertical] at h
  induction h with
  | rel P Q h =>
    rcases h with h | h
    · exact h.isOverLinked_iff
    · exact h.isOverLinked_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- What it means to be over-linked, spelled out for the second of two stably equivalent pairs:
there are a part `A` of the link, closed and with closed complement in the link, so a union of
components, and a continuous map `f` from the complement of `A` in the thickened surface to the
punctured plane, equal to `1` on the lower boundary surface, which has no continuous logarithm
on the rest of the link.  Such a map winds around `A`, and the rest of the link passes over `A`.
For `Q = P` the statement says what the property is. -/
theorem StablyEquivalent.isOverLinked_iff_exists {P Q : SurfaceLink} (h : StablyEquivalent P Q) :
    P.IsOverLinked ↔ ∃ (A : Set (Q.S × unitInterval)) (f : Q.S × unitInterval → ℂ),
      A ⊆ Q.link.carrier ∧ IsClosed A ∧ IsClosed (Q.link.carrier \ A) ∧ ContinuousOn f Aᶜ ∧
        (∀ p ∉ A, f p ≠ 0) ∧ (∀ x, f (x, 0) = 1) ∧
        ¬ ∃ θ : Q.S × unitInterval → ℂ, ContinuousOn θ (Q.link.carrier \ A) ∧
          ∀ p ∈ Q.link.carrier \ A, f p = Complex.exp (θ p) :=
  h.isOverLinked_iff

/-- The two circles of latitude on the sphere, at the levels one third and two thirds, are not
over-linked: their projections to the sphere are disjoint, so each of them can be lowered to the
lower boundary sphere without meeting the other. -/
theorem not_isOverLinked_sphereTwoLevels : ¬ sphereTwoLevels.IsOverLinked := by
  refine not_isOverLinked_of_disjoint_proj _ fun i j s t hij h => hij (splitHeight_injective ?_)
  have h1 : heightS2 (latitude (4 / 5) (splitHeight i) (splitHeight_sq i) s) =
      heightS2 (latitude (4 / 5) (splitHeight j) (splitHeight_sq j) t) := congrArg heightS2 h
  rw [heightS2_latitude, heightS2_latitude] at h1
  exact h1

/-- Nor are the two circles of latitude at one level. -/
theorem not_isOverLinked_sphereCircles (a : ℝ) (ha : 0 < a ∧ a < 1) :
    ¬ (sphereCircles a ha).IsOverLinked := by
  refine not_isOverLinked_of_disjoint_proj _ fun i j s t hij h => hij (splitHeight_injective ?_)
  have h1 : heightS2 (latitude (4 / 5) (splitHeight i) (splitHeight_sq i) s) =
      heightS2 (latitude (4 / 5) (splitHeight j) (splitHeight_sq j) t) := congrArg heightS2 h
  rw [heightS2_latitude, heightS2_latitude] at h1
  exact h1

/-- The virtual Hopf link stays over-linked under stable equivalence: every pair stably
equivalent to it has a union of components which the rest of the link passes over. -/
theorem StablyEquivalent.isOverLinked_of_hopfOnTorus {Q : SurfaceLink}
    (h : StablyEquivalent hopfOnTorus Q) : Q.IsOverLinked :=
  h.isOverLinked_iff.1 isOverLinked_hopfOnTorus

/-- Two links with two components each which are not stably equivalent: the virtual Hopf link,
the meridian of the torus at the level two thirds over its longitude at the level one third, and
the two circles of latitude on the sphere at the levels one third and two thirds.  The number of
components does not tell them apart; the meridian passes once over the longitude, and neither
circle on the sphere passes over the other. -/
theorem not_stablyEquivalent_hopfOnTorus_sphereTwoLevels :
    hopfOnTorus.n = 2 ∧ sphereTwoLevels.n = 2 ∧ ¬ StablyEquivalent hopfOnTorus sphereTwoLevels :=
  ⟨rfl, rfl, fun h => not_isOverLinked_sphereTwoLevels h.isOverLinked_of_hopfOnTorus⟩

/-- The virtual Hopf link is not stably equivalent to the two parallel circles of latitude at one
level of the thickened sphere either, hence not to the two spheres with one circle each to which
these destabilise. -/
theorem not_stablyEquivalent_hopfOnTorus_sphereCircles :
    ¬ StablyEquivalent hopfOnTorus (sphereCircles (1 / 2) (by norm_num)) ∧
      ¬ StablyEquivalent hopfOnTorus (twoSpheres (1 / 2) (by norm_num)) := by
  have h1 : ¬ StablyEquivalent hopfOnTorus (sphereCircles (1 / 2) (by norm_num)) := fun h =>
    not_isOverLinked_sphereCircles _ _ h.isOverLinked_of_hopfOnTorus
  exact ⟨h1, fun h => h1 (stablyEquivalent_equivalence.trans h
    (stablyEquivalent_equivalence.symm stablyEquivalent_circlesPair))⟩

noncomputable section

/-- The Hopf link in the thickened sphere.  The thickened sphere is read as the shell of `ℝ³`
between the spheres of radii `8` and `12` around the point `q = (0, 10, 0)`, the point `(x, h)`
being the point `q + (8 + 4 h) x` of the shell; the link consists of the circles
`t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)`, each of which passes through the disc
which the other bounds. -/
def hopfOnSphere : SurfaceLink :=
  onSphere hopfS2 hopfS2_mem_interior 0

end

/-- The Hopf link of the thickened sphere is over-linked: the second circle passes once over the
first, as seen from the inner boundary sphere of the shell. -/
theorem isOverLinked_hopfOnSphere : hopfOnSphere.IsOverLinked :=
  isOverLinked_hopfS2

/-- The Hopf link is not stably equivalent to the link of two circles with disjoint projections,
in the same thickened sphere and with the same number of components: neither the surface nor the
number of components tells the two links apart.  The third clause says
which link the Hopf link is: the point `(x, h)` of its component `i` at the parameter `t` is the
point `q + (8 + 4 h) x = (cos t, sin t, 0)` or `(1 + cos t, 0, sin t)` of the shell around
`q = (0, 10, 0)`. -/
theorem not_stablyEquivalent_hopfOnSphere_sphereTwoLevels :
    hopfOnSphere.n = 2 ∧ sphereTwoLevels.n = 2 ∧
      (∀ (i : Fin 2) (t : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (h : unitInterval), hopfOnSphere.link i t = (x, h) →
        (!₂[0, 10, 0] : EuclideanSpace ℝ (Fin 3)) +
            (8 + 4 * (h : ℝ)) • (x : EuclideanSpace ℝ (Fin 3)) =
          if i = 0 then !₂[Real.cos t, Real.sin t, 0] else !₂[1 + Real.cos t, 0, Real.sin t]) ∧
      ¬ StablyEquivalent hopfOnSphere sphereTwoLevels := by
  refine ⟨rfl, rfl, fun i t x h hxh => ?_, fun h =>
    not_isOverLinked_sphereTwoLevels (h.isOverLinked_iff.1 isOverLinked_hopfOnSphere)⟩
  have h1 : shellMap (x, h) = Knot.hopfCurve i t := by
    rw [← hxh]
    exact shellMap_hopfS2 i t
  exact h1

/-- The two circles of latitude at two levels lie in the thickened sphere of the Hopf link: the
two pairs differ by their links only. -/
theorem sphereTwoLevels_eq_withLink :
    ∃ L h₁ h₂, sphereTwoLevels = hopfOnSphere.withLink L h₁ h₂ :=
  ⟨_, _, sphereTwoLevels.meets, rfl⟩

/-- An invariant of the oriented relation which is not determined by the number of components:
whether some union of components of the link is passed over by the rest.  The links of two
isotopic pairs are carried one onto the other by a homeomorphism of the thickened surface which
fixes both boundary surfaces, a diffeomorphism of product form is an isomorphism, and a
destabilisation along a vertical annulus keeps the property. -/
theorem OrientedStablyEquivalent.isOverLinked_iff {P Q : SurfaceLink}
    (h : OrientedStablyEquivalent P Q) : P.IsOverLinked ↔ Q.IsOverLinked := by
  induction h with
  | rel P Q h =>
    rcases h with h | h | h
    · exact h.isOverLinked_iff
    · exact (isIsomorphic_of_isProductIsomorphic h).isOverLinked_iff
    · exact h.isOverLinked_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two oriented links in the same thickened sphere, with two components each, which are not
stably equivalent: the Hopf link and the two circles of latitude at the levels one third and two
thirds, whose projections are disjoint.  Neither the surface nor the number of components tells
them apart.  The third clause says which link the Hopf link is: the point `(x, h)` of its
component `i` at the parameter `t` is the point `q + (8 + 4 h) x = (cos t, sin t, 0)` or
`(1 + cos t, 0, sin t)` of the shell around `q = (0, 10, 0)`. -/
theorem not_orientedStablyEquivalent_hopfOnSphere_sphereTwoLevels :
    hopfOnSphere.n = 2 ∧ sphereTwoLevels.n = 2 ∧
      (∀ (i : Fin 2) (t : ℝ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (h : unitInterval), hopfOnSphere.link i t = (x, h) →
        (!₂[0, 10, 0] : EuclideanSpace ℝ (Fin 3)) +
            (8 + 4 * (h : ℝ)) • (x : EuclideanSpace ℝ (Fin 3)) =
          if i = 0 then !₂[Real.cos t, Real.sin t, 0] else !₂[1 + Real.cos t, 0, Real.sin t]) ∧
      ¬ OrientedStablyEquivalent hopfOnSphere sphereTwoLevels :=
  ⟨rfl, rfl, not_stablyEquivalent_hopfOnSphere_sphereTwoLevels.2.2.1, fun h =>
    not_isOverLinked_sphereTwoLevels (h.isOverLinked_iff.1 isOverLinked_hopfOnSphere)⟩

/-- The virtual Hopf link and the two circles on the sphere, with two components each, are not
stably equivalent as oriented links either. -/
theorem not_orientedStablyEquivalent_hopfOnTorus_sphereTwoLevels :
    hopfOnTorus.n = 2 ∧ sphereTwoLevels.n = 2 ∧
      ¬ OrientedStablyEquivalent hopfOnTorus sphereTwoLevels :=
  ⟨rfl, rfl, fun h =>
    not_isOverLinked_sphereTwoLevels (h.isOverLinked_iff.1 isOverLinked_hopfOnTorus)⟩

/-! ### The orientations of the components: two parallel circles over a third -/

noncomputable section

/-- Two parallel circles over the longitude of the torus: the torus `Circle × Circle`, with its
standard orientation, the longitude `t ↦ (1, exp (i t))` at the level `1/3` of the interval and,
at the level `2/3`, the meridian `t ↦ (exp (i t), 1)` and the parallel circle
`t ↦ (exp (i t), -1)`.  Each of the two circles crosses the longitude once and passes over it,
and the two circles are run in the same direction. -/
def twoMeridiansOnTorus : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := 3
  link :=
    { toFun := fun i t =>
        ((if i = 0 then fun s : ℝ => (1, Circle.exp s) else
            if i = 1 then fun s : ℝ => (Circle.exp s, 1) else fun s : ℝ => (Circle.exp s, -1)) t,
          if i = 0 then ⟨1 / 3, by norm_num, by norm_num⟩ else ⟨2 / 3, by norm_num, by norm_num⟩)
      contMDiff' := twoMeridiansPair.link.contMDiff'
      periodic' := twoMeridiansPair.link.periodic'
      mfderiv_ne_zero' := twoMeridiansPair.link.mfderiv_ne_zero'
      injective' := twoMeridiansPair.link.injective' }
  mem_interior := twoMeridiansPair.mem_interior
  meets := twoMeridiansPair.meets

/-- The link of `twoMeridiansOnTorus` with its last circle run backwards,
`t ↦ (exp (-i t), -1)`: the same thickened torus and the same three circles, as subsets, and
the two parallel circles over the longitude are run in opposite directions. -/
def twoMeridiansOnTorusReversed : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := 3
  link :=
    { toFun := fun i t =>
        ((if i = 0 then fun s : ℝ => (1, Circle.exp s) else
            if i = 1 then fun s : ℝ => (Circle.exp s, 1) else
              fun s : ℝ => (Circle.exp (-s), -1)) t,
          if i = 0 then ⟨1 / 3, by norm_num, by norm_num⟩ else ⟨2 / 3, by norm_num, by norm_num⟩)
      contMDiff' := twoMeridiansPairReversed.link.contMDiff'
      periodic' := twoMeridiansPairReversed.link.periodic'
      mfderiv_ne_zero' := twoMeridiansPairReversed.link.mfderiv_ne_zero'
      injective' := twoMeridiansPairReversed.link.injective' }
  mem_interior := twoMeridiansPairReversed.mem_interior
  meets := twoMeridiansPairReversed.meets

end

/-- An invariant of the oriented relation which sees the orientations of the components.  If `P`
and `Q` are stably equivalent as oriented links, then `P` is coherently over-linked if and only
if `Q` is, and the statement spells the property out for `Q`: for some component `i` of the link
there is a continuous map `f` from the complement of this component in the thickened surface to
the punctured plane, equal to `1` on the lower boundary surface, which winds exactly once, in
the positive sense, around the origin along every other component `j`: the map
`t ↦ f (Q.link j t)` has a continuous logarithm `φ` with `φ (2π) = φ 0 + 2πi`.  Every other
component passes once over the component `i`, and all of them in the same direction.  For
`Q = P` the statement says what the property is. -/
theorem OrientedStablyEquivalent.isCoherentlyOverLinked_iff_exists {P Q : SurfaceLink}
    (h : OrientedStablyEquivalent P Q) :
    P.IsCoherentlyOverLinked ↔ ∃ (i : Fin Q.n) (f : Q.S × unitInterval → ℂ),
      ContinuousOn f (Set.range (Q.link i))ᶜ ∧ (∀ p ∉ Set.range (Q.link i), f p ≠ 0) ∧
        (∀ x, f (x, 0) = 1) ∧ ∀ j, j ≠ i → ∃ φ : ℝ → ℂ, Continuous φ ∧
          (∀ t, f (Q.link j t) = Complex.exp (φ t)) ∧
          φ (2 * Real.pi) = φ 0 + (1 : ℤ) * (2 * Real.pi * Complex.I) :=
  h.isCoherentlyOverLinked_iff

/-- The two parallel circles which pass over the longitude in the same direction are coherently
over-linked: the map `1 - 3 s z`, in the coordinates `((z, w), s)` of the thickened torus,
vanishes on the longitude only, is `1` on the lower boundary torus and winds once around the
origin along both circles.  With one of the two circles reversed the link is not: a map from the
complement of the longitude winds as often along the one circle as along the other, run in the
same direction, and a map from the complement of one of the circles does not wind along the
longitude, which lies below the circle. -/
theorem isCoherentlyOverLinked_twoMeridiansOnTorus :
    twoMeridiansOnTorus.IsCoherentlyOverLinked ∧
      ¬ twoMeridiansOnTorusReversed.IsCoherentlyOverLinked :=
  ⟨isCoherentlyOverLinked_twoMeridiansPair, not_isCoherentlyOverLinked_twoMeridiansPairReversed⟩

/-- Isomorphism and stable equivalence of links as subsets do not see the parametrisation of the
link, neither the numbering of its components nor their orientations: a pair is isomorphic, by
the identity of the thickened surface, to the pair with any other link which has the same
image. -/
theorem isIsomorphic_withLink_of_carrier_eq (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (h₁ : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hL : L.carrier = P.link.carrier) :
    IsIsomorphic P (P.withLink L h₁ h₂) ∧ StablyEquivalent P (P.withLink L h₁ h₂) := by
  have h : IsIsomorphic P (P.withLink L h₁ h₂) :=
    ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => Iff.rfl,
      (Set.image_id _).trans hL.symm⟩
  exact ⟨h, Relation.EqvGen.rel _ _ (Or.inl h)⟩

/-- The orientations of the components count for the oriented relation, and do not count for
the relation of links as subsets.  The two pairs have the same thickened torus and their links
are the same subset of it, so the identity is an isomorphism and the pairs are stably equivalent
as subsets; as oriented links they are not stably equivalent: in the first pair the two parallel
circles pass over the longitude in the same direction, in the second pair in opposite
directions. -/
theorem not_orientedStablyEquivalent_twoMeridiansOnTorus_reversed :
    (∃ L h₁ h₂, twoMeridiansOnTorusReversed = twoMeridiansOnTorus.withLink L h₁ h₂) ∧
      twoMeridiansOnTorusReversed.link.carrier = twoMeridiansOnTorus.link.carrier ∧
      StablyEquivalent twoMeridiansOnTorus twoMeridiansOnTorusReversed ∧
      ¬ OrientedStablyEquivalent twoMeridiansOnTorus twoMeridiansOnTorusReversed :=
  ⟨⟨_, _, twoMeridiansOnTorusReversed.meets, rfl⟩, carrier_twoMeridiansPairReversed,
    (isIsomorphic_withLink_of_carrier_eq twoMeridiansOnTorus twoMeridiansOnTorusReversed.link
      twoMeridiansOnTorusReversed.mem_interior twoMeridiansOnTorusReversed.meets
      carrier_twoMeridiansPairReversed).2,
    not_orientedStablyEquivalent_twoMeridiansPair_reversed⟩

/-! ### Irreducible links on the torus -/

/-- Example of an irreducible link on a surface of positive genus: the virtual Hopf link, the
meridian of the torus at the level two thirds over its longitude at the level one third, admits
no destabilisation.  Let an annulus be the image of the vertical annulus over a simple closed
curve `C` of the torus under the end of an isotopy, and miss the link.  Moved back by the
isotopy, the two components of the link project to loops beside `C`, still homotopic to the
meridian and to the longitude.  If `C` is not null-homotopic, all loops beside `C` are homotopic
to multiples of one loop, which the meridian and the longitude are not.  If `C` is
null-homotopic, it bounds a disc, which neither component enters, and the cut would leave a
sphere without link.  So the handle of the torus cannot be removed, unlike for the meridian
alone. -/
theorem isIrreducible_hopfOnTorus : IsIrreducible hopfOnTorus :=
  isIrreducible_hopfPair

/-- The virtual Hopf link admits no destabilisation along a vertical annulus either, and it is
not a link in a thickened sphere: its surface is the torus. -/
theorem not_isVerticalDestabilisation_hopfOnTorus (Q : SurfaceLink) :
    ¬ IsVerticalDestabilisation hopfOnTorus Q ∧ Nonempty (hopfOnTorus.S ≃ₜ Circle × Circle) :=
  ⟨fun h => isIrreducible_hopfOnTorus.not_isVerticalDestabilisation Q h, ⟨Homeomorph.refl _⟩⟩

/-- The torus `Circle × Circle`, with its standard orientation, and a link with at least one
component in the interior of its thickening. -/
noncomputable def onTorus {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
  H := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  model := (𝓡 1).prod (𝓡 1)
  finrank_eq := by rw [finrank_prod, finrank_euclideanSpace_fin]
  S := Circle × Circle
  orientation := Surface.torusOrientation
  n := n + 1
  link := L
  mem_interior := hL
  meets := (torusPair L hL).meets

/-- A criterion for irreducibility on the torus.  Let `L` be a link in the interior of the
thickened torus, and let the loop `q k` be the projection of its `k`-th component to the torus.
If one of these loops is freely homotopic to the meridian `m : ζ ↦ (ζ, 1)`, another one is freely
homotopic to the longitude `l : ζ ↦ (1, ζ)`, and none is null-homotopic, then the link is
irreducible.  The heights of the components in the interval play no role. -/
theorem isIrreducible_onTorus_of_meridian_longitude {n : ℕ}
    (L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) (n + 1))
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1)
    (q : Fin (n + 1) → C(Circle, Circle × Circle)) (hq : ∀ i t, q i (Circle.exp t) = (L i t).1)
    (hnull : ∀ k, ¬ (q k).Nullhomotopic) (m l : C(Circle, Circle × Circle))
    (hm : ∀ ζ, m ζ = (ζ, 1)) (hl : ∀ ζ, l ζ = (1, ζ)) (i j : Fin (n + 1))
    (hi : (q i).Homotopic m) (hj : (q j).Homotopic l) : IsIrreducible (onTorus L hL) := by
  obtain rfl : m = Torus.loopFst := ContinuousMap.ext hm
  obtain rfl : l = Torus.loopSnd := ContinuousMap.ext hl
  exact isIrreducible_torusPair_of_homotopic L hL q hq hnull i j hi hj

/-- Example with three components: the longitude of the torus at the level one third, with two
parallel meridians at the level two thirds over it, is an irreducible link. -/
theorem isIrreducible_twoMeridiansOnTorus : IsIrreducible twoMeridiansOnTorus :=
  isIrreducible_twoMeridiansPair

/-- On the torus, irreducibility depends on the link: the meridian alone destabilises to the
equator of the sphere, and with the longitude added below it no destabilisation is left.  The
first component of the virtual Hopf link and the meridian knot project to the same curve of the
torus. -/
theorem isIrreducible_hopfOnTorus_and_not_meridianOnTorus :
    IsIrreducible hopfOnTorus ∧ ¬ IsIrreducible meridianOnTorus ∧
      (∀ t, (hopfOnTorus.link (0 : Fin 2) t).1 = (Circle.exp t, 1)) ∧
      ∀ t, (meridianOnTorus.link (0 : Fin 1) t).1 = (Circle.exp t, 1) :=
  ⟨isIrreducible_hopfOnTorus, not_isIrreducible_meridianOnTorus, fun _ => rfl, fun _ => rfl⟩

end SurfaceLink

end Virtual
