/-
Tests for the notions of `Canon.Surface.SmoothRelMulticurve`.
-/
import Canon.Surface.SmoothRelMulticurve
import Canon.Lemmas.Surface.SmoothRelMulticurveExamples
import Canon.Lemmas.Surface.SmoothRelMulticurveKinked
import Canon.Lemmas.Surface.SmoothRelMulticurveTopology
import Canon.Lemmas.Surface.HalfPlaneStretch
import Canon.Lemmas.Surface.PuncturedArches

/-!
# Tests for smooth relative multicurves, isotopy relative to the boundary, and the classes

General properties, and examples on the closed half-plane `EuclideanHalfSpace 2`, whose points
are `(x₀, x₁)` with `0 ≤ x₀` and whose boundary is the line `x₀ = 0`.

* The end points of a smooth relative multicurve are its points on the boundary; their number is
  finite and even.  Without end points the smooth relative multicurves are the smooth
  multicurves.  Diffeomorphisms of the surface and disjoint unions preserve the notion.
* In the half-plane the arches `x₀ = h (x₁ - a) (b - x₁)` are smooth relative multicurves, alone
  or in disjoint pairs.  An arc that touches the boundary, at an end or on the way, an arc that
  stops in the interior, a teardrop that comes back to its start, an arc with a cusp, an arc whose
  curvature jumps, two arches with a common end and a round circle are not.
* Isotopy relative to the boundary is an equivalence relation that keeps the points on the
  boundary; the members of one class are smoothly isotopic.  A shear of the half-plane carries
  an arch to another member of its class, and so
  does a stretching away from the boundary: the arches of all heights over one segment lie in
  one class.  A translation along the boundary carries an arch to an arch that is isotopic to
  it, but not relative to the boundary; the two ways of joining four boundary points by two
  disjoint arches lie in different classes.
* In the half-plane without the point `(2, 0)`, an annulus with one boundary line, the arch over
  `[-1, 1]` that passes between the boundary and the puncture and the arch that passes beyond
  the puncture are smooth relative multicurves with the same end points in two different
  classes, although the same two arches lie in one class of the half-plane: the two crossless
  connections of two points on the outer boundary of an annulus.

* The smooth notions refine the topological ones of `Canon.Surface.RelMulticurve`: a smooth
  relative multicurve whose closed curves do not bound discs is a relative multicurve, and a
  smooth isotopy relative to the boundary is an ambient isotopy fixing the boundary.

The proofs are in `Canon.Lemmas.Surface.SmoothRelMulticurve`,
`Canon.Lemmas.Surface.HalfPlaneArcs`, `Canon.Lemmas.Surface.SmoothRelMulticurveExamples`,
`Canon.Lemmas.Surface.SmoothRelMulticurveKinked`,
`Canon.Lemmas.Surface.SmoothRelMulticurveTopology`, `Canon.Lemmas.Surface.HalfPlaneStretch` and
`Canon.Lemmas.Surface.PuncturedArches`.
-/

namespace Surface.SmoothRelMulticurveSanity

open scoped Manifold ContDiff Topology

open Set Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The point `(0, u)` of the boundary line of the closed half-plane. -/
abbrev boundaryPoint (u : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[0, u], by simp⟩

/-- The arch `x₀ = h (x₁ - a) (b - x₁)` over the segment `a ≤ x₁ ≤ b` of the boundary line of
the half-plane: for `a < b` and `0 < h` it runs from `(0, a)` to `(0, b)` through the open
half-plane, and it leaves the boundary with a nonzero slope. -/
abbrev halfPlaneArch (a b h : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ∈ Icc a b ∧ x.1 0 = h * ((x.1 1 - a) * (b - x.1 1))}

/-- The arch over `[a, b]` sheared along the boundary: the image of `halfPlaneArch a b h` under
`(x₀, x₁) ↦ (x₀, x₁ + c x₀)`, a map that fixes every boundary point. -/
abbrev shearedArch (a b h c : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 - c * x.1 0 ∈ Icc a b ∧
    x.1 0 = h * ((x.1 1 - c * x.1 0 - a) * (b - (x.1 1 - c * x.1 0)))}

/-- The arc `x₀ = (x₁ (1 - x₁))²` over `0 ≤ x₁ ≤ 1`, from `(0, 0)` to `(0, 1)`: it is tangent to
the boundary at its two ends. -/
abbrev tangentArc : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ∈ Icc 0 1 ∧ x.1 0 = (x.1 1 * (1 - x.1 1)) ^ 2}

/-- The arc `x₀ = x₁² (1 - x₁²)` over `-1 ≤ x₁ ≤ 1`, from `(0, -1)` to `(0, 1)`: it leaves the
boundary with a nonzero slope at its two ends and touches the boundary at `(0, 0)` on the way. -/
abbrev doubleArch : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ∈ Icc (-1) 1 ∧ x.1 0 = x.1 1 ^ 2 * (1 - x.1 1 ^ 2)}

/-- The arc `x₀ = x₁ (2 - x₁)` over `0 ≤ x₁ ≤ 1`: it starts at the boundary point `(0, 0)` and
stops at the interior point `(1, 1)`. -/
abbrev halfArch : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ∈ Icc 0 1 ∧ x.1 0 = x.1 1 * (2 - x.1 1)}

/-- The teardrop `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, `0 ≤ t ≤ 1`: an arc that leaves the
boundary point `(0, 0)` with a nonzero slope, runs through the open half-plane and comes back to
`(0, 0)`. -/
abbrev teardropArc : Set (EuclideanHalfSpace 2) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, x.1 0 = t * (1 - t) ∧ x.1 1 = t * (1 - t) * (1 - 2 * t)}

/-- The arc `x₁² = (1/4 - x₀)³` from `(0, -1/8)` to `(0, 1/8)`: it is the image of `[0, 1]` under
`t ↦ (t (1 - t), (t - 1/2)³)` and has a cusp at the point `(1/4, 0)`. -/
abbrev cuspArc : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ^ 2 = (1 / 4 - x.1 0) ^ 3}

/-- The arc `x₀ = (1 - x₁²) (2 + x₁ |x₁|)` over `-1 ≤ x₁ ≤ 1`, from `(0, -1)` to `(0, 1)`: it has a
tangent that turns continuously, but its curvature jumps at the point `(2, 0)`. -/
abbrev kinkedArc : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ∈ Icc (-1) 1 ∧ x.1 0 = (1 - x.1 1 ^ 2) * (2 + x.1 1 * |x.1 1|)}

/-- The round circle of radius `1` about the point `(2, a)` of the closed half-plane. -/
abbrev halfPlaneCircle (a : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | (x.1 0 - 2) ^ 2 + (x.1 1 - a) ^ 2 = 1}

/-- The round circle of radius `1` about `(2, a)` in the half-plane without the point `(2, 0)`:
for `a = 0` it goes round the puncture. -/
abbrev puncturedCircle (a : ℝ) : Set PuncturedPlane.surface :=
  {x | (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - a) ^ 2 = 1}

/-- The arch `x₀ = h (x₁ + 1) (1 - x₁)` over `-1 ≤ x₁ ≤ 1` in the half-plane without the point
`(2, 0)`; its top is the point `(h, 0)`.  For `0 < h < 2` it passes between the boundary line
and the puncture, for `2 < h` it passes beyond the puncture. -/
abbrev puncturedArch (h : ℝ) : Set PuncturedPlane.surface :=
  {x | x.1.1 1 ∈ Icc (-1) 1 ∧ x.1.1 0 = h * ((x.1.1 1 - -1) * (1 - x.1.1 1))}

/-- The two boundary points `(0, -1)` and `(0, 1)` of the half-plane without the point
`(2, 0)`. -/
abbrev puncturedEnds : Set PuncturedPlane.surface :=
  {x | x.1 = boundaryPoint (-1) ∨ x.1 = boundaryPoint 1}

/-! ## Smooth relative multicurves -/

/-- The empty set is a smooth relative multicurve without end points. -/
theorem isSmoothRelMulticurve_empty : IsSmoothRelMulticurve (∅ : Set F) ∅ :=
  Surface.isSmoothRelMulticurve_empty

/-- Without end points, the smooth relative multicurves are the smooth multicurves. -/
theorem isSmoothRelMulticurve_empty_iff {C : Set F} :
    IsSmoothRelMulticurve ∅ C ↔ IsSmoothMulticurve C :=
  Surface.isSmoothRelMulticurve_empty_iff

/-- The end points of a smooth relative multicurve are its points on the boundary of the
surface. -/
theorem inter_boundary_eq {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    C ∩ (𝓡∂ 2).boundary F = P :=
  h.inter_boundary_eq

/-- A smooth relative multicurve has finitely many end points, and their number is even. -/
theorem even_ncard_ends {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    P.Finite ∧ Even P.ncard :=
  h.even_ncard

/-- On a surface without boundary points a smooth relative multicurve has no end points. -/
theorem ends_eq_empty_of_boundary_eq_empty (hF : (𝓡∂ 2).boundary F = ∅) {P C : Set F}
    (h : IsSmoothRelMulticurve P C) : P = ∅ :=
  h.ends_eq_empty hF

/-- A smooth relative multicurve is compact. -/
theorem isCompact_of_isSmoothRelMulticurve {P C : Set F} (h : IsSmoothRelMulticurve P C) :
    IsCompact C :=
  h.isCompact

/-- A diffeomorphism of the surface carries a smooth relative multicurve to a smooth relative
multicurve, and its end points to the end points of the image. -/
theorem isSmoothRelMulticurve_image {P C : Set F} (h : IsSmoothRelMulticurve P C)
    (φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F) : IsSmoothRelMulticurve (φ '' P) (φ '' C) :=
  h.image φ

/-- The union of two disjoint smooth relative multicurves is a smooth relative multicurve, whose
end points are the end points of the two. -/
theorem isSmoothRelMulticurve_union {P Q C D : Set F} (hC : IsSmoothRelMulticurve P C)
    (hD : IsSmoothRelMulticurve Q D) (h : Disjoint C D) :
    IsSmoothRelMulticurve (P ∪ Q) (C ∪ D) :=
  hC.union hD h

/-- A smooth relative multicurve is a relative multicurve of `Surface.IsRelMulticurve` with the
same end points, provided that none of the smooth simple closed curves in it bounds a disc: its
arcs are embedded arcs that meet the boundary exactly in their two ends. -/
theorem isRelMulticurve_of_isSmoothRelMulticurve {P C : Set F} (h : IsSmoothRelMulticurve P C)
    (hd : ∀ c ⊆ C, IsSmoothSimpleClosedCurve c → ¬ BoundsDisk c) :
    IsRelMulticurve (𝓡∂ 2) P C :=
  h.isRelMulticurve hd

/-- In the punctured half-plane the round circle about the puncture is a smooth relative
multicurve without end points: a single closed curve, which does not bound a smooth disc. -/
theorem isSmoothRelMulticurve_core : IsSmoothRelMulticurve ∅ (puncturedCircle 0) :=
  Surface.isSmoothRelMulticurve_empty_iff.2 Surface.isSmoothMulticurve_core

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- An arch of the half-plane is a smooth relative multicurve, with one arc; its end points are
the two ends of the arch. -/
theorem isSmoothRelMulticurve_arch {a b h : ℝ} (hab : a < b) (hh : 0 < h) :
    IsSmoothRelMulticurve {boundaryPoint a, boundaryPoint b} (halfPlaneArch a b h) :=
  HalfPlaneArcs.isSmoothRelMulticurve_arch hab hh

/-- The end points are determined by the curve: an arch is a smooth relative multicurve with end
points `P` exactly when `P` consists of the two ends of the arch. -/
theorem isSmoothRelMulticurve_arch_iff {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (P : Set (EuclideanHalfSpace 2)) :
    IsSmoothRelMulticurve P (halfPlaneArch a b h) ↔ P = {boundaryPoint a, boundaryPoint b} :=
  HalfPlaneArcs.isSmoothRelMulticurve_arch_iff hab hh

/-- The two arches over `[0, 1]` and over `[2, 3]` are a smooth relative multicurve, with two
arcs and four end points. -/
theorem isSmoothRelMulticurve_arches_apart :
    IsSmoothRelMulticurve {boundaryPoint 0, boundaryPoint 1, boundaryPoint 2, boundaryPoint 3}
      (halfPlaneArch 0 1 1 ∪ halfPlaneArch 2 3 1) :=
  HalfPlaneArcs.isSmoothRelMulticurve_pairing_apart

/-- The two nested arches over `[0, 3]` and over `[1, 2]` are a smooth relative multicurve with
the same four end points. -/
theorem isSmoothRelMulticurve_arches_nested :
    IsSmoothRelMulticurve {boundaryPoint 0, boundaryPoint 1, boundaryPoint 2, boundaryPoint 3}
      (halfPlaneArch 0 3 1 ∪ halfPlaneArch 1 2 1) :=
  HalfPlaneArcs.isSmoothRelMulticurve_pairing_nested

/-- An arc that is tangent to the boundary at its ends is not a smooth relative multicurve,
whatever the end points: the arcs are transverse to the boundary. -/
theorem not_isSmoothRelMulticurve_tangentArc (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P tangentArc :=
  HalfPlaneArcs.not_isSmoothRelMulticurve_tangent P

/-- An arc between two boundary points that touches the boundary on the way is not a smooth
relative multicurve, whatever the end points: an arc meets the boundary in its two ends only. -/
theorem not_isSmoothRelMulticurve_doubleArch (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P doubleArch :=
  HalfPlaneArcs.not_isSmoothRelMulticurve_doubleArch P

/-- An arc that starts on the boundary and stops in the interior is not a smooth relative
multicurve, whatever the end points: both ends of an arc lie on the boundary. -/
theorem not_isSmoothRelMulticurve_halfArch (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P halfArch :=
  HalfPlaneArcs.not_isSmoothRelMulticurve_halfArch P

/-- The teardrop, which comes back to the boundary point where it starts, is not a smooth
relative multicurve, whatever the end points: an arc does not meet itself. -/
theorem not_isSmoothRelMulticurve_teardrop (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P teardropArc := fun h =>
  HalfPlaneArcs.not_isSmoothRelMulticurve_teardrop P
    ((Set.ext fun _ => HalfPlaneArcs.mem_teardrop_iff : HalfPlaneArcs.teardrop = teardropArc) ▸ h)

/-- A differentiable curve on the arc with the cusp passes the cusp with velocity zero. -/
theorem velocity_eq_zero_of_cusp {σ : ℝ → EuclideanHalfSpace 2} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) σ s t) (hσ : ∀ u ∈ s, σ u ∈ cuspArc)
    (ht : (σ t).1 0 = 1 / 4) : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) σ s t = 0 := by
  have hx := (HalfPlaneArcs.hasDerivWithinAt_val_apply hd 0).hasDerivAt hs
  have hy := (HalfPlaneArcs.hasDerivWithinAt_val_apply hd 1).hasDerivAt hs
  have h1 : ∀ u ∈ s, 0 ≤ 1 / 4 - (σ u).1 0 := fun u hu =>
    (Odd.pow_nonneg_iff ⟨1, rfl⟩).1 ((sq_nonneg _).trans_eq (hσ u hu))
  have ha := IsLocalMax.hasDerivAt_eq_zero (a := t)
    (Filter.mem_of_superset hs fun u hu => show (σ u).1 0 ≤ (σ t).1 0 by linarith [h1 u hu]) hx
  have hyt : (σ t).1 1 = 0 := by simpa [ht] using hσ t (mem_of_mem_nhds hs)
  have hb : HasDerivAt (fun u => (σ u).1 1) 0 t := by
    rw [ha] at hx
    rw [hasDerivAt_iff_isLittleO] at hx ⊢
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound 1 ?_) hx
    filter_upwards [hs] with u hu
    have h2 : ((σ u).1 1) ^ 2 ≤ (1 / 4 - (σ u).1 0) ^ 2 := by
      rw [hσ u hu]
      exact pow_le_pow_of_le_one (h1 u hu) (by linarith [(σ u).2]) (by norm_num)
    rw [hyt, ht, smul_zero, sub_zero, sub_zero, sub_zero, one_mul, norm_sub_rev, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact sq_le_sq.1 h2
  refine ContinuousLinearMap.ext_ring ?_
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact ha
  · exact hy.unique hb

/-- An arc with a cusp is not a smooth relative multicurve, whatever the end points: the velocity
of an arc vanishes nowhere. -/
theorem not_isSmoothRelMulticurve_cuspArc (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P cuspArc := by
  rintro ⟨n, m, c, γ, hc, hγ, -, -, -, hC, -⟩
  have hq : (⟨!₂[1 / 4, 0], by simp⟩ : EuclideanHalfSpace 2) ∈ cuspArc :=
    show (0 : ℝ) ^ 2 = (1 / 4 - 1 / 4) ^ 3 by norm_num
  rw [hC] at hq
  rcases hq with hq | hq
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨σ, hσ, -, hv, -, -, hr⟩ := (hc i).1
    obtain ⟨t, ht⟩ := hr.symm ▸ hi
    have h0 := velocity_eq_zero_of_cusp (σ := σ) (t := t) Filter.univ_mem
      (hσ.mdifferentiable (by simp) t).mdifferentiableWithinAt
      (fun u _ => hC ▸ Or.inl (mem_iUnion.2 ⟨i, hr ▸ mem_range_self u⟩)) (by rw [ht]; rfl)
    rw [mfderivWithin_univ] at h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hv t (by rw [h0]; rfl))
  · obtain ⟨j, t, ht, htq⟩ := mem_iUnion.1 hq
    obtain ⟨hsm, hv, -, hbd, -⟩ := hγ j
    have h4 : (γ j t).1 0 = 1 / 4 := by rw [htq]; rfl
    have ht' : ¬ (t = 0 ∨ t = 1) := fun h => by
      have := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hbd t ht).2 h)
      rw [h4] at this
      norm_num at this
    push Not at ht'
    exact hv t ht (velocity_eq_zero_of_cusp
      (Icc_mem_nhds (ht.1.lt_of_ne' ht'.1) (ht.2.lt_of_ne ht'.2))
      (hsm.mdifferentiableOn (by simp) t ht)
      (fun u hu => hC ▸ Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)) h4)

/-- An arc whose curvature jumps is not a smooth relative multicurve, whatever the end points: the
arcs are smooth, not only continuously differentiable. -/
theorem not_isSmoothRelMulticurve_kinkedArc (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P kinkedArc :=
  HalfPlaneArcs.not_isSmoothRelMulticurve_kinkedArch P

/-- Two arches with a common end are not a smooth relative multicurve, whatever the end points:
the arcs are pairwise disjoint. -/
theorem not_isSmoothRelMulticurve_vee (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (halfPlaneArch (-1) 0 1 ∪ halfPlaneArch 0 1 1) :=
  HalfPlaneArcs.not_isSmoothRelMulticurve_vee P

/-- A round circle of the half-plane is not a smooth relative multicurve, whatever the end
points: it bounds a smooth disc. -/
theorem not_isSmoothRelMulticurve_circle (a : ℝ) (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (halfPlaneCircle a) :=
  HalfPlaneArcs.not_isSmoothRelMulticurve_circle a P

end HalfPlane

/-! ## Smooth isotopy relative to the boundary -/

/-- Every subset is smoothly isotopic to itself relative to the boundary. -/
theorem smoothIsotopicRelBoundary_refl (C : Set F) : SmoothIsotopicRelBoundary C C :=
  SmoothIsotopicRelBoundary.refl C

/-- Smooth isotopy relative to the boundary is symmetric. -/
theorem smoothIsotopicRelBoundary_symm {C D : Set F} (h : SmoothIsotopicRelBoundary C D) :
    SmoothIsotopicRelBoundary D C :=
  h.symm

/-- Smooth isotopy relative to the boundary is transitive. -/
theorem smoothIsotopicRelBoundary_trans {C D E : Set F} (h : SmoothIsotopicRelBoundary C D)
    (h' : SmoothIsotopicRelBoundary D E) : SmoothIsotopicRelBoundary C E :=
  h.trans h'

/-- Subsets that are smoothly isotopic relative to the boundary are smoothly isotopic. -/
theorem smoothIsotopic_of_smoothIsotopicRelBoundary {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) : SmoothIsotopic C D :=
  h.smoothIsotopic

/-- On a surface without boundary points, smooth isotopy relative to the boundary is smooth
isotopy. -/
theorem smoothIsotopicRelBoundary_iff_smoothIsotopic (hF : (𝓡∂ 2).boundary F = ∅)
    {C D : Set F} : SmoothIsotopicRelBoundary C D ↔ SmoothIsotopic C D :=
  Surface.smoothIsotopicRelBoundary_iff_smoothIsotopic hF

/-- Subsets that are smoothly isotopic relative to the boundary are ambient isotopic, in the
sense of `MarkedSurface.AmbientIsotopic`, by an isotopy that fixes every boundary point: the
relation of the classes of `Surface.RelMulticurveClass`. -/
theorem ambientIsotopic_of_smoothIsotopicRelBoundary {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) :
    MarkedSurface.AmbientIsotopic ((𝓡∂ 2).boundary F) C D :=
  h.ambientIsotopic

/-- Subsets that are smoothly isotopic relative to the boundary differ by a diffeomorphism of
the surface that fixes every boundary point. -/
theorem exists_diffeomorph_of_smoothIsotopicRelBoundary {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, (∀ p ∈ (𝓡∂ 2).boundary F, φ p = p) ∧ φ '' C = D :=
  h.exists_diffeomorph

/-- Subsets that are smoothly isotopic relative to the boundary have the same points on the
boundary. -/
theorem inter_boundary_eq_of_smoothIsotopicRelBoundary {C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) :
    C ∩ (𝓡∂ 2).boundary F = D ∩ (𝓡∂ 2).boundary F :=
  h.inter_boundary_eq

/-- Only the empty set is smoothly isotopic to the empty set relative to the boundary. -/
theorem smoothIsotopicRelBoundary_empty_left_iff {D : Set F} :
    SmoothIsotopicRelBoundary ∅ D ↔ D = ∅ :=
  Surface.smoothIsotopicRelBoundary_empty_left_iff

/-- A subset that is smoothly isotopic relative to the boundary to a smooth relative multicurve
is a smooth relative multicurve with the same end points. -/
theorem isSmoothRelMulticurve_of_smoothIsotopicRelBoundary {P C D : Set F}
    (h : SmoothIsotopicRelBoundary C D) (hC : IsSmoothRelMulticurve P C) :
    IsSmoothRelMulticurve P D :=
  h.isSmoothRelMulticurve hC

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- A shear of the half-plane along its boundary, which fixes every boundary point, carries an
arch onto the sheared arch: the two are smoothly isotopic relative to the boundary. -/
theorem smoothIsotopicRelBoundary_arch_shear (a b h c : ℝ) :
    SmoothIsotopicRelBoundary (halfPlaneArch a b h) (shearedArch a b h c) :=
  HalfPlaneArcs.smoothIsotopicRelBoundary_arch_shear a b h c

/-- The sheared arch is another subset of the half-plane than the arch. -/
theorem shearedArch_ne {a b h c : ℝ} (hc : c ≠ 0) (hab : a < b) (hh : 0 < h) :
    shearedArch a b h c ≠ halfPlaneArch a b h :=
  HalfPlaneArcs.sheared_arch_ne hc hab hh

/-- The translations of the half-plane along its boundary carry the arch over `[a, b]` onto the
arch over `[a + d, b + d]`: the two arches are smoothly isotopic. -/
theorem smoothIsotopic_arch_slide (a b h d : ℝ) :
    SmoothIsotopic (halfPlaneArch a b h) (halfPlaneArch (a + d) (b + d) h) :=
  HalfPlaneArcs.smoothIsotopic_arch_slide a b h d

/-- The arches over `[0, 1]` and over `[1, 2]` are smoothly isotopic, but not relative to the
boundary: an isotopy relative to the boundary does not move the end points. -/
theorem not_smoothIsotopicRelBoundary_arch_slide :
    ¬ SmoothIsotopicRelBoundary (halfPlaneArch 0 1 1) (halfPlaneArch 1 2 1) :=
  HalfPlaneArcs.not_smoothIsotopicRelBoundary_arch zero_le_one (by norm_num)

/-- The two ways of joining the four boundary points `(0, 0)`, `(0, 1)`, `(0, 2)`, `(0, 3)` by
two disjoint arches are not smoothly isotopic relative to the boundary. -/
theorem not_smoothIsotopicRelBoundary_arches :
    ¬ SmoothIsotopicRelBoundary (halfPlaneArch 0 1 1 ∪ halfPlaneArch 2 3 1)
      (halfPlaneArch 0 3 1 ∪ halfPlaneArch 1 2 1) :=
  HalfPlaneArcs.not_smoothIsotopicRelBoundary_pairings

/-- Stretching the half-plane away from its boundary, which fixes every boundary point, carries
an arch onto the arch of any other height over the same segment: the two are smoothly isotopic
relative to the boundary. -/
theorem smoothIsotopicRelBoundary_arch_height (a b : ℝ) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') :
    SmoothIsotopicRelBoundary (halfPlaneArch a b h) (halfPlaneArch a b h') :=
  HalfPlaneArcs.smoothIsotopicRelBoundary_arch_of_pos a b hh hh'

/-- In the half-plane without the point `(2, 0)` the arch over `[-1, 1]` that passes between the
boundary and the puncture and the arch that passes beyond the puncture are not smoothly isotopic
relative to the boundary, although they have the same end points. -/
theorem not_smoothIsotopicRelBoundary_puncturedArch {h h' : ℝ} (hh : 0 < h) (h2 : h < 2)
    (h2' : 2 < h') : ¬ SmoothIsotopicRelBoundary (puncturedArch h) (puncturedArch h') :=
  PuncturedArches.not_smoothIsotopicRelBoundary_preimage_arch hh h2 h2'

end HalfPlane

/-! ## Isotopy classes of smooth relative multicurves -/

/-- Two smooth relative multicurves with the same end points have the same class exactly if
they are smoothly isotopic relative to the boundary. -/
theorem mk_eq_mk_iff {P C D : Set F} (hC : IsSmoothRelMulticurve P C)
    (hD : IsSmoothRelMulticurve P D) :
    SmoothRelMulticurveClass.mk C hC = SmoothRelMulticurveClass.mk D hD ↔
      SmoothIsotopicRelBoundary C D :=
  SmoothRelMulticurveClass.mk_eq_mk_iff hC hD

/-- Every class is the class of a smooth relative multicurve. -/
theorem exists_mk_eq {P : Set F} (c : SmoothRelMulticurveClass P) :
    ∃ (C : Set F) (h : IsSmoothRelMulticurve P C), SmoothRelMulticurveClass.mk C h = c :=
  c.exists_mk_eq

/-- The members of the class of a smooth relative multicurve `D` are the subsets that are
smoothly isotopic to `D` relative to the boundary. -/
theorem mem_mk_iff {P C D : Set F} (hD : IsSmoothRelMulticurve P D) :
    C ∈ SmoothRelMulticurveClass.mk D hD ↔ SmoothIsotopicRelBoundary C D :=
  SmoothRelMulticurveClass.mem_mk_iff hD

/-- Every class has a member. -/
theorem exists_mem {P : Set F} (c : SmoothRelMulticurveClass P) : ∃ C : Set F, C ∈ c :=
  c.exists_mem

/-- A subset is a member of at most one class. -/
theorem eq_of_mem {P : Set F} {c c' : SmoothRelMulticurveClass P} {C : Set F} (h : C ∈ c)
    (h' : C ∈ c') : c = c' :=
  SmoothRelMulticurveClass.eq_of_mem h h'

/-- The members of a class are smooth relative multicurves with the given end points. -/
theorem isSmoothRelMulticurve_of_mem {P : Set F} {c : SmoothRelMulticurveClass P} {C : Set F}
    (h : C ∈ c) : IsSmoothRelMulticurve P C :=
  SmoothRelMulticurveClass.isSmoothRelMulticurve_of_mem h

/-- A class consists of the subsets that are smoothly isotopic to a given member relative to the
boundary. -/
theorem mem_iff_of_mem {P : Set F} {c : SmoothRelMulticurveClass P} {C D : Set F} (h : C ∈ c) :
    D ∈ c ↔ SmoothIsotopicRelBoundary C D :=
  SmoothRelMulticurveClass.mem_iff_of_mem h

/-- The members of a class are smoothly isotopic to one another: two smooth relative multicurves
that differ by a diffeomorphism of the surface fixing the boundary need not lie in one class. -/
theorem smoothIsotopic_of_mem {P : Set F} {c : SmoothRelMulticurveClass P} {C D : Set F}
    (hC : C ∈ c) (hD : D ∈ c) : SmoothIsotopic C D :=
  ((SmoothRelMulticurveClass.mem_iff_of_mem hC).1 hD).smoothIsotopic

/-- There is no class of smooth relative multicurves with an odd number of end points. -/
theorem isEmpty_of_not_even {P : Set F} (hP : ¬ Even P.ncard) :
    IsEmpty (SmoothRelMulticurveClass P) :=
  SmoothRelMulticurveClass.isEmpty_of_not_even hP

/-- The class of the empty smooth relative multicurve contains the empty set alone. -/
theorem mem_mk_empty_iff {C : Set F} (h : IsSmoothRelMulticurve (∅ : Set F) ∅) :
    C ∈ SmoothRelMulticurveClass.mk ∅ h ↔ C = ∅ :=
  SmoothRelMulticurveClass.mem_mk_empty_iff h

/-- Without end points, a class of smooth relative multicurves determines an isotopy class of
smooth multicurves of `Surface.SmoothMulticurveClass`: all its members are smooth multicurves of
that class. -/
theorem exists_smoothMulticurveClass (c : SmoothRelMulticurveClass (∅ : Set F)) :
    ∃ c' : SmoothMulticurveClass F, ∀ C ∈ c, C ∈ c' :=
  c.exists_smoothMulticurveClass

/-- In the punctured half-plane the round circle about the puncture is not a member of the class
of the empty smooth relative multicurve. -/
theorem puncturedCircle_notMem_mk_empty
    (h : IsSmoothRelMulticurve (∅ : Set PuncturedPlane.surface) ∅) :
    puncturedCircle 0 ∉ SmoothRelMulticurveClass.mk ∅ h := fun hmem => by
  have hcore : IsSmoothSimpleClosedCurve (puncturedCircle 0) :=
    Surface.isSmoothSimpleClosedCurve_core
  rw [(SmoothRelMulticurveClass.mem_mk_empty_iff h).1 hmem] at hcore
  exact Surface.not_isSmoothSimpleClosedCurve_empty hcore

section HalfPlane

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-- A class has many members: the sheared arches are members of the class of the arch. -/
theorem shearedArch_mem {a b h : ℝ} (c : ℝ)
    {k : SmoothRelMulticurveClass
      ({boundaryPoint a, boundaryPoint b} : Set (EuclideanHalfSpace 2))}
    (hk : halfPlaneArch a b h ∈ k) : shearedArch a b h c ∈ k :=
  (SmoothRelMulticurveClass.mem_iff_of_mem hk).2
    (HalfPlaneArcs.smoothIsotopicRelBoundary_arch_shear a b h c)

/-- The two ways of joining the four boundary points `(0, 0)`, `(0, 1)`, `(0, 2)`, `(0, 3)` by
two disjoint arches lie in different classes. -/
theorem arches_nested_notMem
    {k : SmoothRelMulticurveClass ({boundaryPoint 0, boundaryPoint 1, boundaryPoint 2,
      boundaryPoint 3} : Set (EuclideanHalfSpace 2))}
    (hk : halfPlaneArch 0 1 1 ∪ halfPlaneArch 2 3 1 ∈ k) :
    halfPlaneArch 0 3 1 ∪ halfPlaneArch 1 2 1 ∉ k := fun hk' =>
  HalfPlaneArcs.not_smoothIsotopicRelBoundary_pairings
    ((SmoothRelMulticurveClass.mem_iff_of_mem hk).1 hk')

/-- There is no class of smooth relative multicurves of the half-plane with the single end point
`(0, 0)`. -/
theorem isEmpty_class_singleton :
    IsEmpty (SmoothRelMulticurveClass ({boundaryPoint 0} : Set (EuclideanHalfSpace 2))) :=
  SmoothRelMulticurveClass.isEmpty_of_not_even (by rw [Set.ncard_singleton]; decide)

/-- In the half-plane the arches of all heights over one segment of the boundary line are
members of one class. -/
theorem halfPlaneArch_height_mem {a b h h' : ℝ} (hh : 0 < h) (hh' : 0 < h')
    {k : SmoothRelMulticurveClass
      ({boundaryPoint a, boundaryPoint b} : Set (EuclideanHalfSpace 2))}
    (hk : halfPlaneArch a b h ∈ k) : halfPlaneArch a b h' ∈ k :=
  (SmoothRelMulticurveClass.mem_iff_of_mem hk).2
    (HalfPlaneArcs.smoothIsotopicRelBoundary_arch_of_pos a b hh hh')

/-- In the half-plane without the point `(2, 0)` an arch over `[-1, 1]` that misses the puncture
is a smooth relative multicurve with the end points `(0, -1)` and `(0, 1)`. -/
theorem isSmoothRelMulticurve_puncturedArch {h : ℝ} (hh : 0 < h) (h2 : h ≠ 2) :
    IsSmoothRelMulticurve puncturedEnds (puncturedArch h) :=
  PuncturedArches.isSmoothRelMulticurve_preimage_arch (by norm_num) hh fun hc =>
    h2 (by
      have e : (2 : ℝ) = h * ((0 - -1) * (1 - 0)) := by
        simpa [PuncturedPlane.centre] using (HalfPlaneArcs.mem_arch_iff.1 hc).2
      linarith)

/-- In the half-plane without the point `(2, 0)` the arch over `[-1, 1]` that passes between the
boundary and the puncture and the arch that passes beyond the puncture lie in different classes:
the two crossless connections of two points on the outer boundary of an annulus. -/
theorem puncturedArch_notMem {h h' : ℝ} (hh : 0 < h) (h2 : h < 2) (h2' : 2 < h')
    {k : SmoothRelMulticurveClass puncturedEnds} (hk : puncturedArch h ∈ k) :
    puncturedArch h' ∉ k := fun hk' =>
  PuncturedArches.not_smoothIsotopicRelBoundary_preimage_arch hh h2 h2'
    ((SmoothRelMulticurveClass.mem_iff_of_mem hk).1 hk')

end HalfPlane

end Surface.SmoothRelMulticurveSanity
