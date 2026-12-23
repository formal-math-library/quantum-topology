/-
Tests: the virtual link of a link in a thickened surface.
-/
import Canon.Virtual.VirtualLinkOf
import Canon.Virtual.GaussDiagramOf.Sanity
import Canon.Virtual.SurfaceIsotopy.Sanity
import Canon.Virtual.VirtualLink.Sanity
import Canon.Lemmas.Virtual.StablePairs
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod

/-!
# Tests: the virtual link of a link in a thickened surface

The surface may have a boundary.  The annulus `Circle × [0, 1]` is a compact oriented surface
whose boundary is two circles; its core circle, at the level `1/2` of the thickened annulus, has
the virtual knot of the diagram on one circle without arrows, which is also the virtual knot of
the meridian of the torus and of the equator of the sphere.

On a closed surface the relation is the one spelled out with the links in thickened closed
surfaces of `Virtual.SurfaceLink`: the link is isotopic, in the sense of
`Virtual.SurfaceLink.IsIsotopic`, to a link which has a Gauss diagram, in the sense of
`Virtual.SurfaceLink.HasGaussDiagram`, that is a diagram of the virtual link.

The pairs of the other tests are explicit: the meridian of the torus over its longitude (the
virtual Hopf link), the same link in the torus with the reversed orientation, the meridian of the
torus alone, the equator of the sphere, two equators of the sphere stacked one above the other,
and two spheres with a circle on each.

A link whose own projection is regular has the virtual link of its Gauss diagram.  The projection
of the virtual Hopf link has one arrow, from the circle of the upper component to the circle of
the lower one, of sign `1`; its virtual link is not the virtual link of the diagram without
arrows.  With the orientation of the torus reversed the arrow is negative, and the two virtual
links differ.

Crossings of a component with itself are recorded, and the arrow ends are read along each
circle in the direction of the component: a knot in the thickened torus whose projection crosses
itself twice has the two negative arrows of its crossings, and not the same diagram read
backwards; its virtual knot is the trivial one.

The link is taken up to isotopy.  The projection of the two stacked equators is not regular, so
it has no Gauss diagram; still the link has a virtual link, that of two circles without arrows,
because an isotopy moves the two equators to different latitudes.  Isotopic links have the same
virtual links.

Something fails: a link with two components in the thickened union of two spheres has a
component over each sphere, so in no regular projection do the two components cross, and its
virtual link is not the virtual Hopf link.  And a link has no virtual link at all when a component
of the surface contains no part of it: the link without components in the thickened sphere.
-/

namespace Virtual

open scoped Manifold ContDiff
open Virtual.Witnesses Virtual.SurfaceLink GaussDiagramB Module

/-- The surface of a link in a thickened closed surface has dimension two. -/
instance factFinrankSurfaceLink (P : SurfaceLink) : Fact (finrank ℝ P.E = 2) := ⟨P.finrank_eq⟩

/-- The model vector space of the torus and of the annulus has dimension two. -/
instance factFinrankTorusModel :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨finrank_torusModel⟩

/-- The model vector space of the sphere has dimension two. -/
instance factFinrankSphereModel : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### General properties -/

section General

variable {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- An isotopy moves each component of a link inside one connected component of the ambient
space. -/
theorem mem_connectedComponent_of_isotopicB {L L' : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n}
    (h : L.IsotopicB L') (i : Fin n) (t : ℝ) : L' i t ∈ connectedComponent (L i t) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hc : Continuous fun u : ℝ => F u i t :=
    (hF i).continuous.comp (continuous_id.prodMk continuous_const)
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩

/-- Isotopic links meet the same connected components of the thickened surface. -/
theorem meets_of_equivalent {L L' : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n}
    (h : L.Equivalent L') (hm : ∀ x : S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (x : S × unitInterval) : ∃ i t, L' i t ∈ connectedComponent x := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨i, t, hit⟩ := hm x
  refine ⟨σ.symm i, t, ?_⟩
  have h1 := mem_connectedComponent_of_isotopicB hσ (σ.symm i) t
  have h2 : L.reindex σ (σ.symm i) t = L i t := by
    change L (σ (σ.symm i)) t = L i t
    rw [Equiv.apply_symm_apply]
  rw [h2, ← connectedComponent_eq hit] at h1
  exact h1

variable [IsManifold I ∞ S] [T2Space S] [CompactSpace S] [Fact (finrank ℝ E = 2)]

/-- A regular projection of the link itself may be used: if every component of the thickened
surface contains a point of the link `L`, the link misses the boundary of the thickened surface,
`G` is a Gauss diagram of its projection and a diagram of the virtual link `V`, then `V` is the
virtual link of `L`. -/
theorem hasVirtualLink_of_isGaussDiagramOfProjection {o : Manifold.Orientation I S}
    {L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n} {G : GaussDiagramB n}
    {V : VirtualLink n} (hm : ∀ x : S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
    (hi : ∀ i t, L i t ∉ (I.prod (𝓡∂ 1)).boundary (S × unitInterval))
    (h : IsGaussDiagramOfProjection o L G) (hG : G ∈ V.diagrams) : HasVirtualLink o L V :=
  ⟨hm, L, G, Knot.Link.Equivalent.refl L, hi, h, hG⟩

/-- Isotopic links have the same virtual links. -/
theorem hasVirtualLink_iff_of_equivalent {o : Manifold.Orientation I S}
    {L L₁ : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n} (h : L.Equivalent L₁)
    (V : VirtualLink n) : HasVirtualLink o L V ↔ HasVirtualLink o L₁ V := by
  constructor
  · rintro ⟨hm, L', G, hL, hi, hG, hV⟩
    exact ⟨meets_of_equivalent h hm, L', G, h.symm.trans hL, hi, hG, hV⟩
  · rintro ⟨hm, L', G, hL, hi, hG, hV⟩
    exact ⟨meets_of_equivalent h.symm hm, L', G, h.trans hL, hi, hG, hV⟩

/-- The components of a link are not numbered: the link with its components renumbered has the
same virtual links. -/
theorem hasVirtualLink_reindex_iff {o : Manifold.Orientation I S}
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n) (σ : Equiv.Perm (Fin n))
    (V : VirtualLink n) : HasVirtualLink o (L.reindex σ) V ↔ HasVirtualLink o L V :=
  (hasVirtualLink_iff_of_equivalent ⟨σ, Knot.Link.IsotopicB.refl _⟩ V).symm

/-- Every connected component of the surface contains part of a link which has a virtual link:
each point of the surface lies in the connected component of a point of the projection. -/
theorem HasVirtualLink.exists_proj_mem_connectedComponent {o : Manifold.Orientation I S}
    {L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n} {V : VirtualLink n}
    (h : HasVirtualLink o L V) (x : S) : ∃ i t, (L i t).1 ∈ connectedComponent x := by
  obtain ⟨i, t, hit⟩ := h.1 (x, 0)
  exact ⟨i, t, continuous_fst.image_connectedComponent_subset (x, 0) ⟨_, hit, rfl⟩⟩

end General

/-! ### Closed surfaces -/

/-- Over a surface without boundary, the boundary of the thickened surface consists of its two
ends: a point misses it exactly if its height lies strictly between `0` and `1`. -/
theorem mem_boundary_thickened_iff {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [BoundarylessManifold I S] (p : S × unitInterval) :
    p ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) ↔ ¬ (p.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
  constructor
  · rintro ⟨-, h | h⟩ hp
    · have h2 : (p.2 : ℝ) = 0 := congrArg Subtype.val h
      exact absurd hp.1 (by rw [h2]; exact lt_irrefl _)
    · have h2 : (p.2 : ℝ) = 1 := congrArg Subtype.val h
      exact absurd hp.2 (by rw [h2]; exact lt_irrefl _)
  · intro hp
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hne
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    refine hp ⟨lt_of_le_of_ne p.2.2.1 fun h0 => hne.1 (Subtype.ext h0.symm),
      lt_of_le_of_ne p.2.2.2 fun h1 => hne.2 (Subtype.ext h1)⟩

/-- On a closed surface the relation is the one spelled out with the links in thickened closed
surfaces: `V` is the virtual link of the link of the pair `P` exactly if some link `L` in the
interior of the thickened surface, meeting each of its components, is isotopic to the link of
`P`, in the sense of `Virtual.SurfaceLink.IsIsotopic`, and has a Gauss diagram, in the sense of
`Virtual.SurfaceLink.HasGaussDiagram`, which is a diagram of `V`. -/
theorem hasVirtualLink_iff_exists_isIsotopic (P : SurfaceLink) (V : VirtualLink P.n) :
    HasVirtualLink P.orientation P.link V ↔
      ∃ (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
        (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
        (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x)
        (G : GaussDiagramB P.n),
        P.IsIsotopic (P.withLink L h₁ h₂) ∧ (P.withLink L h₁ h₂).HasGaussDiagram G ∧
          G ∈ V.diagrams := by
  constructor
  · rintro ⟨hm, L, G, hL, hi, hG, hV⟩
    have h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun i t =>
      (mem_boundary_thickened_iff (L i t)).not_left.1 (hi i t)
    exact ⟨L, h₁, meets_of_equivalent hL hm, G, ⟨L, h₁, meets_of_equivalent hL hm, hL, rfl⟩,
      hG, hV⟩
  · rintro ⟨L, h₁, h₂, G, hiso, hG, hV⟩
    exact ⟨P.meets, L, G, (SurfaceIsotopy.Sanity.isIsotopic_withLink_iff P L h₁ h₂).1 hiso,
      fun i t => (mem_boundary_thickened_iff (L i t)).not_left.2 (h₁ i t), hG, hV⟩

/-- A Gauss diagram of the link of a pair, in the sense of `Virtual.SurfaceLink.HasGaussDiagram`,
which is a diagram of the virtual link `V`, makes `V` the virtual link of the link. -/
theorem hasVirtualLink_of_hasGaussDiagram {P : SurfaceLink} {G : GaussDiagramB P.n}
    (h : P.HasGaussDiagram G) {V : VirtualLink P.n} (hG : G ∈ V.diagrams) :
    HasVirtualLink P.orientation P.link V :=
  hasVirtualLink_of_isGaussDiagramOfProjection P.meets (Sanity.link_notMem_boundary P) h hG

/-- A link whose projection is regular and has no crossing has the virtual link of the diagram
without arrows, the unlink with as many components. -/
theorem hasVirtualLink_of_no_crossings (P : SurfaceLink) (hP : P.IsRegular)
    (hno : ∀ i s j t, P.proj i s = P.proj j t → ¬ P.height j t < P.height i s)
    (V : VirtualLink P.n) (hV : emptyGauss P.n ∈ V.diagrams) :
    HasVirtualLink P.orientation P.link V :=
  hasVirtualLink_of_hasGaussDiagram
    ⟨hP, (no_crossings_iff
      (fun i s j t => P.proj i s = P.proj j t ∧ P.height j t < P.height i s)
      (fun i s j t =>
        IsPositivePair (P.orientation.toFun (P.proj i s)) (P.tangent i s) (P.tangent j t))
      (fun i s j t _ _ _ _ h => hno i s j t h.1 h.2) (emptyGauss P.n)).2 rfl⟩ hV

/-! ### The virtual Hopf link -/

/-- The virtual Hopf link.  The pair `hopfPair` is the torus `Circle × Circle` with its standard
orientation, the meridian `t ↦ (e^{it}, 1)` at height `2/3` and the longitude `t ↦ (1, e^{it})` at
height `1/3`.  The projection is regular, and its Gauss diagram is one arrow of sign `1` from the
first circle, that of the upper component, to the second; it is not the arrow of sign `-1`, nor
an arrow from the second circle to the first.  The virtual link of the link is the virtual link
of this diagram, and this is not the virtual link of two circles without arrows. -/
theorem hasVirtualLink_hopfPair :
    hopfPair.orientation = Surface.torusOrientation ∧
      (∀ t : ℝ, hopfPair.link (0 : Fin 2) t = ((Circle.exp t, 1), twoThirds)) ∧
      (∀ t : ℝ, hopfPair.link (1 : Fin 2) t = ((1, Circle.exp t), third)) ∧
      IsGaussDiagramOfProjection hopfPair.orientation hopfPair.link (arrowGauss 1) ∧
      ¬ IsGaussDiagramOfProjection hopfPair.orientation hopfPair.link (arrowGauss (-1)) ∧
      (∀ s : ℤˣ,
        ¬ IsGaussDiagramOfProjection hopfPair.orientation hopfPair.link (arrowGaussRev s)) ∧
      ∃ V : VirtualLink 2, HasVirtualLink hopfPair.orientation hopfPair.link V ∧
        arrowGauss 1 ∈ V.diagrams ∧ emptyGauss 2 ∉ V.diagrams := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, hopf_hasGaussDiagram.2.2.2, hopf_not_negative,
    hopf_not_reversed, VirtualLink.ofDiagram (arrowGauss 1),
    hasVirtualLink_of_hasGaussDiagram hopf_hasGaussDiagram.2.2.2
      (VirtualLink.mem_diagrams_ofDiagram _),
    VirtualLink.mem_diagrams_ofDiagram _, fun h => ?_⟩
  have h1 := VirtualLink.mixedWrithe_eq_of_mem_diagrams _ _ _
    (VirtualLink.mem_diagrams_ofDiagram (arrowGauss 1)) h
  exact absurd h1 (by decide)

/-- The sign of the arrow is read off with the orientation of the surface.  In the torus with
the reversed orientation the same two curves, at the same heights, have as Gauss diagram the
arrow of sign `-1` and not the arrow of sign `1`; the virtual link of the link is the virtual
link of the diagram with one negative arrow, and this is not the virtual link of the diagram
with one positive arrow. -/
theorem hasVirtualLink_hopfPair_reverseSurface :
    hopfPair.reverseSurface.orientation = -Surface.torusOrientation ∧
      hopfPair.reverseSurface.link = hopfPair.link ∧
      (∀ s : ℤˣ, IsGaussDiagramOfProjection hopfPair.reverseSurface.orientation
        hopfPair.reverseSurface.link (arrowGauss s) ↔ s = -1) ∧
      ∃ V : VirtualLink 2,
        HasVirtualLink hopfPair.reverseSurface.orientation hopfPair.reverseSurface.link V ∧
          arrowGauss (-1) ∈ V.diagrams ∧ arrowGauss 1 ∉ V.diagrams := by
  refine ⟨rfl, rfl, fun s => (hopf_reversed_hasGaussDiagram_iff s).2.2.2,
    VirtualLink.ofDiagram (arrowGauss (-1)),
    hasVirtualLink_of_hasGaussDiagram ((hopf_reversed_hasGaussDiagram_iff (-1)).2.2.2.2 rfl)
      (VirtualLink.mem_diagrams_ofDiagram _),
    VirtualLink.mem_diagrams_ofDiagram _, fun h => ?_⟩
  have h1 := VirtualLink.mixedWrithe_eq_of_mem_diagrams _ _ _
    (VirtualLink.mem_diagrams_ofDiagram (arrowGauss (-1))) h
  exact absurd h1 (by decide)

/-! ### Knots without crossings -/

/-- The virtual link forgets the surface.  The meridian `t ↦ (e^{it}, 1)` of the torus and the
equator `t ↦ (cos t, sin t, 0)` of the sphere, both at height `1/2`, have the same virtual knot:
the one of the diagram on one circle without arrows. -/
theorem hasVirtualLink_meridianPair_unknotSphere :
    (∀ t : ℝ, (meridianPair.link (0 : Fin 1) t).1 = (Circle.exp t, 1)) ∧
      (∀ t : ℝ, (Sanity.unknotSphere.proj (0 : Fin 1) t).1 = !₂[Real.cos t, Real.sin t, 0]) ∧
      ∃ V : VirtualLink 1, HasVirtualLink meridianPair.orientation meridianPair.link V ∧
        HasVirtualLink Sanity.unknotSphere.orientation Sanity.unknotSphere.link V ∧
        emptyGauss 1 ∈ V.diagrams := by
  exact ⟨fun _ => rfl, Sanity.unknotSphere_proj, VirtualLink.ofDiagram (emptyGauss 1),
    hasVirtualLink_of_hasGaussDiagram ((meridian_hasGaussDiagram_iff.2.2 _).2 rfl)
      (VirtualLink.mem_diagrams_ofDiagram _),
    hasVirtualLink_of_no_crossings Sanity.unknotSphere Sanity.isRegular_unknotSphere
      (fun _ _ _ _ _ h => lt_irrefl _ h) _ (VirtualLink.mem_diagrams_ofDiagram _),
    VirtualLink.mem_diagrams_ofDiagram _⟩

/-! ### Isotopy -/

/-- The link is taken up to isotopy.  Two copies of the equator of the sphere, stacked at the
levels `1/3` and `2/3`, have a projection which is not regular, and so no Gauss diagram of their
own; still they have a virtual link, the one of two circles without arrows: an isotopy moves the
two circles to different latitudes, where their projections are disjoint. -/
theorem hasVirtualLink_stackedSphere :
    (∀ (i : Fin 2) (t : ℝ),
        (Sanity.stackedSphere.proj i t).1 = !₂[Real.cos t, Real.sin t, 0] ∧
          Sanity.stackedSphere.height i t = if i = 0 then 1 / 3 else 2 / 3) ∧
      (∀ G : GaussDiagramB 2, ¬ IsGaussDiagramOfProjection Sanity.stackedSphere.orientation
        Sanity.stackedSphere.link G) ∧
      ∃ V : VirtualLink 2,
        HasVirtualLink Sanity.stackedSphere.orientation Sanity.stackedSphere.link V ∧
          emptyGauss 2 ∈ V.diagrams := by
  refine ⟨Sanity.stackedSphere_apply, fun G h => Sanity.not_isRegular_stackedSphere h.1,
    VirtualLink.ofDiagram (emptyGauss 2), ?_, VirtualLink.mem_diagrams_ofDiagram _⟩
  refine (hasVirtualLink_iff_of_equivalent
    (L := Sanity.stackedSphere.link) (L₁ := Sanity.spreadSphere.link)
    isotopic_stackedS2_spreadS2.equivalent _).2
    (hasVirtualLink_of_no_crossings Sanity.spreadSphere Sanity.isRegular_spreadSphere
      (fun i s j t h hlt => ?_) _ (VirtualLink.mem_diagrams_ofDiagram _))
  obtain rfl : i = j := spreadS2_index_eq one_ne_zero h
  exact lt_irrefl _ hlt

/-! ### A knot whose projection crosses itself -/

/-- Crossings of a component with itself are recorded, and the arrow ends on a circle are read in
the direction of the component.  The knot `t ↦ (sin t, cos 3t, sin 2t)` of `ℝ³` is moved into the
thickened torus, with its standard orientation, where it lies over the curve
`t ↦ (e^{i 2 arctan (sin t)}, e^{i 2 arctan (cos 3t)})` at the height
`1/2 + arctan (sin 2t) / π`.  Its projection crosses itself twice, over the parameters `π/6`,
`5π/6` and over `7π/6`, `11π/6`, the first of each pair on the upper branch, and both crossings
are negative.  So two arrows of sign `ε` on one circle, the head of each next after its tail, are
a Gauss diagram of the projection exactly if `ε = -1`; the same diagram read against the
direction of the knot, in which the tail of each arrow is next after its head, is not one; and
every Gauss diagram of the projection has two arrows.  The virtual knot of this knot is the
trivial one, that of the circle without arrows: two first Reidemeister moves remove the two
arrows. -/
theorem hasVirtualLink_torusLift_lissajous :
    (torusLift Knot.lissajous).orientation = Surface.torusOrientation ∧
      (∀ t : ℝ, ((torusLift Knot.lissajous).link (0 : Fin 1) t).1 =
          (Circle.exp (2 * Real.arctan (Real.sin t)),
            Circle.exp (2 * Real.arctan (Real.cos (3 * t)))) ∧
        (((torusLift Knot.lissajous).link (0 : Fin 1) t).2 : ℝ) =
          1 / 2 + Real.arctan (Real.sin (2 * t)) / Real.pi) ∧
      (∀ ε : ℤˣ, IsGaussDiagramOfProjection (torusLift Knot.lissajous).orientation
        (torusLift Knot.lissajous).link (Diagram.PlaneDiagram.lissajousGauss ε) ↔ ε = -1) ∧
      ¬ IsGaussDiagramOfProjection (torusLift Knot.lissajous).orientation
        (torusLift Knot.lissajous).link Diagram.PlaneDiagram.lissajousGaussTurned ∧
      (∀ G : GaussDiagramB 1, IsGaussDiagramOfProjection (torusLift Knot.lissajous).orientation
        (torusLift Knot.lissajous).link G → G.arrows = 2) ∧
      ∃ V : VirtualLink 1,
        HasVirtualLink (torusLift Knot.lissajous).orientation (torusLift Knot.lissajous).link V ∧
          Diagram.PlaneDiagram.lissajousGauss (-1) ∈ V.diagrams ∧ emptyGauss 1 ∈ V.diagrams := by
  have key := (torusLift_hasGaussDiagram_iff Knot.lissajous Knot.lissajousDiagram
    (Diagram.PlaneDiagram.isProjectionOf_ofLink Knot.lissajous _ _ _)).2.2
  have hD := Knot.lissajousDiagram_apply 0
  have ho := Knot.lissajousDiagram_isOver_iff 0
  have h₁ : VirtualEquiv.IsOmega1Move (emptyGauss 1) (kinkDiagram (-1)) := by decide
  have h₂ : VirtualEquiv.IsOmega1Move (kinkDiagram (-1))
      (Diagram.PlaneDiagram.lissajousGauss (-1)) := by decide
  refine ⟨rfl, fun t => ⟨rfl, rfl⟩,
    fun ε => (key _).trans (Diagram.PlaneDiagram.hasGaussDiagram_lissajous_iff hD ho ε),
    fun h => Diagram.PlaneDiagram.not_hasGaussDiagram_lissajous_turned hD ho ((key _).1 h),
    fun G h => Diagram.PlaneDiagram.HasGaussDiagram.arrows_lissajous hD ho ((key G).1 h),
    VirtualLink.ofDiagram (emptyGauss 1), ?_, h₁.virtualEquiv.trans h₂.virtualEquiv,
    VirtualLink.mem_diagrams_ofDiagram _⟩
  exact hasVirtualLink_of_hasGaussDiagram (P := torusLift Knot.lissajous)
    ((key _).2 ((Diagram.PlaneDiagram.hasGaussDiagram_lissajous_iff hD ho (-1)).2 rfl))
    (h₁.virtualEquiv.trans h₂.virtualEquiv)

/-! ### A surface with boundary -/

/-- The standard orientation of the annulus `Circle × [0, 1]`: the counterclockwise direction of
the circle followed by the increasing direction of the interval. -/
noncomputable def annulusOrientation :
    Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × unitInterval) :=
  Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)

/-- The core circle `t ↦ (e^{it}, 1/2)` of the annulus `Circle × [0, 1]`, at the level `1/2` of
the thickened annulus. -/
noncomputable def annulusCore :
    Knot.Link (((𝓡 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((Circle × unitInterval) × unitInterval) 1 :=
  shadowLink (fun _ t => ((Circle.exp t, half) : Circle × unitInterval)) (fun _ _ => half)
    (fun _ => contMDiff_circleExp.prodMk contMDiff_const) (fun _ => contMDiff_const)
    (fun _ t => by simp) (fun _ _ => rfl)
    (fun _ t => Or.inl (by
      have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
      exact mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := 𝓡 1)
        ((contMDiff_fst.mdifferentiable hn) _)
        (((contMDiff_circleExp.prodMk contMDiff_const).mdifferentiable hn) t)
        (Manifold.mfderiv_circleExp_ne_zero t)))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, circleExp_inj (congrArg Prod.fst h)⟩)

/-- A surface with boundary.  The annulus `Circle × [0, 1]` is a compact surface whose boundary
consists of the two circles `Circle × 0` and `Circle × 1`.  Its core circle `t ↦ (e^{it}, 1/2)`,
at the level `1/2` of the thickened annulus, is a link in the thickened annulus, and its virtual
link is the virtual knot of the diagram on one circle without arrows; this is also the virtual
knot of the meridian of the torus. -/
theorem hasVirtualLink_annulusCore :
    ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × unitInterval) = Set.univ ×ˢ {0, 1} ∧
      (∀ t : ℝ, annulusCore 0 t = ((Circle.exp t, half), half)) ∧
      ∃ V : VirtualLink 1, HasVirtualLink annulusOrientation annulusCore V ∧
        HasVirtualLink meridianPair.orientation meridianPair.link V ∧
        emptyGauss 1 ∈ V.diagrams := by
  refine ⟨?_, fun _ => rfl, VirtualLink.ofDiagram (emptyGauss 1), ?_,
    hasVirtualLink_of_hasGaussDiagram ((meridian_hasGaussDiagram_iff.2.2 _).2 rfl)
      (VirtualLink.mem_diagrams_ofDiagram _),
    VirtualLink.mem_diagrams_ofDiagram _⟩
  · rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    rfl
  · refine hasVirtualLink_of_isGaussDiagramOfProjection
      (fun x => ⟨0, 0, by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact Set.mem_univ _⟩)
      (fun _ _ => ?_) ⟨⟨fun i t => ?_, fun i j k s t u _ _ => Or.inl rfl,
        fun i j s t _ h => absurd rfl h⟩, ?_⟩ (VirtualLink.mem_diagrams_ofDiagram _)
    · rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_of_boundaryless_left,
        boundary_Icc]
      have h0 : half ≠ (⊥ : unitInterval) := fun h => by
        have := congrArg Subtype.val h
        norm_num [half] at this
      have h1 : half ≠ (⊤ : unitInterval) := fun h => by
        have := congrArg Subtype.val h
        norm_num [half] at this
      rintro (⟨-, h | h⟩ | ⟨⟨-, h | h⟩, -⟩)
      exacts [h0 h, h1 h, h0 h, h1 h]
    · have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
      exact mfderiv_apply_one_ne_zero (mfderiv_ne_zero_of_comp (g := Prod.fst) (I' := 𝓡 1)
        ((contMDiff_fst.mdifferentiable hn) _)
        (((contMDiff_circleExp.prodMk contMDiff_const).mdifferentiable hn) t)
        (Manifold.mfderiv_circleExp_ne_zero t))
    · exact (no_crossings_iff
        (fun i s j t => (annulusCore i s).1 = (annulusCore j t).1 ∧
          ((annulusCore j t).2 : ℝ) < (annulusCore i s).2)
        (fun i s j t => IsPositivePair (annulusOrientation.toFun (annulusCore i s).1)
          (projTangent annulusCore i s) (projTangent annulusCore j t))
        (fun i s j t _ _ _ _ h => lt_irrefl _ h.2) (emptyGauss 1)).2 rfl

/-! ### Something fails -/

/-- If the surface has as many connected components as the link has components, then each
component of the surface carries the projection of one component of the link only.  The
projections of different components do not meet, so a Gauss diagram of the link has no arrow
between two different circles: the sum of the signs of such arrows is zero. -/
theorem HasGaussDiagram.mixedWrithe_eq_zero_of_card_eq {P : SurfaceLink} {G : GaussDiagramB P.n}
    (h : P.HasGaussDiagram G) (hc : Nat.card (ConnectedComponents P.S) = P.n) :
    G.mixedWrithe = 0 := by
  have hinj : Function.Injective fun i : Fin P.n =>
      (ConnectedComponents.mk (P.proj i 0) : ConnectedComponents P.S) :=
    ((Sanity.surjective_component P).bijective_of_nat_card_le
      (by rw [Nat.card_fin, hc])).1
  have hcomp : ∀ (i : Fin P.n) (s : ℝ), (ConnectedComponents.mk (P.proj i s) :
      ConnectedComponents P.S) = ConnectedComponents.mk (P.proj i 0) := by
    intro i s
    rw [ConnectedComponents.coe_eq_coe']
    exact (isPreconnected_range (Sanity.contMDiff_proj P i).continuous).subset_connectedComponent
      ⟨0, rfl⟩ ⟨s, rfl⟩
  have hdisj : ∀ (i j : Fin P.n) (s t : ℝ), P.proj i s = P.proj j t → i = j := by
    intro i j s t hst
    refine hinj ?_
    change (ConnectedComponents.mk (P.proj i 0) : ConnectedComponents P.S) =
      ConnectedComponents.mk (P.proj j 0)
    rw [← hcomp i s, ← hcomp j t, hst]
  obtain ⟨ends, θ, hcirc, -, -, harrow, -⟩ := h.2
  unfold GaussDiagramB.mixedWrithe
  refine Finset.sum_eq_zero fun a _ => if_pos ?_
  obtain ⟨i, hi⟩ := G.exists_mem_circle_of_end (tail a)
  obtain ⟨j, hj⟩ := G.exists_mem_circle_of_end (head a)
  have hi' : (a, false) ∈ ends i := by
    rw [hcirc i] at hi
    exact hi
  have hj' : (a, true) ∈ ends j := by
    rw [hcirc j] at hj
    exact hj
  obtain rfl : i = j := hdisj i j _ _ (harrow a i j hi' hj').1.1
  exact ⟨i, hi, hj⟩

/-- A link each of whose components lies over a component of the surface of its own has a
virtual link without linking between different components: if the surface of `P` has as many
connected components as the link has components, then in every Gauss diagram of the virtual link
of `P` the signs of the arrows between different circles add up to zero. -/
theorem HasVirtualLink.mixedWrithe_eq_zero_of_card_eq {P : SurfaceLink} {V : VirtualLink P.n}
    (h : HasVirtualLink P.orientation P.link V)
    (hc : Nat.card (ConnectedComponents P.S) = P.n)
    (G : GaussDiagramB P.n) (hG : G ∈ V.diagrams) : G.mixedWrithe = 0 := by
  obtain ⟨L, h₁, h₂, G', -, hG', hGV⟩ := (hasVirtualLink_iff_exists_isIsotopic P V).1 h
  have h0 : G'.mixedWrithe = 0 := HasGaussDiagram.mixedWrithe_eq_zero_of_card_eq
    (P := P.withLink L h₁ h₂) hG' hc
  exact (VirtualLink.mixedWrithe_eq_of_mem_diagrams V G G' hG hGV).trans h0

/-- Something fails.  The pair `twoSpheresPair half half_interior` is a link with two components
in the thickened union of two spheres, the circle of latitude at height `3/5` on the first sphere
and the circle at height `-3/5` on the second, both at the level `1/2`.  Its virtual link is not
the virtual Hopf link, the virtual link of the diagram with one arrow between two circles: every
link isotopic to it has a component over each sphere, so its two components never cross in a
projection. -/
theorem not_hasVirtualLink_twoSpheresPair :
    (twoSpheresPair half half_interior).n = 2 ∧
      Nat.card (ConnectedComponents (twoSpheresPair half half_interior).S) = 2 ∧
      ∀ V : VirtualLink 2, arrowGauss 1 ∈ V.diagrams →
        ¬ HasVirtualLink (twoSpheresPair half half_interior).orientation
          (twoSpheresPair half half_interior).link V := by
  have hcard : Nat.card (ConnectedComponents (S2 ⊕ S2)) = 2 := by
    have hle := Sanity.card_connectedComponents_le (twoSpheresPair half half_interior)
    have hfin : Finite (ConnectedComponents (S2 ⊕ S2)) :=
      Finite.of_surjective _ (Sanity.surjective_component (twoSpheresPair half half_interior))
    have hne : (ConnectedComponents.mk (Sum.inl northPole) : ConnectedComponents (S2 ⊕ S2)) ≠
        ConnectedComponents.mk (Sum.inr northPole) := by
      intro h
      rw [ConnectedComponents.coe_eq_coe'] at h
      obtain ⟨x, hx⟩ := (isClopen_range_inr (X := S2) (Y := S2)).connectedComponent_subset
        (Set.mem_range_self northPole) h
      exact Sum.inr_ne_inl hx
    have hnt : Nontrivial (ConnectedComponents (S2 ⊕ S2)) := ⟨⟨_, _, hne⟩⟩
    have hlt := Finite.one_lt_card_iff_nontrivial.2 hnt
    have hn : (twoSpheresPair half half_interior).n = 2 := rfl
    change Nat.card (ConnectedComponents (S2 ⊕ S2)) ≤ (twoSpheresPair half half_interior).n at hle
    omega
  refine ⟨rfl, hcard, fun V hV h => ?_⟩
  have h0 : (arrowGauss 1).mixedWrithe = 0 :=
    HasVirtualLink.mixedWrithe_eq_zero_of_card_eq (P := twoSpheresPair half half_interior) h hcard
      (arrowGauss 1) hV
  exact absurd h0 (by decide)

/-- Something fails.  Every component of the surface must contain part of the link: the link
without components in the thickened sphere has no virtual link, not even the virtual link of the
diagram without circles. -/
theorem not_hasVirtualLink_sphere_of_no_component
    (L : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 0) (V : VirtualLink 0) :
    ¬ HasVirtualLink (Manifold.sphereOrientation 2) L V := by
  rintro ⟨hm, -⟩
  obtain ⟨i, -⟩ := hm (northPole, 0)
  exact i.elim0

end Virtual
