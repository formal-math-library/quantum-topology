/-
Tests and examples for the subsets of a manifold that are framed links.
-/
import Canon.Skein.IsFramedLink
import Canon.Skein.FramedLink.Sanity
import Canon.Skein.Cable
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Teichmuller.AnnulusKnot
import Canon.Lemmas.Teichmuller.CuspLoop
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Tests for framed links as subsets

* What the predicate says: the sets of points of the framed links `Skein.FramedLink I M` are the
  framed links, each for exactly one of them; a subset is a framed link exactly when a family of
  `n ≥ 0` pairwise disjoint embedded annuli in the interior sweeps it out.
* Examples of the kind of the sources.  The empty set.  In the thickened plane: the cylinder over
  the unit circle between two heights (the trivial knot with its vertical framing) and stacks of
  `n` such cylinders.  In `ℝ³`: the flat annulus around the unit circle, the cylinder over it,
  the annuli with `k` full twists, and the blackboard bands of a link over a plane diagram, the
  curl over the figure eight among them.  In thickened surfaces: the loop round a puncture of the
  sphere with three punctures and the core loop of an annulus with boundary, each with its
  vertical framing.  In the thickened plane `ℂ × [0, 1]`, a three-manifold with boundary: the
  flat round annulus at a level strictly between `0` and `1`.
* What is not a framed link: a point; the whole space; the unit circle, a knot without a band;
  an open cylinder, a cylinder of unbounded height and a flat strip; any set through a boundary
  point of the manifold, such as the flat round annulus at the level `0` or `1` of
  `ℂ × [0, 1]`; and, on the real line, every set but the empty one.
* Properties: a framed link is compact, lies in the interior and is homeomorphic to a disjoint
  union of finitely many annuli `Circle × [-1, 1]`, as many as the bands of any family sweeping
  it out, and it is the image of a closed embedding of that union; running the bands backwards
  gives the same framed link; the union of two disjoint framed links is one; so is the image of
  one under a smooth map that embeds it in the interior.
-/

namespace Skein

namespace IsFramedLinkSanity

open scoped Manifold ContDiff Topology
open Set FramedLinkSanity

/-! ### The predicate and the type of framed links -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold J ∞ N]

/-- The set of points of a framed link `L : Skein.FramedLink I M` is a framed link. -/
theorem isFramedLink_coe (L : FramedLink I M) : IsFramedLink I (L : Set M) :=
  ⟨L, rfl⟩

/-- The words of the source: a subset is a framed link exactly when it is swept out by a family
of `n ≥ 0` pairwise disjoint embedded annuli in the interior of the manifold. -/
theorem isFramedLink_iff_exists_bands {K : Set M} :
    IsFramedLink I K ↔ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ K = bandSet b := by
  constructor
  · rintro ⟨L, rfl⟩
    exact L.exists_bands
  · intro h
    exact ⟨⟨K, h⟩, rfl⟩

/-- The set swept out by a family of bands is a framed link. -/
theorem isFramedLink_bandSet {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsFramedLink I (bandSet b) :=
  isFramedLink_iff_exists_bands.2 ⟨n, b, hb, rfl⟩

/-- A subset that is a framed link is the set of points of exactly one `Skein.FramedLink I M`:
the subsets that are framed links correspond to the terms of that type. -/
theorem existsUnique_coe_eq {K : Set M} (h : IsFramedLink I K) :
    ∃! L : FramedLink I M, (L : Set M) = K := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, hL, fun L' hL' => FramedLink.ext (hL'.trans hL.symm)⟩

/-- A subset is a framed link exactly when the framed link made from it by
`Skein.FramedLink.ofSet`, which is the empty link for the other subsets, has it as its set of
points. -/
theorem isFramedLink_iff_coe_ofSet {K : Set M} :
    IsFramedLink I K ↔ ((FramedLink.ofSet I K : FramedLink I M) : Set M) = K :=
  ⟨fun h => FramedLink.coe_ofSet (isFramedLink_iff_exists_bands.1 h), fun h => ⟨_, h⟩⟩

/-! ### Examples -/

/-- The empty set is a framed link, the one with no annulus. -/
theorem isFramedLink_empty : IsFramedLink I (∅ : Set M) :=
  ⟨∅, FramedLink.coe_empty⟩

end General

/-- The trivial knot with its vertical framing: every cylinder over the unit circle of the
thickened plane, between two heights `a < b`, is a framed link. -/
theorem isFramedLink_cylinder {a b : ℝ} (hab : a < b) :
    IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 ∈ Icc a b} :=
  exists_coe_eq_cylinder hab

/-- Any number `n ≥ 0` of annuli: the `n` cylinders over the unit circle of the thickened plane
around the heights `0, 3, …, 3 (n - 1)` form a framed link. -/
theorem isFramedLink_cylinderStack (n : ℕ) :
    IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ ∃ i : Fin n, |x.2 - 3 * (i : ℝ)| ≤ 1} :=
  ⟨cylinderStack n, coe_cylinderStack n⟩

/-- The trivial framed knot of `ℝ³` in two positions: the flat round annulus around the unit
circle of the plane `z = 0`, which lies on a disc bounded by one of its edges, and the cylinder
over that circle. -/
theorem isFramedLink_flatAnnulus_and_cylinder :
    IsFramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {p : EuclideanSpace ℝ (Fin 3) |
          p 2 = 0 ∧ 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 9 / 4} ∧
      IsFramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1 / 2} := by
  obtain ⟨K, K', hK, hK', -⟩ := exists_isotopic_annulus_cylinder
  exact ⟨⟨K, hK⟩, ⟨K', hK'⟩⟩

/-- The annulus with `k` full twists around the unit circle of `ℝ³` is a framed link, for every
integer `k`. -/
theorem isFramedLink_twistedAnnulus (k : ℤ) :
    IsFramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (twistedAnnulus k) :=
  exists_coe_eq_twistedAnnulus k

/-- The regular neighbourhood of a link diagram: for a link `K` of `ℝ³` over a plane diagram
`D`, the thin bands around `K` parallel to the plane of the diagram are framed links, for all
small widths. -/
theorem exists_isFramedLink_blackboardBand {n : ℕ} {D : Diagram.PlaneDiagram n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsFramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (blackboardBand K w) :=
  exists_coe_eq_band_of_planeDiagram h

/-- A diagram with a crossing: the thin bands parallel to the plane around the curl
`t ↦ (cos t, sin 2t, sin t)`, which lies over the figure eight, are framed links. -/
theorem exists_isFramedLink_blackboardBand_curl :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsFramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (blackboardBand Knot.curl w) :=
  exists_coe_eq_band_curl

/-- The sphere with three punctures, glued from two ideal triangles, is a Hausdorff space. -/
local instance : T2Space (Surface.IdealRealization Hyperbolic.Pleated.sphereSide) :=
  Hyperbolic.Pleated.sphereTriangulation.t2Space

/-- The annulus made of two ideal triangles is a Hausdorff space. -/
local instance : T2Space (Surface.IdealRealization Teichmuller.annulusSide) :=
  Teichmuller.annulusTriangulation.t2Space

/-- A peripheral loop with its vertical framing: the points of the thickened sphere with three
punctures that lie over the loop round a puncture, at the heights between `-1` and `1`, form a
framed link. -/
theorem isFramedLink_peripheralLoop :
    IsFramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (range Teichmuller.cuspLoop ×ˢ Icc (-1 : ℝ) 1) := by
  refine isFramedLink_iff_exists_bands.2 ⟨1, _, Teichmuller.isBandFamily_cuspLoop, ?_⟩
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => Teichmuller.cuspLoop) 0 one_pos,
    iUnion_const]
  norm_num

/-- In a thickened surface with boundary: the points over the core loop of the annulus made of
two ideal triangles, at the heights between `-1` and `1`, form a framed link. -/
theorem isFramedLink_annulusLoop :
    IsFramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (range Teichmuller.annulusLoop ×ˢ Icc (-1 : ℝ) 1) := by
  refine isFramedLink_iff_exists_bands.2 ⟨1, _, Teichmuller.isBandFamily_annulusLoop, ?_⟩
  rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => Teichmuller.annulusLoop) 0 one_pos,
    iUnion_const]
  norm_num

/-- The round annulus `1 ≤ ‖z‖ ≤ 2` is a framed link of the plane. -/
theorem isFramedLink_planeAnnulus : IsFramedLink 𝓘(ℝ, ℂ) {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  have hb : IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => PlanarAnnuli.annulusBand 0 1 2 :=
    PlanarAnnuli.isBandFamily_annuli (c := fun _ => 0) (ρ₁ := fun _ => 1) (ρ₂ := fun _ => 2)
      (fun _ => one_pos) (fun _ => one_lt_two) fun i j _ _ _ _ _ => Subsingleton.elim i j
  refine isFramedLink_iff_exists_bands.2 ⟨1, _, hb, ?_⟩
  have h := PlanarAnnuli.image_annulusBand 0 one_pos one_lt_two
  simp only [sub_zero] at h
  rw [← h]
  ext z
  simp only [bandSet, mem_ofPred_eq, mem_image, mem_prod, mem_univ, true_and, mem_Icc,
    Prod.exists, abs_le]
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨0, s, t, ht, rfl⟩
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨s, t, ht, rfl⟩

/-! ### What is not a framed link -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold J ∞ N]

/-- No single point is a framed link. -/
theorem not_isFramedLink_singleton (x : M) : ¬IsFramedLink I ({x} : Set M) := by
  rintro ⟨L, hL⟩
  exact coe_ne_singleton L x hL

/-! ### Properties -/

/-- A framed link is compact. -/
theorem isCompact_of_isFramedLink {K : Set M} (h : IsFramedLink I K) : IsCompact K := by
  obtain ⟨L, rfl⟩ := h
  exact isCompact_coe L

/-- A framed link lies in the interior of the manifold. -/
theorem subset_interior_of_isFramedLink {K : Set M} (h : IsFramedLink I K) :
    K ⊆ I.interior M := by
  obtain ⟨L, rfl⟩ := h
  exact fun x hx => isInteriorPoint_of_mem L hx

/-- A subset through a boundary point of the manifold is not a framed link. -/
theorem not_isFramedLink_of_isBoundaryPoint {K : Set M} {x : M} (hx : x ∈ K)
    (hb : I.IsBoundaryPoint x) : ¬IsFramedLink I K := fun h =>
  (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 hb (subset_interior_of_isFramedLink h hx)

/-- A framed link of a Hausdorff manifold is homeomorphic to a disjoint union of finitely many
annuli `Circle × [-1, 1]`. -/
theorem exists_homeomorph_annuli_of_isFramedLink {K : Set M}
    (h : IsFramedLink I K) : ∃ n : ℕ, Nonempty (K ≃ₜ Fin n × Circle × Icc (-1 : ℝ) 1) := by
  obtain ⟨L, rfl⟩ := h
  exact exists_homeomorph_annuli L

/-- The annuli of a framed link are embedded: a framed link of the Hausdorff manifold `M` is the
image of a closed topological embedding of a disjoint union of finitely many annuli
`Circle × [-1, 1]`. -/
theorem exists_isClosedEmbedding_annuli_of_isFramedLink {K : Set M} (h : IsFramedLink I K) :
    ∃ (n : ℕ) (f : Fin n × Circle × Icc (-1 : ℝ) 1 → M),
      Topology.IsClosedEmbedding f ∧ range f = K := by
  obtain ⟨n, ⟨e⟩⟩ := exists_homeomorph_annuli_of_isFramedLink h
  refine ⟨n, Subtype.val ∘ e.symm, ?_, ?_⟩
  · exact (isCompact_of_isFramedLink h).isClosed.isClosedEmbedding_subtypeVal.comp
      e.symm.isClosedEmbedding
  · rw [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]

omit [IsManifold I ∞ M] in
/-- The number of annuli is determined by the subset: a framed link of a Hausdorff manifold
swept out by `n` bands has `n` connected components. -/
theorem card_connectedComponents_bandSet {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) : Nat.card (ConnectedComponents (bandSet b)) = n :=
  hb.card_connectedComponents

omit [T2Space M] [IsManifold I ∞ M] in
/-- Framed links are unoriented: running all the bands of a family backwards gives a family of
bands again, and it sweeps out the same subset, so the same framed link. -/
theorem isBandFamily_reverse {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsBandFamily I (fun i p => b i (-p.1, p.2)) ∧
      bandSet (fun i p => b i (-p.1, p.2)) = bandSet b := by
  have h1 := hb.mulSign (ε := fun _ => -1) fun _ => Or.inr rfl
  have h2 := bandSet_mulSign b (ε := fun _ => -1) fun _ => Or.inr rfl
  simp only [neg_one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- The union of two disjoint framed links is a framed link. -/
theorem isFramedLink_union {K K' : Set M} (h : IsFramedLink I K) (h' : IsFramedLink I K')
    (hd : Disjoint K K') : IsFramedLink I (K ∪ K') := by
  obtain ⟨n, b, hb, rfl⟩ := isFramedLink_iff_exists_bands.1 h
  obtain ⟨n', b', hb', rfl⟩ := isFramedLink_iff_exists_bands.1 h'
  exact isFramedLink_iff_exists_bands.2
    ⟨n + n', Fin.append b b', hb.append hb' hd, (bandSet_append b b').symm⟩

/-- The image of a framed link under a smooth map that is injective on it, has injective
differential at its points and sends them to interior points is a framed link. -/
theorem isFramedLink_image {K : Set M} (h : IsFramedLink I K) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : InjOn f K)
    (hd : ∀ x ∈ K, Function.Injective (mfderiv I J f x))
    (hint : ∀ x ∈ K, J.IsInteriorPoint (f x)) : IsFramedLink J (f '' K) := by
  obtain ⟨L, rfl⟩ := h
  exact isFramedLink_iff_exists_bands.2 (L.exists_bands_image hf hinj hd hint)

end General

/-! ### More sets that are not framed links -/

/-- The whole thickened plane is not a framed link. -/
theorem not_isFramedLink_univ :
    ¬IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (univ : Set ((ℝ × ℝ) × ℝ)) := by
  rintro ⟨L, hL⟩
  exact coe_ne_univ L hL

/-- The unit circle at the height `0` of the thickened plane is not a framed link: a knot
without a band around it is not one. -/
theorem not_isFramedLink_unitCircle :
    ¬IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ x.2 = 0} := by
  rintro ⟨L, hL⟩
  exact coe_ne_unitCircle L hL

/-- The cylinder of unbounded height over the unit circle is not a framed link. -/
theorem not_isFramedLink_unboundedCylinder :
    ¬IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1} := by
  rintro ⟨L, hL⟩
  exact coe_ne_unboundedCylinder L hL

/-- The open cylinder over the unit circle, at the heights strictly between `-1` and `1`, is not
a framed link: the annuli of a framed link are closed annuli. -/
theorem not_isFramedLink_openCylinder :
    ¬IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ |x.2| < 1} := by
  intro h
  have h2 := (isCompact_of_isFramedLink h).image continuous_snd
  have h3 : Prod.snd '' {x : (ℝ × ℝ) × ℝ | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ |x.2| < 1} =
      Ioo (-1 : ℝ) 1 := by
    ext z
    simp only [mem_image, mem_ofPred_eq, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hz
      exact ⟨((1, 0), z), ⟨by norm_num, hz⟩, rfl⟩
  rw [h3] at h2
  have h4 : (1 : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  rw [h2.isClosed.closure_eq] at h4
  exact lt_irrefl _ h4.2

/-- The flat strip `ℝ × [-1, 1]` at the height `0` of the thickened plane is not a framed link:
an annulus of a framed link is a copy of a circle times an interval, not of a line times an
interval. -/
theorem not_isFramedLink_strip :
    ¬IsFramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      {x : (ℝ × ℝ) × ℝ | |x.1.2| ≤ 1 ∧ x.2 = 0} := by
  intro h
  have h2 := (isCompact_of_isFramedLink h).image
    (continuous_fst.fst : Continuous fun x : (ℝ × ℝ) × ℝ => x.1.1)
  have h3 : (fun x : (ℝ × ℝ) × ℝ => x.1.1) '' {x : (ℝ × ℝ) × ℝ | |x.1.2| ≤ 1 ∧ x.2 = 0} =
      univ := by
    ext z
    simp only [mem_image, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨((z, 0), 0), ⟨by norm_num, rfl⟩, rfl⟩
  rw [h3] at h2
  exact (not_compactSpace_iff.2 inferInstance) (isCompact_univ_iff.1 h2)

/-- On the real line the empty set is the only framed link: no annulus is immersed in a
line. -/
theorem isFramedLink_real_iff (K : Set ℝ) : IsFramedLink 𝓘(ℝ, ℝ) K ↔ K = ∅ := by
  constructor
  · rintro ⟨L, rfl⟩
    rw [eq_empty_of_real L, FramedLink.coe_empty]
  · rintro rfl
    exact isFramedLink_empty

/-- A framed link lies in the interior, in a three-manifold with boundary.  In the thickened
plane `ℂ × [0, 1]` the flat round annulus `1 ≤ ‖z‖ ≤ 2` at the level `h` is a framed link
exactly when `0 < h < 1`: at the levels `0` and `1` it is an embedded annulus inside the
boundary. -/
theorem isFramedLink_levelAnnulus_iff (h : Icc (0 : ℝ) 1) :
    IsFramedLink (𝓘(ℝ, ℂ).prod (𝓡∂ 1))
        ({z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ×ˢ ({h} : Set (Icc (0 : ℝ) 1))) ↔
      0 < (h : ℝ) ∧ (h : ℝ) < 1 := by
  constructor
  · intro hK
    have hmem : ((1 : ℂ), h) ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ×ˢ ({h} : Set (Icc (0 : ℝ) 1)) := by
      simp
    have hint := subset_interior_of_isFramedLink hK hmem
    rw [ModelWithCorners.interior_prod] at hint
    have h2 : h ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) := hint.2
    rw [← ModelWithCorners.compl_boundary, boundary_Icc] at h2
    have hne0 : h ≠ ⊥ := fun e => h2 (by simp [e])
    have hne1 : h ≠ ⊤ := fun e => h2 (by simp [e])
    exact ⟨lt_of_le_of_ne h.2.1 fun e => hne0 (Subtype.ext e.symm),
      lt_of_le_of_ne h.2.2 fun e => hne1 (Subtype.ext e)⟩
  · intro hh
    have hf : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (𝓡∂ 1)) ∞ fun z : ℂ => (z, h) :=
      contMDiff_id.prodMk contMDiff_const
    have key := isFramedLink_image isFramedLink_planeAnnulus hf
      (fun z _ w _ e => (Prod.ext_iff.1 e).1)
      (fun z _ => injective_mfderiv_of_leftInverse (g := Prod.fst)
        (hf.mdifferentiableAt (by simp))
        ((contMDiff_fst (n := ∞)).mdifferentiableAt (by simp)) fun _ => rfl)
      (fun z _ => by
        have : (z, h) ∈ (𝓘(ℝ, ℂ).prod (𝓡∂ 1)).interior (ℂ × Icc (0 : ℝ) 1) := by
          rw [ModelWithCorners.interior_prod]
          exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior hh⟩
        exact this)
    have himage : (fun z : ℂ => (z, h)) '' {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} =
        {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ×ˢ ({h} : Set (Icc (0 : ℝ) 1)) := by
      ext ⟨z, w⟩
      simp only [mem_image, mem_ofPred_eq, Prod.mk.injEq, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨z', hz', rfl, rfl⟩
        exact ⟨hz', rfl⟩
      · rintro ⟨hz, rfl⟩
        exact ⟨z, hz, rfl, rfl⟩
    rwa [himage] at key

end IsFramedLinkSanity

end Skein
