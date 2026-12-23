import Canon.Lemmas.MarkedSurface.HalfPlaneArcEnds
import Canon.Skein.ArcEnd
import Canon.Skein.MulticurveStrand.Sanity

/-!
# Tests for `Skein.MulticurveStrand.IsArcEnd`

* Properties: an end is a strand of the arc near the image of an end point, it contains that
  end point and it is the connected component of the end point in the part of the arc over the
  disc, so there is at most one end for a labelling, a label and a disc. The image of the end
  point is a marked point. Every arc has an end with each label, for a small disc; a smaller
  disc gives a shorter end; ends cut out by disjoint discs are disjoint; exchanging the labels
  of the two end points exchanges the two ends.
  When both end points go to the same marked point, no set of parameters is both ends. Every
  strand of the arc near a marked point is one of its ends.
* The half circle from `south` to `north` in the closed half-plane, with its end point `0`
  labelled `0`: for the half-discs of radius `1` about `south` and about `north` its two ends
  are its first third and its last third; the half-disc of radius `3` about `south` cuts out the
  whole half circle as the end with the label `0`.
* The tangent arc, the circle of radius one about `(1, 0)` run once from `origin` back to
  `origin`: for the half-disc of radius `1` about `origin` it has two strands near `origin`; the
  first sixth is its end with the label `0` and no other set is, the last sixth is its end with
  the label `1` and no other set is, and these two ends are all its strands near `origin`.
* Non-examples: the first third of the half circle is not its end with the label `1`; its
  middle third is not an end for any label and any disc; when `north` is not marked the half
  circle has no end.
-/

namespace Skein.ArcEndSanity

open Manifold Set Skein.MulticurveStrand
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [T2Space F] [IsManifold I ∞ F] {M : Set F} {E' H' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {C : Type*}
  [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [ChartedSpace H' C]
  [IsManifold J ∞ C] {x : C → F} {e : Fin 2 ≃ J.boundary C} {i : Fin 2} {D : Set F} {K : Set C}

/-- An end of an arc is a strand of the arc near the image of the end point with its label. -/
theorem isStrand_of_isArcEnd (h : IsArcEnd I M J x e i D K) :
    IsStrand I M (fun _ : Unit => J) (fun _ : Unit => x) (x (e i)) D () K :=
  h.2

/-- The end with the label `i` contains the end point with the label `i`. -/
theorem mem_of_isArcEnd (h : IsArcEnd I M J x e i D K) : (e i : C) ∈ K :=
  h.1

/-- The image of the end point of an end is a marked point. -/
theorem image_mem_of_isArcEnd (h : IsArcEnd I M J x e i D K) : x (e i) ∈ M :=
  (h.2.2.1 ()).2.2.2.1 (e i) (e i).2

/-- **The end is the component of the end point.** The end with the label `i` is the connected
component of the end point with that label in the part of the arc over the disc. -/
theorem eq_connectedComponentIn_of_isArcEnd (h : IsArcEnd I M J x e i D K) :
    K = connectedComponentIn (x ⁻¹' D) (e i) := by
  obtain ⟨hmem, -, -, -, -, c, -, rfl⟩ := h
  exact connectedComponentIn_eq hmem

/-- **Uniqueness.** For a labelling, a label and a disc an arc has at most one end. -/
theorem eq_of_isArcEnd (h : IsArcEnd I M J x e i D K) {K' : Set C}
    (h' : IsArcEnd I M J x e i D K') : K = K' :=
  (eq_connectedComponentIn_of_isArcEnd h).trans (eq_connectedComponentIn_of_isArcEnd h').symm

/-- **Existence.** Every arc in a surface has an end with each label: for some small disc about
the image of the end point, the component of the end point in the part of the arc over it. -/
theorem exists_isArcEnd (hE : Module.finrank ℝ E = 2) (hx : IsCurve I M J x)
    (e : Fin 2 ≃ J.boundary C) (i : Fin 2) : ∃ D K, IsArcEnd I M J x e i D K := by
  obtain ⟨D, hD⟩ := MulticurveStrandSanity.exists_forall_isStrand (J := fun _ : Unit => J)
    (x := fun _ : Unit => x) hE (fun _ => hx) (x (e i))
  have hS := hD () (e i) rfl
  have hmem : x (e i) ∈ D := MulticurveStrandSanity.mem_of_isCoordinateDisc hS.2.2.1
  exact ⟨D, _, mem_connectedComponentIn hmem, hS⟩

/-- **The labelling is arbitrary.** Exchanging the labels of the two end points exchanges the
labels of the two ends. -/
theorem isArcEnd_swap :
    IsArcEnd I M J x ((Equiv.swap 0 1).trans e) i D K ↔
      IsArcEnd I M J x e (Equiv.swap 0 1 i) D K :=
  Iff.rfl

/-- **Two ends at one marked point.** When both end points of an arc go to the same marked
point, its end with the label `0` and its end with the label `1` are different sets of
parameters, whatever the discs. -/
theorem ne_of_isArcEnd_of_eq (h0 : IsArcEnd I M J x e 0 D K) {D' : Set F} {K' : Set C}
    (h1 : IsArcEnd I M J x e 1 D' K') (hx : x (e 0) = x (e 1)) : K ≠ K' := by
  rintro rfl
  obtain ⟨hmem, -, -, -, hsmall, c, -, rfl⟩ := h0
  have hc : connectedComponentIn (x ⁻¹' D) c = connectedComponentIn (x ⁻¹' D) (e 0) :=
    connectedComponentIn_eq hmem
  have h01 : (e 1 : C) = e 0 := hsmall () (e 0) rfl (e 1) (hc ▸ h1.1) hx.symm
  exact absurd (e.injective (Subtype.ext h01)) (by decide)

/-- **A smaller disc gives a shorter end.** A closed coordinate disc about the image of the end
point inside the disc of an end cuts out exactly one end with the same label, and that end lies
in the given one. -/
theorem existsUnique_isArcEnd_of_subset (h : IsArcEnd I M J x e i D K) {D' : Set F}
    (hD' : IsCoordinateDisc I (x (e i)) D') (hsub : D' ⊆ D) :
    ∃! K', IsArcEnd I M J x e i D' K' ∧ K' ⊆ K := by
  obtain ⟨K', ⟨hK', hK'K⟩, huniq⟩ :=
    MulticurveStrandSanity.existsUnique_isStrand_of_subset h.2 hD' hsub
  have hmem : (e i : C) ∈ K' := by
    obtain ⟨-, -, -, -, c, hc, rfl⟩ := hK'
    have hcK : c ∈ K := hK'K (mem_connectedComponentIn
      (by rw [mem_preimage, hc]; exact MulticurveStrandSanity.mem_of_isCoordinateDisc hD'))
    rw [eq_connectedComponentIn_of_isArcEnd h] at hcK
    rw [h.2.2.2.2.1 () (e i) rfl c hcK hc]
    exact mem_connectedComponentIn
      (by rw [mem_preimage]; exact MulticurveStrandSanity.mem_of_isCoordinateDisc hD')
  exact ⟨K', ⟨⟨hmem, hK'⟩, hK'K⟩, fun K'' hK'' => huniq K'' ⟨hK''.1.2, hK''.2⟩⟩

/-- **Ends cut out by disjoint discs are disjoint**: in particular the two ends of an arc whose
end points go to different marked points, for small discs about these. -/
theorem disjoint_of_isArcEnd_of_disjoint (h : IsArcEnd I M J x e i D K) {j : Fin 2}
    {D' : Set F} {K' : Set C} (h' : IsArcEnd I M J x e j D' K') (hD : Disjoint D D') :
    Disjoint K K' := by
  obtain ⟨-, -, -, -, -, c, -, rfl⟩ := h
  obtain ⟨-, -, -, -, -, c', -, rfl⟩ := h'
  exact (hD.preimage x).mono (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

/-- **The ends are the strands near marked points.** Every strand of an arc near a marked point
is an end of the arc, for one of the two labels: the arc passes through a marked point at its
end points only. -/
theorem exists_isArcEnd_of_isStrand {p : F}
    (h : IsStrand I M (fun _ : Unit => J) (fun _ : Unit => x) p D () K) (hp : p ∈ M)
    (e : Fin 2 ≃ J.boundary C) : ∃ i, IsArcEnd I M J x e i D K := by
  obtain ⟨c, hc', hK'⟩ := h.2.2.2.2
  have hc : x c = p := hc'
  have hK : K = connectedComponentIn (x ⁻¹' D) c := hK'
  have hcb : c ∈ J.boundary C := by
    by_contra hcb
    have hci : c ∈ J.interior C := by
      have hu := ModelWithCorners.interior_union_boundary_eq_univ (I := J) (M := C)
      have hcu : c ∈ J.interior C ∪ J.boundary C := hu ▸ mem_univ c
      exact hcu.resolve_right hcb
    have hcM : x c ∈ M := hc ▸ hp
    exact (h.2.1 ()).2.2.2.2 c hci hcM
  refine ⟨e.symm ⟨c, hcb⟩, ?_⟩
  have hec : (e (e.symm ⟨c, hcb⟩) : C) = c := by rw [Equiv.apply_symm_apply]
  unfold IsArcEnd
  rw [hec, hc]
  refine ⟨?_, h⟩
  rw [hK]
  exact mem_connectedComponentIn
    (by rw [mem_preimage, hc]; exact MulticurveStrandSanity.mem_of_isCoordinateDisc h.2.2.1)

end General

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Example: the first end of the half circle.** In the closed half-plane with the marked
points `south` and `north`, for the half-disc of radius `1` about `south`, the end with the
label `0` of the half circle from `south` to `north` is its first third. -/
theorem isArcEnd_semicircle_zero :
    IsArcEnd (𝓡∂ 2) {south, north} (𝓡∂ 1) semicircle iccEnds 0
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 1}
      {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 3} := by
  unfold IsArcEnd
  rw [iccEnds_zero, semicircle_bot]
  refine ⟨?_, MulticurveStrandSanity.isStrand_semicircle_south_third⟩
  change ((⊥ : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 3
  rw [Icc.coe_bot]
  norm_num

/-- **Example: a disc which holds the whole arc.** The half-disc of radius `3` about `south`
holds the half circle and is small as for strands, since the half circle passes through `south`
only once; it cuts out the whole half circle as its end with the label `0`. The ends of the
source are the shorter ones which smaller discs cut out inside it, see
`existsUnique_isArcEnd_of_subset`. -/
theorem isArcEnd_semicircle_zero_three :
    IsArcEnd (𝓡∂ 2) {south, north} (𝓡∂ 1) semicircle iccEnds 0
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 3} univ := by
  unfold IsArcEnd
  rw [iccEnds_zero, semicircle_bot]
  exact ⟨mem_univ _, MulticurveStrandSanity.isStrand_semicircle_south⟩

/-- **Example: the second end of the half circle.** For the half-disc of radius `1` about
`north`, the end with the label `1` of the half circle from `south` to `north` is its last
third. -/
theorem isArcEnd_semicircle_one :
    IsArcEnd (𝓡∂ 2) {south, north} (𝓡∂ 1) semicircle iccEnds 1
      {q : EuclideanHalfSpace 2 | dist q.val north.val ≤ 1}
      {t : Icc (0 : ℝ) 1 | 2 / 3 ≤ (t : ℝ)} := by
  have htop : (⊤ : Icc (0 : ℝ) 1) ∈ {t : Icc (0 : ℝ) 1 | 2 / 3 ≤ (t : ℝ)} := by
    change 2 / 3 ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ)
    rw [Icc.coe_top]
    norm_num
  unfold IsArcEnd
  rw [iccEnds_one, semicircle_top]
  refine ⟨htop, by simp, fun _ => MulticurveStrandSanity.isCurve_semicircle,
    isCoordinateDisc_dist_le north one_pos,
    fun _ c hc c' _ hc' => injective_semicircle (hc'.trans hc.symm), ⊤, semicircle_top, ?_⟩
  rw [preimage_semicircle_north_one]
  exact (isPreconnected_setOf_two_thirds_le.connectedComponentIn htop).symm

/-- **Non-example: the wrong label.** The first third of the half circle, its end with the
label `0`, is not its end with the label `1`. -/
theorem not_isArcEnd_semicircle_one_first_third :
    ¬ IsArcEnd (𝓡∂ 2) {south, north} (𝓡∂ 1) semicircle iccEnds 1
      {q : EuclideanHalfSpace 2 | dist q.val south.val ≤ 1}
      {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 3} := fun h => by
  have h1 : ((iccEnds 1 : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 3 := h.1
  rw [iccEnds_one, Icc.coe_top] at h1
  norm_num at h1

/-- **Non-example: a piece in the middle.** The middle third of the half circle contains no end
point of the interval, and it is not an end of the half circle, for any label and any disc. -/
theorem not_isArcEnd_semicircle_middle (i : Fin 2) (D : Set (EuclideanHalfSpace 2)) :
    ¬ IsArcEnd (𝓡∂ 2) {south, north} (𝓡∂ 1) semicircle iccEnds i D
      {t : Icc (0 : ℝ) 1 | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 / 3} := fun h => by
  have h1 : 1 / 3 ≤ ((iccEnds i : Icc (0 : ℝ) 1) : ℝ) ∧
      ((iccEnds i : Icc (0 : ℝ) 1) : ℝ) ≤ 2 / 3 := h.1
  fin_cases i
  · have h2 := h1.1
    change 1 / 3 ≤ ((iccEnds 0 : Icc (0 : ℝ) 1) : ℝ) at h2
    rw [iccEnds_zero, Icc.coe_bot] at h2
    norm_num at h2
  · have h2 := h1.2
    change ((iccEnds 1 : Icc (0 : ℝ) 1) : ℝ) ≤ 2 / 3 at h2
    rw [iccEnds_one, Icc.coe_top] at h2
    norm_num at h2

/-- **Non-example: an end point which is not marked.** When `south` is the only marked point,
the half circle from `south` to `north` is not an arc of the marked surface and has no end. -/
theorem not_isArcEnd_semicircle_of_unmarked (i : Fin 2) (D : Set (EuclideanHalfSpace 2))
    (K : Set (Icc (0 : ℝ) 1)) :
    ¬ IsArcEnd (𝓡∂ 2) {south} (𝓡∂ 1) semicircle iccEnds i D K := fun h =>
  MulticurveStrandSanity.not_isStrand_semicircle_of_unmarked D K
    (by
      have h2 := h.2
      obtain ⟨hE, hX, -, -, -⟩ := h2
      have h1 : semicircle ⊤ ∈ ({south} : Set (EuclideanHalfSpace 2)) :=
        (hX ()).2.2.2.1 ⊤ top_mem_boundary_Icc
      rw [semicircle_top] at h1
      exact absurd (mem_singleton_iff.1 h1).symm south_ne_north)

/-- **Example: an arc from a marked point to itself, first end.** The tangent arc runs from
`origin` back to `origin`. For the half-disc of radius `1` about `origin` its end with the label
`0` is its first sixth, and no other set: its last sixth, the other strand near `origin`, is not
that end. -/
theorem isArcEnd_tangentArc_zero_iff (K : Set (Icc (0 : ℝ) 1)) :
    IsArcEnd (𝓡∂ 2) {origin} (𝓡∂ 1) tangentArc iccEnds 0
      {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} K ↔
      K = {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 6} := by
  constructor
  · intro h
    have hK := eq_connectedComponentIn_of_isArcEnd h
    rw [iccEnds_zero, preimage_tangentArc_origin_one, connectedComponentIn_sixths_bot] at hK
    exact hK
  · rintro rfl
    unfold IsArcEnd
    rw [iccEnds_zero, tangentArc_bot]
    refine ⟨?_, isStrand_tangentArc_bot⟩
    change ((⊥ : Icc (0 : ℝ) 1) : ℝ) ≤ 1 / 6
    rw [Icc.coe_bot]
    norm_num

/-- **Example: an arc from a marked point to itself, second end.** For the half-disc of radius
`1` about `origin` the end with the label `1` of the tangent arc is its last sixth, and no other
set. -/
theorem isArcEnd_tangentArc_one_iff (K : Set (Icc (0 : ℝ) 1)) :
    IsArcEnd (𝓡∂ 2) {origin} (𝓡∂ 1) tangentArc iccEnds 1
      {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} K ↔
      K = {t : Icc (0 : ℝ) 1 | 5 / 6 ≤ (t : ℝ)} := by
  constructor
  · intro h
    have hK := eq_connectedComponentIn_of_isArcEnd h
    rw [iccEnds_one, preimage_tangentArc_origin_one, connectedComponentIn_sixths_top] at hK
    exact hK
  · rintro rfl
    unfold IsArcEnd
    rw [iccEnds_one, tangentArc_top]
    refine ⟨?_, isStrand_tangentArc_top⟩
    change 5 / 6 ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ)
    rw [Icc.coe_top]
    norm_num

/-- **Example: the two strands at the marked point are the two ends.** For the half-disc of
radius `1` about `origin`, the strands of the tangent arc near `origin` are exactly its end with
the label `0` and its end with the label `1`. -/
theorem isStrand_tangentArc_iff (K : Set (Icc (0 : ℝ) 1)) :
    IsStrand (𝓡∂ 2) {origin} (fun _ : Unit => 𝓡∂ 1) (fun _ : Unit => tangentArc) origin
      {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} () K ↔
      IsArcEnd (𝓡∂ 2) {origin} (𝓡∂ 1) tangentArc iccEnds 0
        {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} K ∨
      IsArcEnd (𝓡∂ 2) {origin} (𝓡∂ 1) tangentArc iccEnds 1
        {q : EuclideanHalfSpace 2 | dist q.val origin.val ≤ 1} K := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_isArcEnd_of_isStrand h (mem_singleton origin) iccEnds
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · have hs := isStrand_of_isArcEnd h
      rwa [iccEnds_zero, tangentArc_bot] at hs
    · have hs := isStrand_of_isArcEnd h
      rwa [iccEnds_one, tangentArc_top] at hs

end HalfPlane

end Skein.ArcEndSanity
