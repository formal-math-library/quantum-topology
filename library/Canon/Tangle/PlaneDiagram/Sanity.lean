import Canon.Tangle.PlaneDiagram
import Canon.Tangle.Diagram.Sanity

/-!
# Tests for the plane diagram of a tangle

* The image of a plane diagram lies in the rectangle `[0, w] × [0, h]` of the `(x, z)`-plane.
* The crossing data lie over the crossings: a point of the plane carries a triple exactly when it
  is a crossing, and then exactly one up to the choice of the tangent vectors, any non-zero
  multiples being allowed; the two vectors of a triple are linearly independent, and the triple
  with the two vectors exchanged is not among the crossing data.
* The plane diagram depends only on the image of the tangle in its box: it does not change when
  components are reversed or reparametrised.
* Examples: vertical strands, with empty crossing data; the elementary crossings `X₊` and `X₋`,
  whose crossing data are computed, and which have the same image and different crossing data;
  the strand with a curl and the straight strand, isotopic tangles with different plane diagrams.
* Isotopic plane diagrams in the sense of `TangleB.DiagramIsotopic` are joined by the plane
  diagrams of a smooth family of tangles in generic position.
* Tangles with a cusp, a tangency or a triple point have no plane diagram.
-/

namespace TangleB

open Set

variable {a c : ℕ} {T T' : TangleB a c}

/-! ### The image -/

/-- The image of a plane diagram lies in the rectangle `[0, w] × [0, h]` of the `(x, z)`-plane,
the projection of the box of the tangle. -/
theorem planeDiagram_fst_subset (hT : T.HasGenericProjection) :
    (T.planeDiagram hT).1 ⊆ Icc 0 T.width ×ˢ Icc 0 T.height := by
  rintro x ⟨p, hp, rfl⟩
  rcases T.mem_openBox_or_eq_endPoint hp with ⟨h1, h2, -, -, h3, h4⟩ | ⟨e, rfl⟩
  · exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  · obtain ⟨h1, h2, -, h3⟩ := T.endPoint_mem_endLines e
    refine ⟨⟨h1.le, h2.le⟩, ?_⟩
    rcases h3 with h3 | h3
    · exact ⟨h3.ge, h3.le.trans T.height_pos.le⟩
    · exact ⟨h3 ▸ T.height_pos.le, h3.le⟩

/-- The image of a plane diagram contains the projections of the end points of the arcs. -/
theorem proj_endPoint_mem_planeDiagram (hT : T.HasGenericProjection) (e : Fin a × Bool) :
    proj (T.endPoint e) ∈ (T.planeDiagram hT).1 := by
  refine ⟨_, Or.inl (mem_iUnion.2 ⟨e.1, _, ?_, rfl⟩), rfl⟩
  split_ifs
  · exact right_mem_Icc.2 zero_le_one
  · exact left_mem_Icc.2 zero_le_one

/-! ### The crossing data -/

/-- The crossing data lie over the crossings: a point of the plane is a crossing of the tangle
exactly when the crossing data contain a triple at that point. -/
theorem mem_crossings_iff_exists_mem_planeDiagram (hT : T.HasGenericProjection) {x : ℝ × ℝ} :
    x ∈ T.crossings ↔ ∃ v v' : ℝ × ℝ, (x, v, v') ∈ (T.planeDiagram hT).2 := by
  constructor
  · intro hx
    obtain ⟨j, hj, j', hj', hjx, hfront, -, -⟩ := hT.exists_pair_of_mem_crossings hx
    exact ⟨proj j.2, proj j'.2, j, hj, j', hj', hfront, hjx.symm,
      ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
  · rintro ⟨v, v', j, hj, j', hj', hfront, hx, -, -⟩
    refine ⟨j.1, fst_mem_carrier_of_mem_jets hj, j'.1, fst_mem_carrier_of_mem_jets hj', ?_,
      hx.symm, hfront.1 ▸ hx.symm⟩
    intro e
    exact lt_irrefl _ (e ▸ hfront.2)

/-- **One record for each crossing.**  Two triples of the crossing data at the same point of the
plane differ only in the choice of the tangent vectors: the vectors of the second are non-zero
multiples of those of the first. -/
theorem exists_smul_of_mem_planeDiagram (hT : T.HasGenericProjection) {x v v' w w' : ℝ × ℝ}
    (h : (x, v, v') ∈ (T.planeDiagram hT).2) (h' : (x, w, w') ∈ (T.planeDiagram hT).2) :
    (∃ r : ℝ, r ≠ 0 ∧ w = r • v) ∧ ∃ r : ℝ, r ≠ 0 ∧ w' = r • v' := by
  obtain ⟨j, hj, j', hj', hf, hx, ⟨r, hr, hv⟩, ⟨r', hr', hv'⟩⟩ := h
  obtain ⟨i, hi, i', hi', hg, hy, ⟨s, hs, hw⟩, ⟨s', hs', hw'⟩⟩ := h'
  have hx' : proj j.1 = proj i.1 := hx.symm.trans hy
  -- the four points lie over one point of the plane, so there are two of them
  have hne : j.1 ≠ j'.1 := fun e => lt_irrefl _ (e ▸ hf.2)
  have hne' : i.1 ≠ i'.1 := fun e => lt_irrefl _ (e ▸ hg.2)
  have key : ∀ p ∈ T.carrier, proj p = proj j.1 → p = j.1 ∨ p = j'.1 := by
    intro p hp hpx
    rcases hT.2.2 p hp j.1 (fst_mem_carrier_of_mem_jets hj) j'.1 (fst_mem_carrier_of_mem_jets hj')
      hpx hf.1 with e | e | e
    · exact Or.inl e
    · exact absurd e hne
    · exact Or.inr e
  have e1 : i.1 = j.1 := by
    rcases key i.1 (fst_mem_carrier_of_mem_jets hi) hx'.symm with e | e
    · exact e
    · rcases key i'.1 (fst_mem_carrier_of_mem_jets hi') (hg.1.symm.trans hx'.symm) with e' | e'
      · have h1 := hg.2
        have h2 := hf.2
        rw [e, e'] at h1
        exact absurd h1 (not_lt.2 h2.le)
      · exact absurd (e.trans e'.symm) hne'
  have e2 : i'.1 = j'.1 := by
    rcases key i'.1 (fst_mem_carrier_of_mem_jets hi') (hg.1.symm.trans hx'.symm) with e | e
    · exact absurd (e1.trans e.symm) hne'
    · exact e
  have d1 : i.2 = j.2 := snd_eq_of_mem_jets hi hj e1
  have d2 : i'.2 = j'.2 := snd_eq_of_mem_jets hi' hj' e2
  refine ⟨⟨s * r⁻¹, mul_ne_zero hs (inv_ne_zero hr), ?_⟩,
    ⟨s' * r'⁻¹, mul_ne_zero hs' (inv_ne_zero hr'), ?_⟩⟩
  · rw [show w = s • proj i.2 from hw, show v = r • proj j.2 from hv, d1, smul_smul, mul_assoc,
      inv_mul_cancel₀ hr, mul_one]
  · rw [show w' = s' • proj i'.2 from hw', show v' = r' • proj j'.2 from hv', d2, smul_smul,
      mul_assoc, inv_mul_cancel₀ hr', mul_one]

/-- The two tangent vectors of a triple of the crossing data are linearly independent: the two
branches of the image through a double point have different tangent lines, by which the crossing
data tell them apart. -/
theorem det2_ne_zero_of_mem_planeDiagram (hT : T.HasGenericProjection) {x v v' : ℝ × ℝ}
    (h : (x, v, v') ∈ (T.planeDiagram hT).2) : det2 v v' ≠ 0 := by
  obtain ⟨j, hj, j', hj', hf, -, ⟨r, hr, hv⟩, ⟨r', hr', hv'⟩⟩ := h
  have hne : j.1 ≠ j'.1 := fun e => lt_irrefl _ (e ▸ hf.2)
  have hd := hT.2.1 j hj j' hj' hne hf.1
  have e : det2 v v' = r * r' * det2 (proj j.2) (proj j'.2) := by
    rw [show v = r • proj j.2 from hv, show v' = r' • proj j'.2 from hv']
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero hr hr') hd

/-- **The order of the two points matters.**  If a triple belongs to the crossing data, the triple
with the two tangent vectors exchanged does not: the crossing data tell which of the two points
over a double point has the smaller `y`-coordinate. -/
theorem swap_notMem_planeDiagram (hT : T.HasGenericProjection) {x v v' : ℝ × ℝ}
    (h : (x, v, v') ∈ (T.planeDiagram hT).2) : (x, v', v) ∉ (T.planeDiagram hT).2 := by
  intro h'
  obtain ⟨⟨r, -, hr⟩, -⟩ := exists_smul_of_mem_planeDiagram hT h h'
  apply det2_ne_zero_of_mem_planeDiagram hT h
  rw [hr]
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The crossing data at a double point are all the pairs of non-zero tangent vectors of the two
branches: with a triple they contain its triples of non-zero multiples. -/
theorem smul_mem_planeDiagram (hT : T.HasGenericProjection) {x v v' : ℝ × ℝ}
    (h : (x, v, v') ∈ (T.planeDiagram hT).2) {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    (x, r • v, r' • v') ∈ (T.planeDiagram hT).2 := by
  obtain ⟨j, hj, j', hj', hf, hx, ⟨s, hs, hv⟩, ⟨s', hs', hv'⟩⟩ := h
  refine ⟨j, hj, j', hj', hf, hx, ⟨r * s, mul_ne_zero hr hs, ?_⟩,
    ⟨r' * s', mul_ne_zero hr' hs', ?_⟩⟩
  · change r • v = (r * s) • proj j.2
    rw [show v = s • proj j.2 from hv, smul_smul]
  · change r' • v' = (r' * s') • proj j'.2
    rw [show v' = s' • proj j'.2 from hv', smul_smul]

/-! ### The plane diagram depends only on the image of the tangle -/

/-- If the points of a tangle `T'` with their velocities are points of `T` with non-zero
multiples of the velocities there, the image and the crossing data of `T'` are contained in those
of `T`. -/
theorem planeDiagram_subset_of_jets (hT : T.HasGenericProjection) (hT' : T'.HasGenericProjection)
    (h : ∀ j' ∈ T'.jets, ∃ j ∈ T.jets, ∃ k : ℝ, k ≠ 0 ∧ j' = (j.1, k • j.2)) :
    (T'.planeDiagram hT').1 ⊆ (T.planeDiagram hT).1 ∧
      (T'.planeDiagram hT').2 ⊆ (T.planeDiagram hT).2 := by
  have hproj : ∀ (k : ℝ) (u : ℝ × ℝ × ℝ), proj (k • u) = k • proj u :=
    fun k u => rfl
  constructor
  · rintro x ⟨p, hp, rfl⟩
    rw [carrier_eq_image_jets] at hp
    obtain ⟨j', hj', rfl⟩ := hp
    obtain ⟨j, hj, k, -, rfl⟩ := h j' hj'
    exact ⟨j.1, fst_mem_carrier_of_mem_jets hj, rfl⟩
  · rintro d ⟨j₁', hj₁', j₂', hj₂', hf, hx, ⟨r, hr, hv⟩, ⟨r', hr', hv'⟩⟩
    obtain ⟨j₁, hj₁, k₁, hk₁, rfl⟩ := h j₁' hj₁'
    obtain ⟨j₂, hj₂, k₂, hk₂, rfl⟩ := h j₂' hj₂'
    refine ⟨j₁, hj₁, j₂, hj₂, hf, hx, ⟨r * k₁, mul_ne_zero hr hk₁, ?_⟩,
      ⟨r' * k₂, mul_ne_zero hr' hk₂, ?_⟩⟩
    · rw [hv, hproj, smul_smul]
    · rw [hv', hproj, smul_smul]

/-- The plane diagram does not depend on the directions of the components: reversing components
of a tangle does not change its plane diagram. -/
theorem planeDiagram_reverse (hT : T.HasGenericProjection) (s : Fin a → Bool)
    (r : Fin c → Bool) :
    (T.reverse s r).planeDiagram ((hasGenericProjection_reverse_iff T s r).2 hT) =
      T.planeDiagram hT := by
  have hT' := (hasGenericProjection_reverse_iff T s r).2 hT
  have h1 := planeDiagram_subset_of_jets hT hT'
    fun j' hj' => exists_jet_of_mem_jets_reverse T s r hj'
  have h2 := planeDiagram_subset_of_jets hT' hT fun j' hj' =>
    exists_jet_of_mem_jets_reverse (T.reverse s r) s r (by rwa [reverse_reverse])
  exact Prod.ext (Subset.antisymm h1.1 h2.1) (Subset.antisymm h1.2 h2.2)

/-- The plane diagram does not depend on the parametrisation: a change of parametrisation that
keeps the directions does not change it. -/
theorem IsReparam.planeDiagram_eq (h : T.IsReparam T') (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) : T.planeDiagram hT = T'.planeDiagram hT' := by
  have ho := h.orientedCarrier_eq
  have h1 := planeDiagram_subset_of_jets hT' hT fun j' hj' => by
    obtain ⟨j, hj, k, hk, e⟩ := exists_jet_of_orientedCarrier_eq ho hj'
    exact ⟨j, hj, k, hk.ne', e⟩
  have h2 := planeDiagram_subset_of_jets hT hT' fun j' hj' => by
    obtain ⟨j, hj, k, hk, e⟩ := exists_jet_of_orientedCarrier_eq ho.symm hj'
    exact ⟨j, hj, k, hk.ne', e⟩
  exact Prod.ext (Subset.antisymm h1.1 h2.1) (Subset.antisymm h1.2 h2.2)

/-- **The plane diagram is a notion about the image of the tangle.**  Two tangles in generic
position with the same image in the same box have the same plane diagram, whatever their
parametrisations, the directions and the numbering of their components. -/
theorem planeDiagram_eq_of_carrier_eq (hT : T.HasGenericProjection)
    (hT' : T'.HasGenericProjection) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hc : T.carrier = T'.carrier) : T.planeDiagram hT = T'.planeDiagram hT' := by
  obtain ⟨s, r, h⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  exact (planeDiagram_reverse hT s r).symm.trans (h.planeDiagram_eq _ hT')

/-! ### Examples -/

/-- Example. The plane diagram of parallel vertical strands, the diagram of the identity tangle,
has no crossing data. -/
theorem planeDiagram_strands_snd (w : List Bool) :
    ((strands w).planeDiagram (hasGenericProjection_strands w)).2 = ∅ := by
  ext ⟨x, v, v'⟩
  simp only [mem_empty_iff_false, iff_false]
  intro h
  have hx : x ∈ (strands w).crossings :=
    (mem_crossings_iff_exists_mem_planeDiagram (hasGenericProjection_strands w)).2 ⟨v, v', h⟩
  rw [crossings_strands] at hx
  exact hx

/-- Example. The crossing data of the elementary crossing `X₊`, with any directions of its
strands: over the double point `(1, 1/2)` the point with the smaller `y`-coordinate lies on the
branch that rises to the right, with tangent vector `(6, 1)`, and the point with the larger one
on the branch that rises to the left, with tangent vector `(-6, 1)`. -/
theorem mem_planeDiagram_crossing_true (up₀ up₁ : Bool) :
    (((1, 1 / 2), (6, 1), (-6, 1)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ∈
      ((crossing true up₀ up₁).planeDiagram
        (hasGenericProjection_crossing_directed true up₀ up₁)).2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨_, Or.inl ⟨0, 1 / 2, hm, rfl⟩, _, Or.inl ⟨1, 1 / 2, hm, rfl⟩, ?_, ?_,
    ⟨if up₀ then 1 else -1, by split_ifs <;> norm_num, ?_⟩,
    ⟨if up₁ then 1 else -1, by split_ifs <;> norm_num, ?_⟩⟩
  · simp only [crossing_arc_zero_half, crossing_arc_one_half]
    exact ⟨rfl, by norm_num [crossSign]⟩
  · simp only [crossing_arc_zero_half]
    rfl
  · simp only [deriv_crossing_arc_zero_half]
    cases up₀ <;> simp [proj]
  · simp only [deriv_crossing_arc_one_half]
    cases up₁ <;> simp [proj]

/-- Example. The crossing data of the elementary crossing `X₋`: over the double point `(1, 1/2)`
the point with the smaller `y`-coordinate lies on the branch that rises to the left, and the
point with the larger one on the branch that rises to the right. -/
theorem mem_planeDiagram_crossing_false (up₀ up₁ : Bool) :
    (((1, 1 / 2), (-6, 1), (6, 1)) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) ∈
      ((crossing false up₀ up₁).planeDiagram
        (hasGenericProjection_crossing_directed false up₀ up₁)).2 := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨_, Or.inl ⟨1, 1 / 2, hm, rfl⟩, _, Or.inl ⟨0, 1 / 2, hm, rfl⟩, ?_, ?_,
    ⟨if up₁ then 1 else -1, by split_ifs <;> norm_num, ?_⟩,
    ⟨if up₀ then 1 else -1, by split_ifs <;> norm_num, ?_⟩⟩
  · simp only [crossing_arc_zero_half, crossing_arc_one_half]
    exact ⟨rfl, by norm_num [crossSign]⟩
  · simp only [crossing_arc_one_half]
    rfl
  · simp only [deriv_crossing_arc_one_half]
    cases up₁ <;> simp [proj]
  · simp only [deriv_crossing_arc_zero_half]
    cases up₀ <;> simp [proj]

/-- Value. The crossing data of the elementary crossing `X₊` are the triples at the double point
`(1, 1/2)` of a non-zero multiple of `(6, 1)` and a non-zero multiple of `(-6, 1)`. -/
theorem planeDiagram_crossing_true_snd (up₀ up₁ : Bool) :
    ((crossing true up₀ up₁).planeDiagram
        (hasGenericProjection_crossing_directed true up₀ up₁)).2 =
      {d | d.1 = (1, 1 / 2) ∧ (∃ r : ℝ, r ≠ 0 ∧ d.2.1 = r • ((6 : ℝ), (1 : ℝ))) ∧
        ∃ r : ℝ, r ≠ 0 ∧ d.2.2 = r • ((-6 : ℝ), (1 : ℝ))} := by
  have hT := hasGenericProjection_crossing_directed true up₀ up₁
  have h0 := mem_planeDiagram_crossing_true up₀ up₁
  ext ⟨x, v, v'⟩
  constructor
  · intro h
    have hx : x ∈ (crossing true up₀ up₁).crossings :=
      (mem_crossings_iff_exists_mem_planeDiagram hT).2 ⟨v, v', h⟩
    rw [crossings_crossing, mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, exists_smul_of_mem_planeDiagram hT h0 h⟩
  · rintro ⟨hx, ⟨r, hr, hv⟩, ⟨r', hr', hv'⟩⟩
    have hx' : x = (1, 1 / 2) := hx
    have hv1 : v = r • ((6 : ℝ), (1 : ℝ)) := hv
    have hv2 : v' = r' • ((-6 : ℝ), (1 : ℝ)) := hv'
    rw [hx', hv1, hv2]
    exact smul_mem_planeDiagram hT h0 hr hr'

/-- **The crossing data are part of a plane diagram.**  The elementary crossings `X₊` and `X₋`
have the same image in the `(x, z)`-plane and different plane diagrams. -/
theorem planeDiagram_crossing_ne (up₀ up₁ up₀' up₁' : Bool) :
    ((crossing true up₀ up₁).planeDiagram
        (hasGenericProjection_crossing_directed true up₀ up₁)).1 =
        ((crossing false up₀' up₁').planeDiagram
          (hasGenericProjection_crossing_directed false up₀' up₁')).1 ∧
      (crossing true up₀ up₁).planeDiagram
          (hasGenericProjection_crossing_directed true up₀ up₁) ≠
        (crossing false up₀' up₁').planeDiagram
          (hasGenericProjection_crossing_directed false up₀' up₁') := by
  refine ⟨(crossing_proj_eq_not_diagramIsotopic up₀ up₁ up₀' up₁').1, fun e => ?_⟩
  have h1 := mem_planeDiagram_crossing_true up₀ up₁
  rw [e] at h1
  exact swap_notMem_planeDiagram _ h1 (mem_planeDiagram_crossing_false up₀' up₁')

/-- Example. The straight strand and the strand with a curl are isotopic tangles in generic
position with different plane diagrams: the first has no crossing data, the second has some. -/
theorem planeDiagram_curlTangle (pos : Bool) :
    ((curlTangle false pos).planeDiagram (hasGenericProjection_curlTangle false pos)).2 = ∅ ∧
      ((curlTangle true pos).planeDiagram
        (hasGenericProjection_curlTangle true pos)).2.Nonempty := by
  constructor
  · ext ⟨x, v, v'⟩
    simp only [mem_empty_iff_false, iff_false]
    intro h
    have hx : x ∈ (curlTangle false pos).crossings :=
      (mem_crossings_iff_exists_mem_planeDiagram _).2 ⟨v, v', h⟩
    rw [crossings_curlTangle_false] at hx
    exact hx
  · have hx : ((5 / 4, 1 / 2) : ℝ × ℝ) ∈ (curlTangle true pos).crossings := by
      rw [crossings_curlTangle_true]
      rfl
    obtain ⟨v, v', h⟩ := (mem_crossings_iff_exists_mem_planeDiagram
      (hasGenericProjection_curlTangle true pos)).1 hx
    exact ⟨_, h⟩

/-! ### Isotopy of plane diagrams -/

/-- Tangles whose plane diagrams are isotopic in the sense of `TangleB.DiagramIsotopic` have
plane diagrams that are joined by a one-parameter family of plane diagrams: the plane diagrams of
the members of a smooth family of tangles in generic position, with fixed end points. -/
theorem DiagramIsotopic.exists_family_planeDiagram (h : T.DiagramIsotopic T') :
    ∃ (F : ℝ → TangleB a c) (hF : ∀ s, (F s).HasGenericProjection),
      IsSmoothFamily F ∧ HasFixedEnds F ∧
        (F 0).planeDiagram (hF 0) = T.planeDiagram h.hasGenericProjection.1 ∧
          (F 1).planeDiagram (hF 1) = T'.planeDiagram h.hasGenericProjection.2 := by
  have hgT := h.hasGenericProjection
  obtain ⟨hw, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩ := h
  exact ⟨F, hgen, hF, hE, planeDiagram_eq_of_carrier_eq (hgen 0) hgT.1 hw0 hh0 hc0,
    planeDiagram_eq_of_carrier_eq (hgen 1) hgT.2 (((hF.1 1).trans hw0).trans hw)
      (((hF.2.1 1).trans hh0).trans hh) hc1⟩

/-! ### Tangles without a plane diagram -/

/-- Counterexample. A strand whose projection has a cusp, two strands whose projections are
tangent and three strands that pass over one point of the plane have no plane diagram: their
projections are not generic, so the plane diagram cannot be formed. -/
theorem isEmpty_hasGenericProjection_cusp_tangent_triple :
    IsEmpty (PLift cuspTangle.HasGenericProjection) ∧
      IsEmpty (PLift tangentTangle.HasGenericProjection) ∧
        IsEmpty (PLift tripleTangle.HasGenericProjection) :=
  ⟨⟨fun h => not_hasGenericProjection_cuspTangle h.down⟩,
    ⟨fun h => not_hasGenericProjection_tangentTangle h.down⟩,
    ⟨fun h => not_hasGenericProjection_tripleTangle h.down⟩⟩

end TangleB
