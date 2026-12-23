/-
Tests of the neighbourhoods of a point that are open cones.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Cone
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.OpenCone
import Canon.Lemmas.PL.ConeNeighborhood
import Canon.TuraevViro.IdealTriangulation.ConeNeighbourhood

/-!
# Tests of open cone neighbourhoods

An open ball is an open cone neighbourhood of its centre over the unit sphere.  Over a compact space
a point of a Hausdorff space has an open cone neighbourhood exactly when it has a closed one, and
then it has arbitrarily small ones.  The vertex of the cone over the torus has open cone
neighbourhoods over the torus and none over the sphere.  In a finite simplicial complex the open
star of a vertex is an open cone neighbourhood over the link.
-/

namespace ComparisonTheorems.IdealTriangulation.ConeNeighbourhoodSanity

open Set Topology

variable {M : Type*} [TopologicalSpace M] {L : Type*} [TopologicalSpace L]

/-- An open cone neighbourhood is a neighbourhood. -/
theorem mem_nhds {p : M} {V : Set M} (h : IsOpenConeNeighbourhood p V L) : V ∈ 𝓝 p := by
  obtain ⟨hV, hp, -⟩ := h
  exact hV.mem_nhds hp

/-- Over a compact space, a point with a closed cone neighbourhood has arbitrarily small open cone
neighbourhoods. -/
theorem exists_of_isConeNeighborhood [T2Space M] [CompactSpace L] {p : M} {U : Set M}
    (h : IsConeNeighborhood p U L) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V ⊆ N, IsOpenConeNeighbourhood p V L := by
  obtain ⟨hU, e, x, hx⟩ := h
  have : Nonempty L := ⟨x⟩
  let g : L × Icc (0 : ℝ) 1 → M := fun a => (e.symm (Quot.mk _ a) : U)
  have hg : Continuous g :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_quot_mk)
  have hgp : p = g (x, ⟨0, by simp⟩) := by
    change p = (e.symm (Quot.mk _ (x, 0)) : U)
    rw [← hx, Homeomorph.symm_apply_apply]
  have hmem : (e.symm ⁻¹' (Subtype.val ⁻¹' interior (U ∩ N))) ∈
      𝓝 (Quot.mk _ (x, 0) : ClosedCone L) := by
    refine e.symm.continuous.continuousAt (continuous_subtype_val.continuousAt ?_)
    rw [← hx, Homeomorph.symm_apply_apply]
    exact interior_mem_nhds.2 (Filter.inter_mem hU hN)
  obtain ⟨ε, hε, hsub⟩ := ConeQuotient.exists_height_lt_subset hmem
  obtain ⟨e', he'⟩ := exists_homeomorph_openCone hg (fun a b => by
    refine Subtype.val_injective.eq_iff.trans (e.symm.injective.eq_iff.trans
      (ConeQuotient.mk_eq_mk_iff.trans (or_congr_right ?_)))
    exact and_congr Subtype.ext_iff Subtype.ext_iff) (lt_min hε one_pos) (min_le_right ε 1) rfl
  have hVN : g '' {a | (a.2 : ℝ) < min ε 1} ⊆ interior (U ∩ N) := by
    rintro _ ⟨a, ha, rfl⟩
    exact hsub (ha.trans_le (min_le_left ε 1))
  have hpV : p ∈ g '' {a | (a.2 : ℝ) < min ε 1} := ⟨_, lt_min hε one_pos, hgp.symm⟩
  refine ⟨_, hVN.trans (interior_subset.trans inter_subset_right), ?_, hpV, e', he' _ x hgp⟩
  have ho : IsOpen (e ⁻¹' {q | ConeQuotient.height q < min ε 1}) :=
    (isOpen_lt ConeQuotient.continuous_height continuous_const).preimage e.continuous
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 ho
  convert isOpen_interior.inter hW using 1
  refine Subset.antisymm (subset_inter hVN ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    have h1 : e.symm (Quot.mk _ a) ∈ Subtype.val ⁻¹' W := by
      rw [hWe, mem_preimage, Homeomorph.apply_symm_apply]
      exact ha
    exact h1
  · rintro y ⟨hy, hyW⟩
    have hyU : y ∈ U := (interior_subset hy).1
    have h1 : (⟨y, hyU⟩ : U) ∈ e ⁻¹' {q | ConeQuotient.height q < min ε 1} := by
      rw [← hWe]
      exact hyW
    obtain ⟨a, ha⟩ := Quot.exists_rep (e ⟨y, hyU⟩)
    refine ⟨a, ?_, ?_⟩
    · rw [mem_preimage, ← ha] at h1
      exact h1
    · change ((e.symm (Quot.mk _ a) : U) : M) = y
      rw [ha, Homeomorph.symm_apply_apply]

/-- Conversely, an open cone neighbourhood over a compact space contains a closed one. -/
theorem exists_isConeNeighborhood [T2Space M] [CompactSpace L] [Nonempty L] {p : M} {V : Set M}
    (h : IsOpenConeNeighbourhood p V L) : ∃ U ⊆ V, IsConeNeighborhood p U L := by
  obtain ⟨hV, hp, e, he⟩ := h
  obtain ⟨x₀⟩ := ‹Nonempty L›
  have hτ : ∀ u v, unitInterval.toNNReal u = unitInterval.toNNReal v ↔ u = v := fun u v =>
    ⟨fun h => Subtype.ext (congrArg NNReal.toReal h), fun h => h ▸ rfl⟩
  let g : L × unitInterval → M := fun a =>
    (e.symm (OpenCone.mk (unitInterval.toNNReal a.2) a.1) : V)
  have hg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
    (OpenCone.continuous_mk.comp ((unitInterval.toNNReal_continuous.comp continuous_snd).prodMk
      continuous_fst)))
  have hgg : ∀ a b, g a = g b ↔ a = b ∨ a.2 = 0 ∧ b.2 = 0 := fun a b => by
    refine Subtype.val_injective.eq_iff.trans (e.symm.injective.eq_iff.trans
      (OpenCone.mk_eq_mk_iff.trans (or_congr ?_ (and_congr (hτ _ 0) (hτ _ 0)))))
    rw [Prod.ext_iff, and_comm, hτ]
  let G : ClosedCone L → M := Quot.lift g fun a b hab => (hgg a b).2 (Or.inr hab)
  have hG : IsClosedEmbedding G := by
    refine Continuous.isClosedEmbedding (continuous_quot_lift _ hg) ?_
    rintro ⟨a⟩ ⟨b⟩ hab
    exact ConeQuotient.mk_eq_mk_iff.2 ((hgg a b).1 hab)
  have hapex : ∀ x, G (Quot.mk _ (x, 0)) = p := fun x => by
    change ((e.symm (OpenCone.mk (unitInterval.toNNReal 0) x) : V) : M) = p
    rw [unitInterval.toNNReal_zero, OpenCone.mk_zero, ← he, Homeomorph.symm_apply_apply]
  refine ⟨range G, ?_, IsConeNeighborhood.of_homeomorph ?_ hG.isEmbedding.toHomeomorph x₀
    (hapex x₀)⟩
  · rintro _ ⟨⟨a⟩, rfl⟩
    exact (e.symm _).2
  · have h1 := hV.isOpenEmbedding_subtypeVal.isOpenMap _
      (((isOpen_Iio (a := 1)).preimage OpenCone.continuous_radius).preimage e.continuous)
    refine Filter.mem_of_superset (h1.mem_nhds ⟨⟨p, hp⟩, ?_, rfl⟩) ?_
    · rw [mem_preimage, he, mem_preimage, OpenCone.radius_apex]
      exact mem_Iio.2 zero_lt_one
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨t, x, ht⟩ : ∃ t x, e v = OpenCone.mk t x := by
        rcases OpenCone.eq_apex_or_eq_mk (e v) with h | ⟨t, x, -, h⟩
        exacts [⟨0, x₀, h.trans (OpenCone.mk_zero x₀).symm⟩, ⟨t, x, h⟩]
      rw [mem_preimage, ht] at hv
      refine ⟨Quot.mk _ (x, ⟨t, t.2, le_of_lt hv⟩), ?_⟩
      change ((e.symm (OpenCone.mk t x) : V) : M) = v
      rw [← ht, Homeomorph.symm_apply_apply]

/-- Property. In a Hausdorff space a point has an open cone neighbourhood over a compact space
exactly when it has a closed one. -/
theorem exists_iff_isConeNeighborhood [T2Space M] [CompactSpace L] [Nonempty L] (p : M) :
    (∃ V, IsOpenConeNeighbourhood p V L) ↔ ∃ U, IsConeNeighborhood p U L := by
  refine ⟨fun ⟨V, hV⟩ => ?_, fun ⟨U, hU⟩ => ?_⟩
  · obtain ⟨U, -, hU⟩ := exists_isConeNeighborhood hV
    exact ⟨U, hU⟩
  · obtain ⟨V, -, hV⟩ := exists_of_isConeNeighborhood hU Filter.univ_mem
    exact ⟨V, hV⟩

/-- Property. In a Hausdorff space a point with an open cone neighbourhood over a compact space has
arbitrarily small ones. -/
theorem exists_subset [T2Space M] [CompactSpace L] [Nonempty L] {p : M} {V : Set M}
    (h : IsOpenConeNeighbourhood p V L) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W ⊆ N, IsOpenConeNeighbourhood p W L := by
  obtain ⟨U, -, hU⟩ := exists_isConeNeighborhood h
  exact exists_of_isConeNeighborhood hU hN

/-- Example. In a normed space of finite positive dimension an open ball is an open cone
neighbourhood of its centre over the unit sphere. -/
theorem ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    (p : E) {r : ℝ} (hr : 0 < r) :
    IsOpenConeNeighbourhood p (Metric.ball p r) (Metric.sphere (0 : E) 1) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  let v₀ : Metric.sphere (0 : E) 1 := ⟨v, by simp [hv]⟩
  have : Nonempty (Metric.sphere (0 : E) 1) := ⟨v₀⟩
  let g : Metric.sphere (0 : E) 1 × Icc (0 : ℝ) 1 → E := fun a =>
    ConeQuotient.radial (Subtype.val : Metric.sphere (0 : E) 1 → E) p r (Quot.mk _ a)
  have h1 : ∀ x : Metric.sphere (0 : E) 1, ‖(x : E)‖ = 1 := fun x => by simp
  have hg : ∀ a, g a = p + (r * a.2) • (a.1 : E) := fun a => rfl
  have hc : Continuous g :=
    (ConeQuotient.continuous_radial continuous_subtype_val p r).comp continuous_quot_mk
  have hV : Metric.ball p r = g '' {a | (a.2 : ℝ) < 1} := by
    ext y
    constructor
    · intro hy
      have hy' : ‖y - p‖ < r := by simpa [dist_eq_norm] using hy
      have hy1 : y ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hy
      rw [← ConeQuotient.range_radial_sphere p hr] at hy1
      obtain ⟨⟨a⟩, rfl⟩ := hy1
      refine ⟨a, ?_, rfl⟩
      have h2 := ConeQuotient.norm_radial_sub h1 p hr.le (Quot.mk _ a)
      rw [h2] at hy'
      exact (mul_lt_iff_lt_one_right hr).1 hy'
    · rintro ⟨a, ha, rfl⟩
      have h2 := ConeQuotient.norm_radial_sub h1 p hr.le (Quot.mk _ a)
      rw [Metric.mem_ball, dist_eq_norm]
      exact h2.trans_lt (mul_lt_of_lt_one_right hr ha)
  obtain ⟨e, he⟩ := exists_homeomorph_openCone hc (fun a b =>
    (ConeQuotient.radial_injective Subtype.val_injective h1 p hr).eq_iff.trans
      (ConeQuotient.mk_eq_mk_iff.trans (or_congr_right
        (and_congr Subtype.ext_iff Subtype.ext_iff)))) one_pos le_rfl hV
  exact ⟨Metric.isOpen_ball, Metric.mem_ball_self hr, e, he _ v₀ (by simp [hg])⟩

/-- Example. The open cone on any space is an open cone neighbourhood of its apex. -/
theorem apex : IsOpenConeNeighbourhood (OpenCone.apex : OpenCone L) univ L :=
  ⟨isOpen_univ, mem_univ _, Homeomorph.Set.univ _, rfl⟩

/-- Example. In the quotient of `ℝ³` in which opposite vectors are identified, the image of zero has
arbitrarily small open cone neighbourhoods over the projective plane, and no chart with values in
the closed half-space. -/
theorem antipodal {P : Type*} [TopologicalSpace P] (hP : Surface.IsProjectivePlane P)
    {q : EuclideanSpace ℝ (Fin 3) → M} (hq : IsOpenQuotientMap q)
    (hqq : ∀ x y, q x = q y ↔ x = y ∨ x = -y) :
    (∀ N ∈ 𝓝 (q 0), ∃ V ⊆ N, IsOpenConeNeighbourhood (q 0) V P) ∧
      ∀ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), q 0 ∉ Φ.source := by
  have h : ∀ N ∈ 𝓝 (q 0), ∃ V ⊆ N, IsOpenConeNeighbourhood (q 0) V P := fun N hN =>
    exists_isOpen_homeomorph_openCone hP one_pos hq.continuous.continuousOn
      (fun U _ hU => hq.isOpenMap U hU) (fun x _ y _ => hqq x y) hN
  refine ⟨h, fun Φ => ?_⟩
  obtain ⟨V, -, hV, hp, e, he⟩ := h univ Filter.univ_mem
  exact notMem_source_of_homeomorph_openCone hP hV e he (by norm_num) Φ

/-- Example. Every point of a 3-manifold without boundary has arbitrarily small open cone
neighbourhoods over the 2-sphere. -/
theorem exists_of_chartedSpace [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (p : M)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ V ⊆ N, IsOpenConeNeighbourhood p V (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨U, hU⟩ := IsConeNeighborhood.exists_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3)) p
  exact exists_of_isConeNeighborhood hU hN

/-- Value. The vertex of the cone over the torus has an open cone neighbourhood over the torus, and
none over the 2-sphere. -/
theorem torusCone :
    (∃ V, IsOpenConeNeighbourhood ConeQuotient.torusConeVertex V (Circle × Circle)) ∧
      ¬ ∃ V, IsOpenConeNeighbourhood ConeQuotient.torusConeVertex V
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := connectedSpace_sphere_three
  rw [exists_iff_isConeNeighborhood, exists_iff_isConeNeighborhood]
  exact ⟨⟨_, IsConeNeighborhood.of_homeomorph (ConeQuotient.torusConeBall_mem_nhds one_pos)
    (ConeQuotient.torusConeHomeo one_pos) (1, 1) (ConeQuotient.torusConeHomeo_vertex one_pos _)⟩,
    isConeSingularPoint_torusConeVertex⟩

/-- Non-example. No set of real numbers is an open cone neighbourhood over a single point: the open
cone on a point is the interval `[0, 1)`. -/
theorem not_real (p : ℝ) (V : Set ℝ) : ¬ IsOpenConeNeighbourhood p V PUnit := fun h => by
  obtain ⟨U, -, hU⟩ := exists_isConeNeighborhood h
  exact IsConeNeighborhood.not_real p U hU

/-- Value. On the half-line `[0, ∞)` the end point `0`, and no other point, has an open cone
neighbourhood over a single point. -/
theorem halfLine_iff (p : Ici (0 : ℝ)) :
    (∃ V, IsOpenConeNeighbourhood p V PUnit) ↔ (p : ℝ) = 0 := by
  constructor
  · rintro ⟨V, h⟩
    obtain ⟨U, -, hU⟩ := exists_isConeNeighborhood h
    by_contra hp
    have hp' : 0 < (p : ℝ) := lt_of_le_of_ne p.2 (Ne.symm hp)
    have hc := hU.isPreconnected_diff.image _ continuous_subtype_val.continuousOn
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU.mem_nhds
    have h1 : ∀ y : ℝ, |y - p| ≤ ε → 0 ≤ y → y ≠ p → y ∈ Subtype.val '' (U \ {p}) :=
      fun y hy hy0 hyp => ⟨⟨y, hy0⟩, ⟨hball hy, fun h => hyp (congrArg Subtype.val h)⟩, rfl⟩
    have h2 : (p : ℝ) - min ε p ∈ Subtype.val '' (U \ {p}) :=
      h1 _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min hε hp')]; exact min_le_left _ _)
        (sub_nonneg.2 (min_le_right _ _)) (by linarith [lt_min hε hp'])
    have h3 : (p : ℝ) + ε ∈ Subtype.val '' (U \ {p}) :=
      h1 _ (by rw [add_sub_cancel_left, abs_of_pos hε]) (by positivity) (by linarith)
    have h4 : (p : ℝ) ∈ Icc ((p : ℝ) - min ε p) (p + ε) :=
      ⟨by linarith [lt_min hε hp'], by linarith⟩
    obtain ⟨q, hq, hqp⟩ := hc.Icc_subset h2 h3 h4
    exact hq.2 (Subtype.ext hqp)
  · intro hp
    let g : PUnit × Icc (0 : ℝ) 1 → Ici (0 : ℝ) := fun a => ⟨a.2, a.2.2.1⟩
    have hg : Continuous g := (continuous_subtype_val.comp continuous_snd).subtype_mk _
    obtain ⟨e, he⟩ := exists_homeomorph_openCone (V := {x : Ici (0 : ℝ) | (x : ℝ) < 1}) hg
      (fun a b => ⟨fun h => Or.inl (Prod.ext rfl (Subtype.ext
        (congrArg (fun x : Ici (0 : ℝ) => (x : ℝ)) h))), fun h => by
        rcases h with rfl | ⟨h1, h2⟩
        exacts [rfl, Subtype.ext (h1.trans h2.symm)]⟩) one_pos le_rfl
      (Subset.antisymm (fun x hx => ⟨(PUnit.unit, ⟨x, x.2, le_of_lt hx⟩), hx, rfl⟩) (by
        rintro _ ⟨a, ha, rfl⟩
        exact ha))
    exact ⟨_, isOpen_lt continuous_subtype_val continuous_const, by simp [hp], e,
      he _ PUnit.unit (Subtype.ext hp)⟩

/-- Degenerate case. The open cone on the empty space is a point, so the open cone neighbourhoods
over the empty space are those of isolated points. -/
theorem isEmpty_iff [IsEmpty L] (p : M) (V : Set M) :
    IsOpenConeNeighbourhood p V L ↔ IsOpen V ∧ V = {p} := by
  refine and_congr_right fun hV => ⟨?_, ?_⟩
  · rintro ⟨hp, e, -⟩
    refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.2 hp)
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨q, hq⟩) (e ⟨p, hp⟩)))
  · rintro rfl
    exact ⟨rfl, Homeomorph.homeomorphOfUnique _ _, Subsingleton.elim _ _⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The space of a finite simplicial complex with vertices in `ι` and the set `K` of simplices: the
families of barycentric coordinates that vanish off some simplex. -/
def complexSpace (K : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∃ s ∈ K, ∀ a ∉ s, x a = 0}

/-- The simplices of the link of the vertex `v`: those that do not contain `v` but form a simplex
together with it. -/
def link (K : Set (Finset ι)) (v : ι) : Set (Finset ι) :=
  {s | v ∉ s ∧ insert v s ∈ K}

omit [DecidableEq ι] in
/-- The space of a finite simplicial complex is compact. -/
theorem isCompact_complexSpace (K : Set (Finset ι)) : IsCompact (complexSpace K) := by
  have h : complexSpace K = stdSimplex ℝ ι ∩ ⋃ s ∈ K, ⋂ a ∈ (sᶜ : Set ι), {x | x a = 0} := by
    ext x
    simp [complexSpace]
  rw [h]
  exact (isCompact_stdSimplex ℝ ι).inter_right (K.toFinite.isClosed_biUnion fun s _ =>
    isClosed_biInter fun a _ => isClosed_eq (continuous_apply a) continuous_const)

/-- Example. In a finite simplicial complex the open star of a vertex is an open cone neighbourhood
of the vertex over its link. -/
theorem openStar (K : Set (Finset ι)) {v : ι} (p : complexSpace K)
    (hp : (p : ι → ℝ) = Pi.single v 1) :
    IsOpenConeNeighbourhood p {x | 0 < (x : ι → ℝ) v} (complexSpace (link K v)) := by
  have hpv : (p : ι → ℝ) v = 1 := by rw [hp, Pi.single_eq_same]
  have hV : IsOpen {x : complexSpace K | 0 < (x : ι → ℝ) v} :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have hpV : p ∈ {x : complexSpace K | 0 < (x : ι → ℝ) v} := by simp [hpv]
  have hv0 : ∀ y : complexSpace (link K v), (y : ι → ℝ) v = 0 := fun ⟨y, _, s, hs, h⟩ => h v hs.1
  -- the point that divides the segment from the vertex to a point of the link
  let g : complexSpace (link K v) × Icc (0 : ℝ) 1 → complexSpace K := fun a =>
    ⟨(1 - (a.2 : ℝ)) • (p : ι → ℝ) + (a.2 : ℝ) • (a.1 : ι → ℝ),
      convex_stdSimplex ℝ ι p.2.1 a.1.2.1 (sub_nonneg.2 a.2.2.2) a.2.2.1 (sub_add_cancel 1 _), by
        obtain ⟨s, hs, h⟩ := a.1.2.2
        refine ⟨_, hs.2, fun b hb => ?_⟩
        rw [Finset.mem_insert, not_or] at hb
        simp [hp, h b hb.2, Pi.single_eq_of_ne hb.1]⟩
  have hgv : ∀ a, (g a : ι → ℝ) v = 1 - a.2 := fun a => by
    simp [g, hpv, hv0]
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun a : complexSpace (link K v) × Icc (0 : ℝ) 1 => (a.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub h1).smul continuous_const).add
      (h1.smul (continuous_subtype_val.comp continuous_fst))
  have hgg : ∀ a b, g a = g b ↔ a = b ∨ ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 0) := fun a b => by
    refine ⟨fun h => ?_, ?_⟩
    · have h2 : (a.2 : ℝ) = b.2 := by
        have := hgv a
        rw [h, hgv] at this
        linarith
      rcases eq_or_ne (b.2 : ℝ) 0 with h0 | h0
      · exact Or.inr ⟨h2.trans h0, h0⟩
      · refine Or.inl (Prod.ext (Subtype.ext ?_) (Subtype.ext h2))
        have h3 := congrArg Subtype.val h
        simp only [g, h2, add_right_inj] at h3
        exact smul_right_injective _ h0 h3
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · exact Subtype.ext (by simp [g, h1, h2])
  -- every point of the star lies on such a segment
  have hsurj : ∀ x : complexSpace K, 0 < (x : ι → ℝ) v → x = p ∨ ∃ a, (a.2 : ℝ) < 1 ∧ g a = x := by
    intro x hx
    have hsum := Finset.add_sum_erase Finset.univ (x : ι → ℝ) (Finset.mem_univ v)
    rw [x.2.1.2] at hsum
    rcases eq_or_ne ((x : ι → ℝ) v) 1 with h1 | h1
    · refine Or.inl (Subtype.ext (funext fun a => ?_))
      rcases eq_or_ne a v with rfl | ha
      · rw [h1, hpv]
      · rw [hp, Pi.single_eq_of_ne ha]
        rw [h1, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun a _ => x.2.1.1 a] at hsum
        exact hsum a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
    · have h2 : (x : ι → ℝ) v < 1 := lt_of_le_of_ne
        (by linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.erase v) => x.2.1.1 a]) h1
      have h3 : 1 - (x : ι → ℝ) v ≠ 0 := (sub_pos.2 h2).ne'
      obtain ⟨s, hs, h0⟩ := x.2.2
      have hvs : v ∈ s := by
        by_contra h
        exact hx.ne' (h0 v h)
      let y : ι → ℝ := fun a => if a = v then 0 else (x : ι → ℝ) a / (1 - (x : ι → ℝ) v)
      have hy : y ∈ complexSpace (link K v) := by
        refine ⟨⟨fun a => ?_, ?_⟩, s.erase v, ⟨Finset.notMem_erase v s, ?_⟩, fun a ha => ?_⟩
        · simp only [y]
          split_ifs
          exacts [le_rfl, div_nonneg (x.2.1.1 a) (sub_pos.2 h2).le]
        · have hyv : y v = 0 := if_pos rfl
          rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ v), hyv, zero_add,
            Finset.sum_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha),
            ← Finset.sum_div, div_eq_one_iff_eq h3]
          linarith
        · rwa [Finset.insert_erase hvs]
        · simp only [y]
          split_ifs with h
          · rfl
          · rw [h0 a fun h' => ha (Finset.mem_erase.2 ⟨h, h'⟩), zero_div]
      refine Or.inr ⟨(⟨y, hy⟩, ⟨1 - (x : ι → ℝ) v, (sub_pos.2 h2).le, sub_le_self 1 hx.le⟩),
        sub_lt_self 1 hx, Subtype.ext (funext fun a => ?_)⟩
      rcases eq_or_ne a v with rfl | ha
      · simp [g, y, hpv]
      · simp [g, y, hp, ha, mul_div_cancel₀ _ h3]
  rcases isEmpty_or_nonempty (complexSpace (link K v)) with hL | hL
  · refine (isEmpty_iff p _).2 ⟨hV, Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 hpV)⟩
    exact (hsurj x hx).resolve_right fun ⟨a, _⟩ => hL.false a.1
  · have := isCompact_iff_compactSpace.1 (isCompact_complexSpace (link K v))
    obtain ⟨y₀⟩ := id hL
    have hg0 : g (y₀, ⟨0, by simp⟩) = p := Subtype.ext (by simp [g])
    have hVg : {x : complexSpace K | 0 < (x : ι → ℝ) v} = g '' {a | (a.2 : ℝ) < 1} := by
      refine Subset.antisymm (fun x hx => ?_) ?_
      · rcases hsurj x hx with rfl | ⟨a, ha, rfl⟩
        exacts [⟨_, zero_lt_one (α := ℝ), hg0⟩, ⟨a, ha, rfl⟩]
      · rintro _ ⟨a, ha, rfl⟩
        exact (sub_pos.2 ha).trans_eq (hgv a).symm
    obtain ⟨e, he⟩ := exists_homeomorph_openCone hg hgg one_pos le_rfl hVg
    exact ⟨hV, hpV, e, he _ y₀ hg0.symm⟩

end ComparisonTheorems.IdealTriangulation.ConeNeighbourhoodSanity
