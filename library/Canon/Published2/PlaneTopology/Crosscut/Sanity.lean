import Canon.Lemmas.Links2.PlaneTopology.Crosscut
import Canon.Port.Crosscut
import Canon.Published2.PlaneTopology.Crosscut
import Canon.Published2.PlaneTopology.JordanDomain.Sanity
import Canon.Topology.Plane.JordanSchoenflies

/-!
# Tests for crosscuts

The crosscuts of the unit disc are the simple arcs in the closed disc that meet the circle in their
ends only; a diameter is one, while a radius, a point and an arc of the circle are none. The
crosscuts of the complement of a closed set are the arcs that meet the set in their ends only. In a
strip a crosscut may lead from one point of an edge to another. A crosscut of a Jordan domain
divides it into two Jordan domains.
-/

namespace Published2.PlaneTopologyTests.Crosscut

open PlaneTopology Set Metric Topology unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- The ends of a simple arc are limits of its other points. -/
private lemma ends_mem_closure {a b : X} {γ : Path a b} (hγ : Function.Injective γ) :
    a ∈ closure (range γ \ {a, b}) ∧ b ∈ closure (range γ \ {a, b}) := by
  have hIoo : closure (Ioo (0 : I) 1) = univ := by
    rw [closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun t => ⟨t.2.1, t.2.2⟩
  have hmaps : MapsTo γ (Ioo 0 1) (range γ \ {a, b}) := fun t ht => by
    refine ⟨mem_range_self t, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hγ (h.trans γ.source.symm))
    · exact ht.2.ne (hγ (h.trans γ.target.symm))
  have h0 := map_mem_closure γ.continuous (hIoo ▸ mem_univ (0 : I)) hmaps
  have h1 := map_mem_closure γ.continuous (hIoo ▸ mem_univ (1 : I)) hmaps
  rw [γ.source] at h0
  rw [γ.target] at h1
  exact ⟨h0, h1⟩

/-- The crosscuts of the complement of a closed set `F` are the simple arcs that meet `F` exactly in
their two ends. -/
theorem isCrosscut_compl_iff {F L : Set X} (hF : IsClosed F) :
    IsCrosscut Fᶜ L ↔ ∃ (a b : X) (γ : Path a b), Function.Injective γ ∧ range γ = L ∧
      L ∩ F = {a, b} := by
  refine exists_congr fun a => exists_congr fun b => exists_congr fun γ =>
    and_congr_right fun hγ => and_congr_right fun hL => ?_
  subst hL
  rw [frontier_compl, hF.isOpen_compl.interior_eq]
  constructor
  · rintro ⟨ha, hb, h⟩
    refine Subset.antisymm (fun x ⟨hx, hxF⟩ => ?_) ?_
    · by_contra hx'
      exact h ⟨hx, hx'⟩ hxF
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, γ.source⟩, hF.frontier_subset ha⟩
      · exact ⟨⟨1, γ.target⟩, hF.frontier_subset hb⟩
  · intro h
    have hsub : range γ \ {a, b} ⊆ Fᶜ := fun x ⟨hx, hx'⟩ hxF => hx' (h.subset ⟨hx, hxF⟩)
    have haF : a ∈ F := (h.ge (mem_insert a {b})).2
    have hbF : b ∈ F := (h.ge (mem_insert_of_mem a rfl)).2
    obtain ⟨ha, hb⟩ := ends_mem_closure hγ
    rw [frontier_eq_closure_inter_closure]
    exact ⟨⟨subset_closure haF, closure_mono hsub ha⟩, ⟨subset_closure hbF, closure_mono hsub hb⟩,
      hsub⟩

/-- The crosscuts of the unit disc, spelled out for paths. -/
theorem isCrosscut_ball_iff {L : Set ℂ} :
    IsCrosscut (ball 0 1) L ↔ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
      ‖γ 0‖ = 1 ∧ ‖γ 1‖ = 1 ∧ (∀ t ∈ Ioo 0 1, ‖γ t‖ < 1) ∧ γ '' Icc 0 1 = L := by
  constructor
  · rintro ⟨a, b, γ, hγ, rfl, ha, hb, h⟩
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at ha hb
    rw [isOpen_ball.interior_eq] at h
    refine ⟨γ.extend, γ.extend.continuous.continuousOn, fun s hs t ht hst => ?_, by simpa, by simpa,
      fun t ht => ?_, ?_⟩
    · rw [γ.extend_apply hs, γ.extend_apply ht] at hst
      exact congrArg Subtype.val (hγ hst)
    · have ht' := Ioo_subset_Icc_self ht
      rw [γ.extend_apply ht', ← mem_ball_zero_iff]
      refine h ⟨mem_range_self _, ?_⟩
      rintro (h | h)
      · exact ht.1.ne' (congrArg Subtype.val (hγ (h.trans γ.source.symm)))
      · exact ht.2.ne (congrArg Subtype.val (hγ (h.trans γ.target.symm)))
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, (γ.extend_apply ht).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, γ.extend_apply t.2⟩
  · rintro ⟨γ, hc, hi, h0, h1, h, rfl⟩
    refine ⟨γ 0, γ 1, ⟨⟨fun t : I => γ t, continuousOn_iff_continuous_domRestrict.1 hc⟩, rfl, rfl⟩,
      fun s t hst => Subtype.ext (hi s.2 t.2 hst), ?_, ?_, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    · rwa [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
    · rwa [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]
    · rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
      rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
      refine h t ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
      · rintro rfl
        exact hne (Or.inl rfl)
      · rintro rfl
        exact hne (Or.inr rfl)

/-- The crosscuts of the unit disc are the images of the paths of `Port.IsDiscCrosscut`. -/
theorem isCrosscut_ball_iff_isDiscCrosscut {L : Set ℂ} :
    IsCrosscut (ball 0 1) L ↔ ∃ γ, Port.IsDiscCrosscut γ ∧ γ '' Icc 0 1 = L := by
  rw [isCrosscut_ball_iff]
  refine exists_congr fun γ => ⟨fun ⟨hc, hi, h0, h1, h, hL⟩ => ⟨⟨hc, hi, by simpa, by simpa,
    fun t ht => by simpa using h t ht⟩, hL⟩, fun ⟨h, hL⟩ => ⟨h.continuousOn, h.injOn,
      by simpa using h.left_mem_sphere, by simpa using h.right_mem_sphere,
      fun t ht => by simpa using h.mapsTo_ball ht, hL⟩⟩

/-- A diameter is a crosscut of the unit disc. -/
theorem isCrosscut_diameter : IsCrosscut (ball (0 : ℂ) 1) (segment ℝ (-1) 1) := by
  refine isCrosscut_ball_iff.2 ⟨fun t => ((2 * t - 1 : ℝ) : ℂ), by fun_prop, fun s _ t _ h => ?_,
    by norm_num, by norm_num, fun t ht => ?_, ?_⟩
  · have : 2 * s - 1 = 2 * t - 1 := Complex.ofReal_injective h
    linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · rw [segment_eq_image]
    refine image_congr fun t _ => ?_
    simp
    ring

/-- A radius is no crosscut of the unit disc. -/
theorem not_isCrosscut_radius : ¬ IsCrosscut (ball (0 : ℂ) 1) (segment ℝ 0 1) := by
  rintro ⟨a, b, γ, hγ, hL, ha, hb, -⟩
  have h : ∀ x ∈ segment ℝ (0 : ℂ) 1, x ∈ frontier (ball (0 : ℂ) 1) → x = 1 := by
    intro x hx hxF
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hxF
    rw [segment_eq_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    simp [abs_of_nonneg ht.1] at hxF
    simp [hxF]
  have ha' := h a (hL ▸ ⟨0, γ.source⟩) ha
  have hb' := h b (hL ▸ ⟨1, γ.target⟩) hb
  exact zero_ne_one (hγ (γ.source.trans (ha'.trans (hb'.symm.trans γ.target.symm))))

/-- A single point is no crosscut. -/
theorem not_isCrosscut_singleton (D : Set ℂ) (x : ℂ) : ¬ IsCrosscut D {x} := by
  rintro ⟨a, b, γ, hγ, hL, -⟩
  exact zero_ne_one (hγ ((hL.subset ⟨0, rfl⟩).trans (hL.subset ⟨1, rfl⟩).symm))

/-- Half of the unit circle is no crosscut of the unit disc: it runs along the boundary. -/
theorem not_isCrosscut_halfCircle :
    ¬ IsCrosscut (ball 0 1) ((fun t : ℝ => Complex.exp (t * Complex.I)) '' Icc 0 Real.pi) := by
  intro h
  obtain ⟨γ, -, -, -, -, h, hL⟩ := isCrosscut_ball_iff.1 h
  have hh : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨t, -, ht⟩ := hL.subset ⟨1 / 2, Ioo_subset_Icc_self hh, rfl⟩
  refine (h _ hh).ne ?_
  rw [← ht]
  exact Complex.norm_exp_ofReal_mul_I t

/-- The crosscuts of the inside of a Jordan curve are the arcs of `Schoenflies.IsCrosscut`. -/
theorem isCrosscut_ins_iff {J L : Set ℂ} (hJ : Schoenflies.IsJordan J) :
    IsCrosscut (Schoenflies.ins J) L ↔ ∃ a b, Schoenflies.IsCrosscut J L a b := by
  have h := Schoenflies.jct_holds J hJ
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [h.2.2.2.1, h.1.interior_eq]
  exact ⟨fun ⟨γ, hγ, hL, h⟩ => ⟨⟨γ, γ.continuous, hγ, hL, γ.source, γ.target⟩, h⟩,
    fun ⟨⟨γ, hc, hγ, hL, ha, hb⟩, h⟩ => ⟨⟨⟨γ, hc⟩, ha, hb⟩, hγ, hL, h⟩⟩

/-- In the strip between the lines `re z = -1` and `re z = 1` a crosscut may lead from `1 + a i` to
`1 + b i`. -/
theorem isCrosscut_strip {a b : ℝ} (hab : a ≠ b) : IsCrosscut (Complex.re ⁻¹' Ioo (-1) 1)
    ((fun t : ℝ => (⟨1 - t * (1 - t), (1 - t) * a + t * b⟩ : ℂ)) '' Icc 0 1) := by
  have hfr : ∀ x : ℝ, (⟨1, x⟩ : ℂ) ∈ frontier (Complex.re ⁻¹' Ioo (-1) 1) := fun x => by
    rw [Complex.frontier_preimage_re, frontier_Ioo (by norm_num)]
    exact Or.inr rfl
  refine (isCrosscut_image_iff (Continuous.continuousOn ?_) fun s _ t _ h => ?_).2
    ⟨by simpa using hfr a, by simpa using hfr b, fun t ht => ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ =>
      (1 - t * (1 - t), (1 - t) * a + t * b)) (by fun_prop)
  · have h : (s - t) * (b - a) = 0 := by linear_combination congrArg Complex.im h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right fun h => hab (sub_eq_zero.1 h).symm)
  · rw [(isOpen_Ioo.preimage Complex.continuous_re).interior_eq]
    have h := mul_pos ht.1 (sub_pos.2 ht.2)
    exact ⟨by nlinarith [ht.1, ht.2], by linarith⟩

/-- A crosscut of a Jordan domain divides it into two Jordan domains, and lies on the boundary of
both. -/
theorem exists_isJordanDomain_diff {G L : Set ℂ} (hG : IsJordanDomain G) (hL : IsCrosscut G L) :
    ∃ G₁ G₂, IsJordanDomain G₁ ∧ IsJordanDomain G₂ ∧ Disjoint G₁ G₂ ∧ G \ L = G₁ ∪ G₂ ∧
      L ⊆ frontier G₁ ∧ L ⊆ frontier G₂ := by
  obtain ⟨a, b, γ, hγ, rfl, ha, hb, h⟩ := hL
  have hJ : Jordan.IsJordanCurve (frontier G) := by
    obtain ⟨δ, hδ, hr⟩ := hG.isSimpleClosedCurve_frontier
    exact ⟨δ, hδ.continuous, hδ.injective, hr⟩
  have hab : a ≠ b := fun h => zero_ne_one (hγ (γ.source.trans (h.trans γ.target.symm)))
  have hG' := JordanDomain.eq_inside_frontier hG
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs ha hb hab
  obtain ⟨hJ₁, hJ₂, hdisj, heq⟩ := Jordan.inside_eq_union_of_crosscut hJ h₁ h₂ hun hint
    (Jordan.IsArc.of_path γ hγ) fun x hx => by
      by_cases hx' : x ∈ ({a, b} : Set ℂ)
      · exact Or.inr hx'
      · exact Or.inl (hG' ▸ hG.isOpen.interior_eq ▸ h ⟨hx, hx'⟩)
  have hsimple : ∀ {J : Set ℂ}, Jordan.IsJordanCurve J → Surface.IsSimpleClosedCurve J := by
    rintro _ ⟨δ, hδ, hinj, rfl⟩
    exact ⟨δ, (hδ.isClosedEmbedding hinj).isEmbedding, rfl⟩
  refine ⟨_, _, JordanDomain.isJordanDomain_inside (hsimple hJ₁),
    JordanDomain.isJordanDomain_inside (hsimple hJ₂), hdisj, ?_, ?_, ?_⟩
  · rw [hG', heq, union_sdiff_distrib, sdiff_eq_empty.2 sdiff_subset, union_empty, sdiff_eq_left]
    exact disjoint_union_left.2 ⟨(Jordan.disjoint_inside _).mono_right subset_union_right,
      (Jordan.disjoint_inside _).mono_right subset_union_right⟩
  · rw [hJ₁.frontier_inside]
    exact subset_union_right
  · rw [hJ₂.frontier_inside]
    exact subset_union_right

end Published2.PlaneTopologyTests.Crosscut
