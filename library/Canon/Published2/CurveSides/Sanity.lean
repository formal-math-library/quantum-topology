/-
Tests for the two sides of a separating curve.
-/
import Canon.Published2.CurveSides
import Canon.Surface.HumphriesSystem
import Canon.Lemmas.Links2.Surface.Collar

/-!
# Tests for `Published2.CurveSides.AreSides`

The sides of the core of an infinite annulus are its two halves, those of the unit circle of the
plane are the exterior and the open disc.  A non-separating curve, such as a meridian of the
torus, has no sides, and neither has a curve that misses a component of the surface.

The sides are determined by the curve up to their order, and each has the curve as its frontier.
-/

namespace Published2.CurveSides.Sanity

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {C U V : Set X}

/-! ### Examples -/

/-- Example: the core of the infinite annulus `Circle × ℝ` has the upper and the lower half as its
sides. -/
theorem areSides_core :
    AreSides {p : Circle × ℝ | p.2 = 0} {p | 0 < p.2} {p | p.2 < 0} where
  isOpen_left := isOpen_lt continuous_const continuous_snd
  isOpen_right := isOpen_lt continuous_snd continuous_const
  isConnected_left := by
    have : {p : Circle × ℝ | 0 < p.2} = univ ×ˢ Ioi 0 := by ext; simp
    exact this ▸ isConnected_univ.prod isConnected_Ioi
  isConnected_right := by
    have : {p : Circle × ℝ | p.2 < 0} = univ ×ˢ Iio 0 := by ext; simp
    exact this ▸ isConnected_univ.prod isConnected_Iio
  disjoint := Set.disjoint_left.2 fun p (h : 0 < p.2) (h' : p.2 < 0) => lt_asymm h h'
  union_eq := by
    ext p
    exact ⟨fun h => h.elim (fun h => ne_of_gt h) fun h => ne_of_lt h,
      fun h => (lt_or_gt_of_ne h).symm⟩
  exists_collar := ⟨id, .id, image_id _, (image_id _).le, (image_id _).le⟩

/-- Example: the unit circle of the plane has the exterior and the open unit disc as its sides. -/
theorem areSides_unitCircle :
    AreSides (Metric.sphere (0 : ℂ) 1) {z | 1 < ‖z‖} (Metric.ball 0 1) := by
  obtain ⟨f, hf, hC, hU, hV⟩ := Collar.exists_collar_unitCircle
  refine ⟨isOpen_lt continuous_const continuous_norm, Metric.isOpen_ball,
    hU ▸ areSides_core.isConnected_left.image _ hf.continuous.continuousOn,
    (convex_ball 0 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩,
    Set.disjoint_left.2 fun z (h : 1 < ‖z‖) h' => lt_asymm h (mem_ball_zero_iff.1 h'),
    ?_, f, hf, hC, hU.le, hV⟩
  ext z
  rw [mem_compl_iff, mem_sphere_zero_iff_norm, mem_union, mem_ball_zero_iff]
  exact or_comm.trans ne_iff_lt_or_gt.symm

/-! ### Properties -/

/-- The order of the two sides does not matter. -/
theorem _root_.Published2.CurveSides.AreSides.symm (h : AreSides C U V) : AreSides C V U where
  isOpen_left := h.isOpen_right
  isOpen_right := h.isOpen_left
  isConnected_left := h.isConnected_right
  isConnected_right := h.isConnected_left
  disjoint := h.disjoint.symm
  union_eq := (union_comm V U).trans h.union_eq
  exists_collar := by
    obtain ⟨f, hf, hC, hU, hV⟩ := h.exists_collar
    let r : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
    refine ⟨f ∘ r, hf.comp r.isOpenEmbedding, ?_, ?_, ?_⟩
    · rw [← hC, image_comp]
      congr 1
      ext p
      exact ⟨by rintro ⟨q, hq, rfl⟩; exact neg_eq_zero.2 hq,
        fun hp => ⟨r p, neg_eq_zero.2 hp, Prod.ext rfl (neg_neg p.2)⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hV ⟨r p, show -p.2 < 0 from neg_lt_zero.2 hp, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hU ⟨r p, show 0 < -p.2 from neg_pos.2 hp, rfl⟩

/-- A homeomorphism carries the sides of a curve to the sides of its image. -/
theorem _root_.Published2.CurveSides.AreSides.image (h : AreSides C U V) (e : X ≃ₜ Y) :
    AreSides (e '' C) (e '' U) (e '' V) where
  isOpen_left := e.isOpenMap _ h.isOpen_left
  isOpen_right := e.isOpenMap _ h.isOpen_right
  isConnected_left := h.isConnected_left.image _ e.continuous.continuousOn
  isConnected_right := h.isConnected_right.image _ e.continuous.continuousOn
  disjoint := (disjoint_image_iff e.injective).2 h.disjoint
  union_eq := by rw [← image_union, h.union_eq, image_compl_eq e.bijective]
  exists_collar := by
    obtain ⟨f, hf, hC, hU, hV⟩ := h.exists_collar
    refine ⟨e ∘ f, e.isOpenEmbedding.comp hf, ?_, ?_, ?_⟩
    · rw [image_comp, hC]
    · rw [image_comp]; exact image_mono hU
    · rw [image_comp]; exact image_mono hV

/-- A curve with two sides is a simple closed curve. -/
theorem _root_.Published2.CurveSides.AreSides.isSimpleClosedCurve (h : AreSides C U V) :
    Surface.IsSimpleClosedCurve C := by
  obtain ⟨f, hf, rfl, -⟩ := h.exists_collar
  refine ⟨fun a => f (a, 0), hf.isEmbedding.comp (isEmbedding_prodMkLeft 0), ?_⟩
  ext x
  exact ⟨fun ⟨a, ha⟩ => ⟨(a, 0), rfl, ha⟩, fun ⟨p, hp, hx⟩ => ⟨p.1, by rw [← hx, ← hp]⟩⟩

/-- The curve is the frontier of its first side. -/
theorem _root_.Published2.CurveSides.AreSides.frontier_left (h : AreSides C U V) :
    frontier U = C := by
  rw [h.isOpen_left.frontier_eq]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨?_, fun hU => ?_⟩
  · by_contra hC
    exact (h.union_eq ▸ hC : x ∈ U ∪ V).elim hx.2
      (Set.disjoint_left.1 (h.disjoint.closure_left h.isOpen_right) hx.1)
  · obtain ⟨f, hf, rfl, hfU, -⟩ := h.exists_collar
    obtain ⟨p, hp, rfl⟩ := hx
    refine closure_mono hfU (image_closure_subset_closure_image hf.continuous ⟨p, ?_, rfl⟩)
    have : {p : Circle × ℝ | 0 < p.2} = univ ×ˢ Ioi 0 := by ext; simp
    rw [this, closure_prod_eq, closure_Ioi]
    exact ⟨subset_closure trivial, hp.ge⟩
  · exact (h.union_eq ▸ Or.inl hU : x ∈ Cᶜ) hx

/-- The curve is the frontier of its second side. -/
theorem _root_.Published2.CurveSides.AreSides.frontier_right (h : AreSides C U V) :
    frontier V = C :=
  h.symm.frontier_left

private theorem eq_of_subset {U' V' : Set X} (h : AreSides C U V) (h' : AreSides C U' V')
    (hU : U' ⊆ U) : U' = U ∧ V' = V := by
  have hs : U ∪ V = U' ∪ V' := h.union_eq.trans h'.union_eq.symm
  have hV : V ⊆ V' := (h.isConnected_right.isPreconnected.subset_or_subset h'.isOpen_left
    h'.isOpen_right h'.disjoint (hs ▸ subset_union_right)).resolve_left fun hV =>
      h.isConnected_right.nonempty.ne_empty (h.disjoint.eq_bot_of_ge (hV.trans hU))
  have hU' : U ⊆ U' := (h.isConnected_left.isPreconnected.subset_or_subset h'.isOpen_left
    h'.isOpen_right h'.disjoint (hs ▸ subset_union_left)).resolve_right fun hU' =>
      h'.isConnected_left.nonempty.ne_empty (h'.disjoint.eq_bot_of_le (hU.trans hU'))
  refine ⟨hU.antisymm hU', Subset.antisymm (fun x hx => ?_) hV⟩
  exact (hs ▸ Or.inr hx : x ∈ U ∪ V).resolve_left fun hxU =>
    Set.disjoint_left.1 h'.disjoint (hU' hxU) hx

/-- A curve has only one pair of sides. -/
theorem _root_.Published2.CurveSides.AreSides.unique {U' V' : Set X} (h : AreSides C U V)
    (h' : AreSides C U' V') : U' = U ∧ V' = V ∨ U' = V ∧ V' = U := by
  have hs : U' ⊆ U ∪ V := h.union_eq ▸ h'.union_eq ▸ subset_union_left
  exact (h'.isConnected_left.isPreconnected.subset_or_subset h.isOpen_left h.isOpen_right
    h.disjoint hs).imp (eq_of_subset h h') (eq_of_subset h.symm h')

/-! ### Curves without sides -/

/-- A curve with two sides separates. -/
theorem _root_.Published2.CurveSides.AreSides.not_isPreconnected_compl (h : AreSides C U V) :
    ¬ IsPreconnected Cᶜ := by
  intro hC
  obtain ⟨x, -, hx⟩ := hC U V h.isOpen_left h.isOpen_right h.union_eq.ge
    (by rw [← h.union_eq, union_inter_cancel_left]; exact h.isConnected_left.nonempty)
    (by rw [← h.union_eq, union_inter_cancel_right]; exact h.isConnected_right.nonempty)
  exact Set.disjoint_left.1 h.disjoint hx.1 hx.2

/-- A non-separating curve has no sides. -/
theorem not_areSides_of_isNonseparatingCurve (hC : Surface.IsNonseparatingCurve C) :
    ¬ AreSides C U V :=
  fun h => h.not_isPreconnected_compl hC.2.isPreconnected

/-- Example: a meridian of the torus has no sides. -/
theorem not_areSides_torus_meridian (U V : Set (Circle × Circle)) :
    ¬ AreSides {p | p.2 = 1} U V :=
  fun h => h.not_isPreconnected_compl Surface.isConnected_compl_torus_meridian.isPreconnected

/-- A curve that misses a component of the surface has no sides. -/
theorem not_areSides_of_isClopen {K : Set X} (hK : IsClopen K) (hne : K.Nonempty)
    (hC : Disjoint K C) : ¬ AreSides C U V := by
  have key : ∀ {U V : Set X}, AreSides C U V → ∀ x ∈ K, x ∉ U := fun h x hx hxU => by
    have hUK := h.isConnected_left.isPreconnected.subset_isClopen hK ⟨x, hxU, hx⟩
    obtain ⟨γ, -, hγ⟩ := h.isSimpleClosedCurve
    have h1 : γ 1 ∈ C := hγ ▸ mem_range_self 1
    exact Set.disjoint_left.1 hC (closure_minimal hUK hK.isClosed
      (frontier_subset_closure (h.frontier_left.symm ▸ h1))) h1
  intro h
  obtain ⟨x, hx⟩ := hne
  exact (h.union_eq ▸ Set.disjoint_left.1 hC hx : x ∈ U ∪ V).elim (key h x hx) (key h.symm x hx)

/-- Example: a circle in the first of two planes has no sides, because there are three regions. -/
theorem not_areSides_two_planes (U V : Set (ℂ ⊕ ℂ)) :
    ¬ AreSides (Sum.inl '' Metric.sphere (0 : ℂ) 1) U V :=
  not_areSides_of_isClopen isClopen_range_inr (range_nonempty _)
    (isCompl_range_inl_range_inr.disjoint.symm.mono_right (image_subset_range _ _))

/-- Example: a meridian of the first of two tori has no sides, although there are two regions. -/
theorem not_areSides_two_tori (U V : Set (Circle × Circle ⊕ Circle × Circle)) :
    ¬ AreSides (Sum.inl '' {p | p.2 = 1}) U V :=
  not_areSides_of_isClopen isClopen_range_inr (range_nonempty _)
    (isCompl_range_inl_range_inr.disjoint.symm.mono_right (image_subset_range _ _))

end Published2.CurveSides.Sanity
