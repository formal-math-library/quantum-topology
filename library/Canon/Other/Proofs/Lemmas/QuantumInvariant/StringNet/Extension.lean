import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStackSpace

/-!
# Extending an annulus graph along the rays of its legs

A radial squeeze pushes an annulus graph away from one circle and straight pieces continue its legs
there to the circle. A family of such extensions is an isotopy.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

/-- The profile of an extension at the circle of radius `r₀`: a squeeze `ρ` fixing the other
circle, and on `[lam, 1]` the radius `N` of the straight piece, from `ρ r₀` back to `r₀`. -/
structure IsExtension (r₀ lam : ℝ) (ρ N : ℝ → ℝ) : Prop where
  /-- The circle is one of the annulus. -/
  circle : r₀ = 1 ∨ r₀ = 2
  /-- The straight piece takes a final part of the parameters. -/
  mem : lam ∈ Ioc (0 : ℝ) 1
  /-- The squeeze is a change of radius. -/
  radius : IsRadiusChange ρ
  /-- It fixes the other circle. -/
  other : ρ (3 - r₀) = 3 - r₀
  /-- The straight piece starts at the squeezed circle. -/
  start : N lam = ρ r₀
  /-- It ends at the circle. -/
  stop : N 1 = r₀
  /-- Its radius is continuous. -/
  cont : ContinuousOn N (Icc lam 1)
  /-- It is injective. -/
  inj : InjOn N (Icc lam 1)
  /-- Inside it stays in the open annulus. -/
  maps : ∀ t ∈ Ico lam 1, N t ∈ Ioo (1 : ℝ) 2
  /-- It avoids the squeezed annulus. -/
  avoid : ∀ t ∈ Ioc lam 1, ∀ r ∈ Ioo (1 : ℝ) 2, N t ≠ ρ r
  /-- So it does the squeezed circles. -/
  avoid_ends : ∀ t ∈ Ioo lam 1, N t ≠ ρ 1 ∧ N t ≠ ρ 2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V W : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)) (r₀ lam : ℝ)
  (ρ N : ℝ → ℝ)

open Classical in
/-- The path of an edge in the extension. -/
def extendPath (e : Fin G.numEdges) (t : ℝ) : ℂ :=
  if ‖G.edge e 1‖ = r₀ then
    radialMap ρ (G.edge e (min (t / lam) 1)) + (((N (max t lam) - ρ r₀) / r₀ : ℝ) : ℂ) * G.edge e 1
  else radialMap ρ (G.edge e t)

/-- The data of the extension. -/
@[reducible]
def extendData : GraphData (annulusValue V W) :=
  { G.toGraphData with
    vertex := fun v => radialMap ρ (G.vertex v)
    edge := extendPath G r₀ lam ρ N }

variable {G r₀ lam ρ N}

theorem exists_target_of_norm (h : IsExtension r₀ lam ρ N) {e : Fin G.numEdges}
    (he : ‖G.edge e 1‖ = r₀) :
    ∃ b, G.target e = .inr b ∧ G.edge e 1 = (annulusValue V W).point b := by
  rcases ht : G.target e with v | b
  · rw [G.edge_one, ht] at he
    obtain ⟨h1, h2⟩ := G.vertex_mem_annulus v
    simp only [Sum.elim_inl] at he
    rcases h.circle with hr | hr <;> rw [he, hr] at h1 h2 <;> linarith
  · exact ⟨b, rfl, by rw [G.edge_one, ht]; rfl⟩

theorem IsExtension.r₀_pos (h : IsExtension r₀ lam ρ N) : 0 < r₀ := by
  rcases h.circle with hr | hr <;> rw [hr] <;> norm_num

theorem IsExtension.map_Ioo (h : IsExtension r₀ lam ρ N) :
    1 ≤ ρ 1 ∧ ρ 2 ≤ 2 ∧ ∀ r ∈ Ioo (1 : ℝ) 2, ρ r ∈ Ioo (1 : ℝ) 2 := by
  have hs : ρ r₀ ∈ Icc (1 : ℝ) 2 := by
    rw [← h.start]
    rcases eq_or_lt_of_le h.mem.2 with hl | hl
    · rw [hl, h.stop]
      rcases h.circle with hr | hr <;> rw [hr] <;> norm_num
    · exact Ioo_subset_Icc_self (h.maps lam ⟨le_rfl, hl⟩)
  have key : 1 ≤ ρ 1 ∧ ρ 2 ≤ 2 := by
    have ho := h.other
    rcases h.circle with hr | hr <;> rw [hr] at hs ho <;> norm_num at ho
    · exact ⟨hs.1, ho.le⟩
    · exact ⟨ho.ge, hs.2⟩
  exact ⟨key.1, key.2, fun r hr =>
    ⟨key.1.trans_lt (h.radius.strictMono hr.1), (h.radius.strictMono hr.2).trans_le key.2⟩⟩

/-- Off the extended legs an edge is squeezed; an extended leg runs squeezed up to `lam` and then
straight. -/
theorem extendPath_cases (h : IsExtension r₀ lam ρ N) (e : Fin G.numEdges) :
    (‖G.edge e 1‖ ≠ r₀ ∧ ∀ t, extendPath G r₀ lam ρ N e t = radialMap ρ (G.edge e t)) ∨
      (‖G.edge e 1‖ = r₀ ∧
        (∀ t ∈ Icc 0 lam, extendPath G r₀ lam ρ N e t = radialMap ρ (G.edge e (t / lam))) ∧
        ∀ t ∈ Icc lam 1, extendPath G r₀ lam ρ N e t = ((N t / r₀ : ℝ) : ℂ) * G.edge e 1) := by
  classical
  by_cases he : ‖G.edge e 1‖ = r₀
  · refine .inr ⟨he, fun t ht => ?_, fun t ht => ?_⟩
    · rw [extendPath, if_pos he, max_eq_right ht.2, h.start, sub_self, zero_div,
        min_eq_left ((div_le_one h.mem.1).2 ht.2)]
      simp
    · rw [extendPath, if_pos he, max_eq_left ht.1, min_eq_right ((one_le_div h.mem.1).2 ht.1),
        radialMap, he, sub_div]
      push_cast
      ring
  · exact .inl ⟨he, fun t => if_neg he⟩

theorem div_mem (h : IsExtension r₀ lam ρ N) {t : ℝ} (ht : t ∈ Icc 0 lam) :
    t / lam ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht.1 h.mem.1.le, (div_le_one h.mem.1).2 ht.2⟩

theorem norm_straight (h : IsExtension r₀ lam ρ N) {e : Fin G.numEdges}
    (he : ‖G.edge e 1‖ = r₀) {t : ℝ} (ht : t ∈ Icc lam 1) :
    ‖((N t / r₀ : ℝ) : ℂ) * G.edge e 1‖ = N t := by
  have hN : 0 ≤ N t := by
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · rw [h.stop]; exact h.r₀_pos.le
    · linarith [(h.maps t ⟨ht.1, h1⟩).1]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hN h.r₀_pos.le),
    he, div_mul_cancel₀ _ h.r₀_pos.ne']

/-- A point inside an edge of the extension: a squeezed point of the edge or a point of the
straight piece beyond the squeeze. -/
theorem extend_point (h : IsExtension r₀ lam ρ N) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∃ s ∈ Ioc (0 : ℝ) 1, extendPath G r₀ lam ρ N e t = radialMap ρ (G.edge e s) ∧
        (s = 1 → ‖G.edge e 1‖ = r₀ ∧ t = lam) ∧
        t = (if ‖G.edge e 1‖ = r₀ then lam else 1) * s) ∨
      (‖G.edge e 1‖ = r₀ ∧ t ∈ Ioo lam 1 ∧
        extendPath G r₀ lam ρ N e t = ((N t / r₀ : ℝ) : ℂ) * G.edge e 1) := by
  rcases extendPath_cases (G := G) h e with ⟨he, hp⟩ | ⟨he, h1, h2⟩
  · exact .inl ⟨t, Ioo_subset_Ioc_self ht, hp t, fun h1 => absurd h1 ht.2.ne,
      by rw [if_neg he, one_mul]⟩
  rcases le_or_gt t lam with hl | hl
  · exact .inl ⟨t / lam, ⟨div_pos ht.1 h.mem.1, (div_le_one h.mem.1).2 hl⟩,
      h1 t ⟨ht.1.le, hl⟩, fun h1 => ⟨he, (div_eq_one_iff_eq h.mem.1.ne').1 h1⟩,
      by rw [if_pos he, mul_div_cancel₀ _ h.mem.1.ne']⟩
  · exact .inr ⟨he, ⟨hl, ht.2⟩, h2 t ⟨hl.le, ht.2.le⟩⟩

theorem straight_ne_squeezed (h : IsExtension r₀ lam ρ N) {e e' : Fin G.numEdges}
    (he : ‖G.edge e 1‖ = r₀) {t : ℝ} (ht : t ∈ Ioo lam 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((N t / r₀ : ℝ) : ℂ) * G.edge e 1 ≠ radialMap ρ (G.edge e' s) := fun e0 => by
  have hn := congrArg norm e0
  rw [norm_straight h he (Ioo_subset_Icc_self ht), norm_radialMap h.radius] at hn
  obtain ⟨h1, h2⟩ := G.edge_mem_closedAnnulus e' hs
  rcases eq_or_lt_of_le h1 with h1 | h1
  · exact (h.avoid_ends t ht).1 (h1.symm ▸ hn)
  rcases eq_or_lt_of_le h2 with h2 | h2
  · exact (h.avoid_ends t ht).2 (h2 ▸ hn)
  exact h.avoid t (Ioo_subset_Ioc_self ht) _ ⟨h1, h2⟩ hn

theorem extend_inj (h : IsExtension r₀ lam ρ N) {e e' : Fin G.numEdges} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (he : extendPath G r₀ lam ρ N e t = extendPath G r₀ lam ρ N e' t') : e = e' ∧ t = t' := by
  have htgt : ∀ {e : Fin G.numEdges}, ‖G.edge e 1‖ = r₀ → ∃ b, G.target e = .inr b :=
    fun hh => let ⟨b, hb, _⟩ := exists_target_of_norm h hh; ⟨b, hb⟩
  rcases extend_point (G := G) h e ht with ⟨s, hs, hp, hl, hts⟩ | ⟨hr, htl, hp⟩ <;>
    rcases extend_point (G := G) h e' ht' with ⟨s', hs', hp', hl', hts'⟩ | ⟨hr', htl', hp'⟩ <;>
    rw [hp, hp'] at he
  · obtain ⟨rfl, rfl⟩ := G.edge_inj hs hs' (fun h1 => htgt (hl h1).1)
      (fun h1 => htgt (hl' h1).1) (radialMap_injective h.radius he)
    exact ⟨rfl, hts.trans hts'.symm⟩
  · exact absurd he.symm (straight_ne_squeezed h hr' htl' (Ioc_subset_Icc_self hs))
  · exact absurd he (straight_ne_squeezed h hr htl (Ioc_subset_Icc_self hs'))
  · have hn := congrArg norm he
    rw [norm_straight h hr (Ioo_subset_Icc_self htl),
      norm_straight h hr' (Ioo_subset_Icc_self htl')] at hn
    obtain rfl := h.inj (Ioo_subset_Icc_self htl) (Ioo_subset_Icc_self htl') hn
    have hN : ((N t / r₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (div_ne_zero (by linarith [(h.maps t ⟨htl.1.le, htl.2⟩).1]) h.r₀_pos.ne')
    obtain ⟨b, hb, hbp⟩ := exists_target_of_norm h hr
    obtain ⟨b', hb', hbp'⟩ := exists_target_of_norm h hr'
    have := (annulusValue V W).point_injective
      (hbp.symm.trans ((mul_left_cancel₀ hN he).trans hbp'))
    subst this
    exact ⟨(G.existsUnique_leg b).unique hb hb', rfl⟩

variable [PivotalCategory C] (G)

/-- The extension as a coloured graph. -/
@[reducible]
def extendGraph (h : IsExtension r₀ lam ρ N) :
    ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) where
  toGraphData := extendData G r₀ lam ρ N
  vertex_injective := (radialMap_injective h.radius).comp G.vertex_injective
  continuousOn_edge e := by
    classical
    unfold extendData extendPath
    by_cases he : ‖G.edge e 1‖ = r₀
    · simp only [if_pos he]
      refine ((continuous_radialMap h.radius).comp_continuousOn ?_).add
        ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
      · exact (G.continuousOn_edge e).comp (by fun_prop) fun t ht =>
          ⟨le_min (div_nonneg ht.1 h.mem.1.le) zero_le_one, min_le_right _ _⟩
      · exact ((h.cont.comp (by fun_prop) fun t ht =>
          ⟨le_max_right _ _, max_le ht.2 h.mem.2⟩).sub continuousOn_const).div_const _
    · simp only [if_neg he]
      exact (continuous_radialMap h.radius).comp_continuousOn (G.continuousOn_edge e)
  edge_zero e := by
    show extendPath G r₀ lam ρ N e 0 = radialMap ρ _
    rcases extendPath_cases (G := G) h e with ⟨-, hp⟩ | ⟨-, h1, -⟩
    · rw [hp, G.edge_zero]
    · rw [h1 0 ⟨le_rfl, h.mem.1.le⟩, zero_div, G.edge_zero]
  edge_one e := by
    show extendPath G r₀ lam ρ N e 1 = Sum.elim _ _ (G.target e)
    rcases extendPath_cases (G := G) h e with ⟨he, hp⟩ | ⟨he, -, h2⟩
    · rw [hp, G.edge_one]
      rcases ht : G.target e with v | b
      · rfl
      · rw [G.edge_one, ht] at he
        simp only [Sum.elim_inr] at he ⊢
        have ho := h.other
        refine (radialMap_congr (g := id) ?_).trans (radialMap_id _)
        rcases norm_annulusValue_point b with ⟨hn, -⟩ | ⟨hn, -⟩ <;> rw [hn] at he ⊢ <;>
          rcases h.circle with hr | hr <;> rw [hr] at he ho <;>
          first
            | exact absurd rfl he
            | (norm_num at ho ⊢; exact ho)
    · obtain ⟨b, hb, hbp⟩ := exists_target_of_norm h he
      rw [h2 1 ⟨h.mem.2, le_rfl⟩, h.stop, div_self h.r₀_pos.ne', hb, hbp]
      simp
  edge_injOn e a ha b hb he := (extend_inj h ha hb he).2
  edge_mem e t ht := by
    obtain ⟨-, -, hIoo⟩ := h.map_Ioo
    show extendPath G r₀ lam ρ N e t ∈ _
    refine ⟨⟨?_, (SurfaceOrientation.isPositiveAt_plane (by fun_prop)
      (isPlaneOrientationPreservingAt_id _)).1⟩, ?_⟩
    all_goals
      rcases extend_point (G := G) h e ht with ⟨s, hs, hp, hl, -⟩ | ⟨hr, htl, hp⟩ <;> rw [hp]
    · show 1 < ‖_‖ ∧ ‖_‖ < 2
      rw [norm_radialMap h.radius]
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · rw [(hl rfl).1, ← h.start]
        exact h.maps lam ⟨le_rfl, (hl rfl).2 ▸ ht.2⟩
      · exact hIoo _ (G.edge_mem_annulus e ⟨hs.1.le, h1⟩)
    · show 1 < ‖_‖ ∧ ‖_‖ < 2
      rw [norm_straight h hr (Ioo_subset_Icc_self htl)]
      exact h.maps t ⟨htl.1.le, htl.2⟩
    · rintro (⟨v, hv⟩ | ⟨b, hb⟩)
      · have := radialMap_injective h.radius hv
        rcases eq_or_lt_of_le hs.2 with rfl | h1
        · obtain ⟨h1, h2⟩ := G.vertex_mem_annulus v
          rw [this, (hl rfl).1] at h1 h2
          rcases h.circle with hr | hr <;> linarith
        · exact (G.edge_mem e s ⟨hs.1, h1⟩).2 (Or.inl ⟨v, this⟩)
      · have hn : ‖(annulusValue V W).point b‖ = ρ ‖G.edge e s‖ := by
          rw [hb, norm_radialMap h.radius]
        have hin : ρ ‖G.edge e s‖ ∈ Ioo (1 : ℝ) 2 := by
          rcases eq_or_lt_of_le hs.2 with rfl | h1
          · rw [(hl rfl).1, ← h.start]
            exact h.maps lam ⟨le_rfl, (hl rfl).2 ▸ ht.2⟩
          · exact hIoo _ (G.edge_mem_annulus e ⟨hs.1.le, h1⟩)
        rcases norm_annulusValue_point b with ⟨hb', -⟩ | ⟨hb', -⟩ <;> rw [hb'] at hn <;>
          linarith [hin.1, hin.2]
    · rintro (⟨v, hv⟩ | ⟨b, hb⟩)
      · have hn : ρ ‖G.vertex v‖ = N t := by
          rw [← norm_radialMap h.radius, show radialMap ρ (G.vertex v) = _ from hv,
            norm_straight h hr (Ioo_subset_Icc_self htl)]
        exact h.avoid t (Ioo_subset_Ioc_self htl) _ (G.vertex_mem_annulus v) hn.symm
      · have hn := norm_straight h hr (Ioo_subset_Icc_self htl)
        rw [← hb] at hn
        have hin := h.maps t ⟨htl.1.le, htl.2⟩
        rcases norm_annulusValue_point b with ⟨hb', -⟩ | ⟨hb', -⟩ <;> rw [hb'] at hn <;>
          linarith [hin.1, hin.2]
  edge_disjoint e e' hne t ht t' ht' he := hne (extend_inj h ht ht' he).1
  existsUnique_leg := G.existsUnique_leg
  leg_colour := G.leg_colour
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v := by
    classical
    obtain ⟨q, hq, ⟨z, hz, hze⟩, hp⟩ := G.star v
    obtain ⟨h1, h2, -⟩ := h.map_Ioo
    refine ⟨radialMap ρ ∘ q, hq.radial h.radius h1 h2, ⟨z, hz, congrArg (radialMap ρ) hze⟩, ?_⟩
    exact ({ vertexMap := id, edgeMap := id
             scale := fun e => if ‖G.edge e 1‖ = r₀ then lam else 1
             scale_mem := fun e => by split_ifs; exacts [h.mem, ⟨one_pos, le_rfl⟩]
             scale_end := fun e w hw => if_neg fun hr => by
               obtain ⟨b, hb, -⟩ := exists_target_of_norm h hr
               simp [hw] at hb
             vertex_eq := fun _ => rfl
             edge_eq := fun e t ht => by
               show extendPath G r₀ lam ρ N e _ = _
               rcases extendPath_cases (G := G) h e with ⟨he, hp⟩ | ⟨he, h1, -⟩
               · rw [if_neg he, one_mul, hp]
               · rw [if_pos he, h1 _ ⟨mul_nonneg h.mem.1.le ht.1,
                   mul_le_of_le_one_right h.mem.1.le ht.2⟩, mul_div_cancel_left₀ _ h.mem.1.ne']
             colour_eq := fun _ => rfl
             halfEdges_eq := fun _ => by simp
             vertexColour_eq := fun _ => ⟨rfl, by simp⟩
             vertex_cover := fun v _ => ⟨v, rfl⟩
             edge_cover := fun e t ht hm => by
               show ∃ e', ∃ s ∈ Icc (0 : ℝ) 1, extendPath G r₀ lam ρ N e t = _
               rcases extendPath_cases (G := G) h e with ⟨-, hp⟩ | ⟨he, h1, h2⟩
               · exact ⟨e, t, ht, hp t⟩
               rcases le_or_gt t lam with hl | hl
               · exact ⟨e, t / lam, div_mem h ⟨ht.1, hl⟩, h1 t ⟨ht.1, hl⟩⟩
               · exfalso
                 obtain ⟨w, hw, hwe⟩ := hm
                 have hn := congrArg norm (hwe.trans (h2 t ⟨hl.le, ht.2⟩))
                 rw [norm_straight h he ⟨hl.le, ht.2⟩, norm_radialMap h.radius] at hn
                 exact h.avoid t ⟨hl, ht.2⟩ _ hw hn.symm } :
      G.toGraphData.PartMap (extendData G r₀ lam ρ N) (radialMap ρ) annulus).presents
      (radialMap_injective h.radius)
      (fun v a ha hd => by have := (G.mem_halfEdges v a).1 ha; rwa [hd] at this)
      (fun w hw => (hq.mapsTo hw).1) hp

/-- The extension by nothing is the graph. -/
theorem extendGraph_one (h : IsExtension r₀ 1 ρ N) (hρ : ∀ r ∈ Icc (1 : ℝ) 2, ρ r = r) :
    Nonempty (G.toGraphData.Reindexing (extendGraph G h).toGraphData) := by
  refine ⟨⟨Equiv.refl _, Equiv.refl _, fun v => ?_, fun e t ht => ?_, fun _ => rfl,
    fun _ => by simp, fun _ => ⟨rfl, by simp⟩⟩⟩
  · exact (radialMap_congr (g := id) (hρ _ (Ioo_subset_Icc_self
      (G.vertex_mem_annulus v)))).trans (radialMap_id _)
  · show extendPath G r₀ 1 ρ N e t = _
    have hid : ∀ s ∈ Icc (0 : ℝ) 1, radialMap ρ (G.edge e s) = G.edge e s := fun s hs =>
      (radialMap_congr (g := id) (hρ _ (G.edge_mem_closedAnnulus e hs))).trans (radialMap_id _)
    rcases extendPath_cases (G := G) h e with ⟨-, hp⟩ | ⟨-, h1, -⟩
    · rw [hp, hid t ht]
    · rw [h1 t ht, div_one, hid t ht]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A continuous family of extensions is an isotopy. -/
theorem toSpace_extendGraph_eq {lamT : ℝ → ℝ} {ρT NT : ℝ → ℝ → ℝ}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsExtension r₀ (lamT τ) (ρT τ) (NT τ))
    (hlam : ContinuousOn lamT (Icc 0 1))
    (hρ : Continuous fun x : ℝ × ℂ => radialMap (ρT x.1) x.2)
    (hρ₀ : Continuous fun τ => ρT τ r₀) (hN : Continuous fun x : ℝ × ℝ => NT x.1 x.2) :
    toSpace k _ _ _ (extendGraph G (h 0 (left_mem_Icc.2 zero_le_one))) =
      toSpace k _ _ _ (extendGraph G (h 1 (right_mem_Icc.2 zero_le_one))) := by
  classical
  refine ColouredGraph.IsIsotopic.toSpace_eq k ⟨fun τ v => radialMap (ρT τ) (G.vertex v),
    fun τ => extendPath G r₀ (lamT τ) (ρT τ) (NT τ), fun v => ?_, fun e => ?_, ⟨rfl, rfl⟩,
    fun τ hτ => ⟨extendGraph G (h τ hτ), rfl⟩, rfl⟩
  · have hg : Continuous fun τ : ℝ => (τ, G.vertex v) := continuous_id.prodMk continuous_const
    exact (hρ.comp hg).continuousOn
  · unfold extendPath
    by_cases he : ‖G.edge e 1‖ = r₀
    · simp only [if_pos he]
      refine ((hρ.comp_continuousOn (continuous_fst.continuousOn.prodMk
        ((G.continuousOn_edge e).comp (f := fun x : ℝ × ℝ => min (x.2 / lamT x.1) 1) ?_
          fun x hx => ?_)))).add
        ((Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const)
      · exact (continuous_snd.continuousOn.div (hlam.comp continuous_fst.continuousOn
          fun x hx => hx.1) fun x hx => (h x.1 hx.1).mem.1.ne').inf continuousOn_const
      · exact ⟨le_min (div_nonneg hx.2.1 (h x.1 hx.1).mem.1.le) zero_le_one, min_le_right _ _⟩
      · refine ((hN.comp_continuousOn (f := fun x : ℝ × ℝ => (x.1, max x.2 (lamT x.1)))
          (continuous_fst.continuousOn.prodMk ?_)).sub
          (hρ₀.comp_continuousOn continuous_fst.continuousOn)).div_const _
        exact continuous_snd.continuousOn.sup
          (hlam.comp continuous_fst.continuousOn fun x hx => hx.1)
    · simp only [if_neg he]
      exact hρ.comp_continuousOn (continuous_fst.continuousOn.prodMk
        ((G.continuousOn_edge e).comp continuous_snd.continuousOn fun x hx => hx.2))

end Canon.StringNet
