import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStack
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PartMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Shear
import Canon.Other.Proofs.QuantumInvariant.StringNet.IdentityStrands

/-!
# The straight strands form a coloured graph

A narrow box around the ray through one point of a boundary value misses the other rays, and in it
each strand with its vertex is the picture of a two-valent vertex.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe v u

/-- The coordinates along the line through `0` and `a`, from the point at `c`. -/
def chainFrame (a : ℂ) (c : ℝ) (z : ℂ) : ℂ := a * (c + z)

/-- The coordinates along a line are injective. -/
theorem chainFrame_injective {a : ℂ} {c : ℝ} (ha : a ≠ 0) : Injective (chainFrame a c) :=
  fun _ _ h => add_left_cancel (mul_left_cancel₀ ha h)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A narrow box around the ray of a point of a boundary value meets no other ray, and this one on
its line alone. -/
theorem exists_tube (V : BoundaryValue Circle C) (x : Fin V.size) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ ∀ c : ℝ, 6 / 5 ≤ c → ∀ w : ℂ, |w.re| ≤ 1 / 5 → |w.im| ≤ δ →
      ∀ (y : Fin V.size) (r : ℝ), 0 ≤ r →
        chainFrame (V.point x) c w = (r : ℂ) * (V.point y : ℂ) → y = x ∧ w.im = 0 := by
  classical
  let q : Fin V.size → ℂ := fun y => (V.point y : ℂ) / (V.point x : ℂ)
  let T : Finset ℝ := insert (1 / 5) ((Finset.univ.filter fun y => (q y).im ≠ 0).image
    fun y => |(q y).im|)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < T.min' hT := by
    rcases Finset.mem_insert.1 (Finset.min'_mem T hT) with h | h
    · rw [h]; norm_num
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h
      rw [← he]
      exact abs_pos.2 (Finset.mem_filter.1 hy).2
  refine ⟨T.min' hT / 2, by linarith, by
    linarith [T.min'_le (1 / 5) (Finset.mem_insert_self _ _)], fun c hc w hw hw' y r hr he => ?_⟩
  have hq : (c : ℂ) + w = (r : ℂ) * q y := by
    apply mul_left_cancel₀ (Circle.coe_ne_zero (V.point x))
    rw [← chainFrame, he]
    simp only [q]
    rw [mul_left_comm, mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  have hnq : ‖q y‖ = 1 := by simp [q, Circle.norm_coe]
  have hre : c + w.re = r * (q y).re := by simpa using congrArg Complex.re hq
  have him : w.im = r * (q y).im := by simpa using congrArg Complex.im hq
  have hr1 : 1 ≤ r := by
    have := Complex.abs_re_le_norm (q y)
    rw [hnq] at this
    nlinarith [abs_le.1 hw, abs_le.1 this]
  have h0 : (q y).im = 0 := by
    by_contra hne
    have := T.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun y => |(q y).im|)
        (Finset.mem_filter.2 ⟨Finset.mem_univ y, hne⟩)))
    rw [him, abs_mul, abs_of_nonneg hr] at hw'
    nlinarith
  refine ⟨?_, by rw [him, h0, mul_zero]⟩
  have h1 : (q y).re = 1 := by
    have h := Complex.sq_norm (q y)
    rw [hnq, Complex.normSq_apply, h0] at h
    rcases mul_self_eq_one_iff.1 (show (q y).re * (q y).re = 1 by linarith) with h | h
    · exact h
    · exfalso; rw [h] at hre; linarith [abs_le.1 hw]
  refine V.point_injective (Circle.ext ?_)
  have : q y = 1 := Complex.ext (by simpa using h1) (by simpa using h0)
  exact (div_eq_one_iff_eq (Circle.coe_ne_zero _)).1 this

variable [PivotalCategory C] (V : BoundaryValue Circle C)

namespace Strands

/-- The number of the vertex on a strand. -/
def middle : Fin V.size ≃ Fin (identityData V).numVertices := Fintype.equivFin _

/-- The number of half of a strand: inner for `true`. -/
def half : Fin V.size × Bool ≃ Fin (identityData V).numEdges := Fintype.equivFin _

@[simp]
theorem vertex_middle (x : Fin V.size) :
    (identityData V).vertex (middle V x) = annulusPoint (V.point x) (1 / 2) := by
  simp only [identityData, GraphData.ofFintype, middle]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem edge_half (e : Fin V.size × Bool) (t : ℝ) : (identityData V).edge (half V e) t =
    annulusPoint (V.point e.1) (cond e.2 ((1 + t) / 2) ((1 - t) / 2)) := by
  simp only [identityData, GraphData.ofFintype, half]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem colour_half (e : Fin V.size × Bool) :
    (identityData V).colour (half V e) = cond e.2 (V.colour e.1)ᘁ (V.colour e.1) := by
  simp only [identityData, GraphData.ofFintype, half]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem source_half (e : Fin V.size × Bool) :
    (identityData V).source (half V e) = middle V e.1 := by
  simp only [identityData, GraphData.ofFintype, half, middle]
  erw [Equiv.symm_apply_apply]
  rfl

@[simp]
theorem target_half (e : Fin V.size × Bool) : (identityData V).target (half V e) =
    .inr ((annulusEnd V V).symm (cond e.2 (.inl e.1) (.inr e.1))) := by
  simp only [identityData, GraphData.ofFintype, half]
  erw [Equiv.symm_apply_apply]
  all_goals rfl

@[simp]
theorem halfEdges_middle (x : Fin V.size) : (identityData V).halfEdges (middle V x) =
    [(half V (x, true), true), (half V (x, false), true)] := by
  simp only [identityData, GraphData.ofFintype, half, middle]
  erw [Equiv.symm_apply_apply]
  rfl

theorem vertexColour_middle (x : Fin V.size) :
    ∃ he : (identityData V).ends (middle V x) = [((V.colour x)ᘁ, true), (V.colour x, true)],
      (identityData V).vertexColour (middle V x) ≫ eqToHom (congrArg (endsObject id) he) =
        strandColour (V.colour x) := by
  refine ⟨by simp [GraphData.ends], eq_of_heq ((comp_eqToHom_heq _ _).trans ?_)⟩
  simp only [identityData, middle, GraphData.ofFintype]
  exact (comp_eqToHom_heq _ _).trans
    (congr_arg_heq (fun x => strandColour (V.colour x)) ((Fintype.equivFin _).symm_apply_apply x))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] in
theorem norm_height (x : Fin V.size) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖annulusPoint (V.point x) (cond b ((1 + t) / 2) ((1 - t) / 2))‖ =
      cond b ((3 - t) / 2) ((3 + t) / 2) := by
  cases b <;> simp only [cond_true, cond_false] <;>
    rw [norm_annulusPoint _ (by linarith [ht.1, ht.2])] <;> ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C] in
theorem point_inj {x y : Fin V.size} {r r' : ℝ} (hr : r < 2) (hr' : r' < 2)
    (h : annulusPoint (V.point x) r = annulusPoint (V.point y) r') : x = y ∧ r = r' := by
  have hn := congrArg norm h
  rw [norm_annulusPoint _ hr.le, norm_annulusPoint _ hr'.le] at hn
  obtain rfl : r = r' := by linarith
  exact ⟨V.point_injective (annulusPoint_injective hr h), rfl⟩

end Strands

open Strands in
/-- The straight strands of a boundary value as a coloured graph. -/
def identityGraph : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V V) where
  toGraphData := identityData V
  vertex_injective v w h := by
    obtain ⟨x, rfl⟩ := (middle V).surjective v
    obtain ⟨y, rfl⟩ := (middle V).surjective w
    simp only [vertex_middle] at h
    rw [(point_inj V (by norm_num) (by norm_num) h).1]
  continuousOn_edge e := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    refine Continuous.continuousOn ?_
    simp only [funext (edge_half V (x, b))]
    unfold annulusPoint
    cases b <;> simp only [cond_true, cond_false] <;> fun_prop
  edge_zero e := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    cases b <;> simp
  edge_one e := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    rw [edge_half, target_half, Sum.elim_inr, annulusValue_point]
    cases b <;> norm_num
  edge_injOn e := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    intro t ht t' ht' h
    simp only [edge_half] at h
    have := (point_inj V (by cases b <;> simp <;> linarith [ht.1, ht.2])
      (by cases b <;> simp <;> linarith [ht'.1, ht'.2]) h).2
    cases b <;> simp at this <;> linarith
  edge_mem e t ht := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    rw [edge_half]
    have hn := norm_height V x b (Ioo_subset_Icc_self ht)
    refine ⟨⟨?_, (SurfaceOrientation.isPositiveAt_plane (by fun_prop)
      (isPlaneOrientationPreservingAt_id _)).1⟩, ?_⟩
    · show 1 < ‖_‖ ∧ ‖_‖ < 2
      rw [hn]
      cases b <;> simp only [cond_true, cond_false] <;> constructor <;> linarith [ht.1, ht.2]
    rintro (⟨v, hv⟩ | ⟨p, hp⟩)
    · obtain ⟨y, rfl⟩ := (middle V).surjective v
      have := congrArg norm hv
      rw [vertex_middle, hn, norm_annulusPoint _ (by norm_num)] at this
      cases b <;> simp only [cond_true, cond_false] at this <;> linarith [ht.1]
    · rcases norm_annulusValue_point p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hp, hn] at h <;>
        cases b <;> simp only [cond_true, cond_false] at h <;> linarith [ht.1, ht.2]
  edge_disjoint e e' hne t ht t' ht' h := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    obtain ⟨⟨x', b'⟩, rfl⟩ := (half V).surjective e'
    simp only [edge_half] at h
    obtain ⟨rfl, hr⟩ := point_inj V (by cases b <;> simp <;> linarith [ht.1, ht.2])
      (by cases b' <;> simp <;> linarith [ht'.1, ht'.2]) h
    cases b <;> cases b' <;> first
      | exact hne rfl
      | (simp at hr; linarith [ht.1, ht'.1])
  existsUnique_leg p := by
    obtain ⟨y, rfl⟩ := (annulusEnd V V).symm.surjective p
    refine ⟨half V (y.elim (fun x => (x, true)) fun x => (x, false)), ?_, fun e he => ?_⟩
    · cases y <;> simp
    · obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
      simp only [target_half, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq] at he
      subst he
      cases b <;> rfl
  leg_colour e p h := by
    obtain ⟨⟨x, b⟩, rfl⟩ := (half V).surjective e
    simp only [target_half, Sum.inr.injEq] at h
    subst h
    cases b <;> simp
  nodup_halfEdges v := by
    obtain ⟨x, rfl⟩ := (middle V).surjective v
    simp
  mem_halfEdges v a := by
    obtain ⟨e, d⟩ := a
    obtain ⟨x, rfl⟩ := (middle V).surjective v
    obtain ⟨⟨y, b⟩, rfl⟩ := (half V).surjective e
    cases d <;> cases b <;> simp [eq_comm]
  star v := by
    obtain ⟨x, rfl⟩ := (middle V).surjective v
    obtain ⟨δ, hδ, hδ', htube⟩ := exists_tube V x
    obtain ⟨he, hc⟩ := vertexColour_middle V x
    let ε := δ / 2
    have hε : 0 < ε := by simp only [ε]; linarith
    let h : ℂ → ℂ := fun z => chainFrame (V.point x) (3 / 2) ((ε : ℂ) * shear z)
    have hu := Circle.coe_ne_zero (V.point x)
    have hsmall : ∀ z ∈ unitSquare, ‖(ε : ℂ) * shear z‖ ≤ δ := fun z hz => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact (mul_le_mul_of_nonneg_left (norm_shear_le hz) hε.le).trans_eq (by simp [ε])
    have hbox : ∀ z ∈ unitSquare, |((ε : ℂ) * shear z).re| ≤ 1 / 5 ∧
        |((ε : ℂ) * shear z).im| ≤ δ := fun z hz =>
      ⟨(Complex.abs_re_le_norm _).trans ((hsmall z hz).trans (by linarith)),
        (Complex.abs_im_le_norm _).trans (hsmall z hz)⟩
    have hnorm : ∀ z ∈ unitSquare, ‖h z‖ ∈ Ioo (1 : ℝ) 2 := fun z hz => by
      have h1 := norm_add_le ((3 / 2 : ℝ) : ℂ) ((ε : ℂ) * shear z)
      have h2 := norm_sub_norm_le (((3 / 2 : ℝ) : ℂ)) (-((ε : ℂ) * shear z))
      rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1
      simp only [h, chainFrame, norm_mul, Circle.norm_coe, one_mul]
      have := hsmall z hz
      constructor <;> linarith
    have pt : ∀ (z : ℂ) (r : ℝ), shear z = (r : ℂ) →
        h z = annulusPoint (V.point x) (1 / 2 - ε * r) := fun z r hz => by
      simp only [h, hz, chainFrame, annulusPoint]
      push_cast
      ring
    have hsegs : (SlicedNet.vertex [] [] .empty [((V.colour x)ᘁ, true), (V.colour x, true)]
        (strandColour (V.colour x))).segments =
        [⟨SlicedNet.eventPoint 0 0 0 2, SlicedNet.bottomPoint 2 0, (V.colour x)ᘁ⟩,
          ⟨SlicedNet.eventPoint 0 0 0 2, SlicedNet.bottomPoint 2 1, V.colour x⟩] := by
      simp [SlicedNet.segments, SlicedNet.passing, SlicedNet.outgoing, SlicedNet.endSegment,
        List.ofFn_succ]
    have hrev : ∀ (i : ℕ) (X : C) (s : ℝ), SlicedNet.Segment.path ⟨SlicedNet.eventPoint 0 0 0 2,
        SlicedNet.bottomPoint 2 i, X⟩ s = SlicedNet.Segment.path
          ⟨SlicedNet.bottomPoint 2 i, SlicedNet.eventPoint 0 0 0 2, X⟩ (1 - s) := fun i X s => by
      simp [SlicedNet.Segment.path, add_comm]
    have hφ : ∀ s ∈ Icc (0 : ℝ) 1, ε * s / 3 ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2, show ε ≤ 1 from by simp only [ε]; linarith]⟩
    have run : ∀ b : Bool, (identityData V).RunsAlong h
        ⟨SlicedNet.eventPoint 0 0 0 2, SlicedNet.bottomPoint 2 (cond b 0 1),
          cond b (V.colour x)ᘁ (V.colour x)⟩ (half V (x, b)) fun s => ε * s / 3 := fun b => by
      refine ⟨by simp, fun s _ s' _ hs => ?_, by fun_prop, hφ, fun s hs => ?_⟩
      · show ε * s / 3 < ε * s' / 3
        have := mul_lt_mul_of_pos_left hs hε
        linarith
      · have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [edge_half, hrev]
        cases b
        · simp only [cond_false]
          rw [pt _ _ (shear_path _ hs').2]; congr 1; ring
        · simp only [cond_true]
          rw [pt _ _ (shear_path _ hs').1]; congr 1; ring
    have hcont : Continuous h := by
      have := continuous_shear
      simp only [h, chainFrame]
      fun_prop
    refine ⟨h, ⟨isEmbedding_domRestrict hcont.continuousOn ?_, ?_, ?_⟩,
      ⟨⟨1 / 2, 1 / 4⟩, ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩, ?_⟩, ?_⟩
    · exact fun z _ w _ e => shear_injective
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (chainFrame_injective hu e))
    · intro z hz
      refine ⟨hnorm z hz, fun ⟨b, hb⟩ => ?_⟩
      obtain ⟨h1, h2⟩ := hnorm z hz
      rcases norm_annulusValue_point b with ⟨hn, -⟩ | ⟨hn, -⟩ <;> rw [hb] at hn <;> linarith
    · intro z _
      have hf : ∀ w, chainFrame (V.point x) (3 / 2) ((ε : ℂ) * w) =
          ((V.point x : ℂ) * ε) * w + (V.point x : ℂ) * (3 / 2 : ℝ) := fun w => by
        simp [chainFrame]; ring
      exact (SurfaceOrientation.isPositiveAt_plane (by unfold chainFrame; fun_prop)
        ((isPlaneOrientationPreservingAt_affine
          (mul_ne_zero hu (Complex.ofReal_ne_zero.2 hε.ne')) _ (shear z)).congr
            (.of_forall fun w => (hf w).symm))).comp
        (isPlaneOrientationPreservingAt_shear z) continuous_shear.continuousAt Filter.univ_mem
        (Continuous.continuousOn (by unfold chainFrame; fun_prop))
        (fun _ _ _ _ e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne')
          (chainFrame_injective hu e))
    · rw [vertex_middle, pt _ 0 (by simp [shear]; exact Complex.ext (by norm_num) (by norm_num))]
      simp
    refine GraphData.presents_vertex_congr (L := [((V.colour x)ᘁ, true), (V.colour x, true)])
      (φ := strandColour (V.colour x)) he.symm (by rw [← hc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]) ?_
    refine ⟨?_, fun e' t ht hm => ?_, ?_, fun v hv => ?_⟩
    · rw [hsegs]
      simp only [List.forall_mem_cons]
      exact ⟨⟨_, _, run true⟩, ⟨_, _, run false⟩, fun _ hs => nomatch hs⟩
    · obtain ⟨⟨y, b⟩, rfl⟩ := (half V).surjective e'
      obtain ⟨z, hz, hze⟩ := hm
      rw [edge_half] at hze
      obtain ⟨h1, h2⟩ := hbox z hz
      have hr : (0 : ℝ) ≤ 2 - cond b ((1 + t) / 2) ((1 - t) / 2) := by
        cases b <;> simp <;> linarith [ht.1, ht.2]
      obtain ⟨rfl, him⟩ := htube (3 / 2) (by norm_num) _ h1 h2 y _ hr hze
      have him' : (shear z).im = 0 := by
        simpa [hε.ne'] using him
      obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_re_shear_le hz him')
      have hsz : shear z = ((shear z).re : ℂ) := Complex.ext (by simp) (by simp [him'])
      rw [edge_half, ← hze, hsegs]
      rw [pt z _ hsz] at hze ⊢
      rcases le_total (shear z).re 0 with h0 | h0
      · have hs : 1 + 6 * (shear z).re ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨_, List.mem_cons_self, 1 - (1 + 6 * (shear z).re),
          ⟨by linarith, by linarith⟩, ?_⟩
        rw [hrev, sub_sub_cancel, pt _ _ (shear_path _ hs).1]
        congr 1
        ring
      · have hs : 1 - 6 * (shear z).re ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, 1 - (1 - 6 * (shear z).re),
          ⟨by linarith, by linarith⟩, ?_⟩
        rw [hrev, sub_sub_cancel, pt _ _ (shear_path _ hs).2]
        congr 1
        ring
    · simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton]
      rintro w rfl
      refine ⟨middle V x, ?_, he, hc, fun i => ?_⟩
      · rw [vertex_middle, pt _ 0 (by
          simp [shear, SlicedNet.eventPoint]
          exact Complex.ext (by norm_num) (by norm_num))]
        simp
      · match i with
        | ⟨0, _⟩ =>
          refine ⟨(half V (x, true), true), fun s => ε * s / 3, by simp, ?_, by simp⟩
          simpa [SlicedNet.outgoing, SlicedNet.endSegment] using run true
        | ⟨1, _⟩ =>
          refine ⟨(half V (x, false), true), fun s => ε * s / 3, by simp, ?_, by simp⟩
          simpa [SlicedNet.outgoing, SlicedNet.endSegment] using run false
    · obtain ⟨y, rfl⟩ := (middle V).surjective v
      obtain ⟨z, hz, hze⟩ := hv
      rw [vertex_middle] at hze
      obtain ⟨rfl, -⟩ := htube (3 / 2) (by norm_num) _ (hbox z hz).1 (hbox z hz).2 y _
        (by norm_num) hze
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [vertex_middle, pt _ 0 (by
          simp [shear, SlicedNet.eventPoint]
          exact Complex.ext (by norm_num) (by norm_num))]
      simp

end Canon.StringNet
