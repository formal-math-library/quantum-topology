/-
The positions of the points of a filling form one map onto the cone.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Position

/-!
# The filled cone

Glued tetrahedra have the same positions on their common triangle, and any two points of the
filling at one position in the open cone are one point up to gluing: within a cell this is known,
and two cells around a point are linked through common two-dimensional cells at generic points
near it, where the top of a stack is capped by the cell above.

## Main results

* `SpineCalculus.Filling.IsSlim.position_eq_of_mate`: gluings keep positions.
* `SpineCalculus.Filling.IsSlim.position_injective_global`: positions determine points.
* `SpineCalculus.Filling.IsSlim.exists_position`: the open cone is filled.
* `SpineCalculus.Filling.IsSlim.position_single`, `position_mem_future`: corners and other points.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells SpineCalculus.EpsteinPenner
open Finsupp (linearCombination)
open scoped Topology

namespace SpineCalculus.Filling

variable {ι : Type*} [DecidableEq ι]

/-- **An exposed triangle keeps its height**: at its points the stage is as high as the top of
its carrier. -/
theorem IsFlipSequence.offset_owner {V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V}
    {det : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {e : V} {F : Finset ι} {n : ℕ} {q : ℕ → Fin 4 → ι}
    {T : ℕ → Finset (Finset ι)} (h : IsFlipSequence w det e F n q T) {k : ℕ} (hk : k ≤ n)
    {t : Finset ι} (ht : t ∈ T k) {c : ι →₀ ℝ} (hc : IsWeights t c) :
    offset w det e q k (linearCombination ℝ w c) = (owner q k t).elim 0 fun j =>
      offset w det e q j (linearCombination ℝ w c) + flipHeight w det (q j) e c := by
  induction k with
  | zero => simp [owner, offset]
  | succ k ih =>
    have hk' : k < n := hk
    have hf := h.isFlip k hk'
    have he := h.det_ne k hk'
    have hsucc : offset w det e q (k + 1) (linearCombination ℝ w c) =
        offset w det e q k (linearCombination ℝ w c) +
          thickness w det (q k) e (linearCombination ℝ w c) := Finset.sum_range_succ _ _
    by_cases hnew : t ∈ newPair (q k)
    · have hq : IsWeights (quadSet (q k)) c := hc.mono (by
        simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at hnew
        rcases hnew with rfl | rfl <;> simp [quadSet_eq, Finset.insert_subset_iff])
      have hd := (hf.depth_eq_zero_iff he hq).2 ⟨t, hnew, hc.support_subset⟩
      have hsd := hf.thickness_eq he hq
      rw [show owner q (k + 1) t = some k from if_pos hnew, Option.elim_some, hsucc]
      linarith
    · have ht' : t ∈ T k := by
        rw [hf.eq_union, Finset.mem_union, Finset.mem_sdiff] at ht
        exact (ht.resolve_right hnew).1
      have hzero : thickness w det (q k) e (linearCombination ℝ w c) = 0 := by
        by_contra hne
        have hnn : 0 ≤ thickness w det (q k) e (linearCombination ℝ w c) := le_max_left _ _
        have hpos := hnn.lt_of_ne (Ne.symm hne)
        have hz : InCone w F (linearCombination ℝ w c) :=
          ⟨c, hc.mono ((h.isTriangulation k hk'.le).subset t ht'), rfl⟩
        have hspan := h.mem_span_flip hk' hz.mem_span
        obtain ⟨c₀, hc₀, e₀, h0⟩ := hf.exists_weights_of_pos he hspan hpos le_rfl hpos.le
        obtain ⟨c₁, hc₁, e₁, h1⟩ := hf.exists_weights_of_pos he hspan hpos hpos.le le_rfl
        have hd := hf.thickness_eq he hc₁
        rw [e₁, h1] at hd
        have w0 := h.eq_weightsAt_of_height_eq_zero hk' hc₀ h0
        have w1 := h.eq_weightsAt_of_depth_eq_zero hk' hc₁ (by linarith)
        rw [e₀, (h.isTriangulation k hk'.le).weightsAt_eq ht' hc rfl] at w0
        rw [e₁, (h.isTriangulation (k + 1) hk).weightsAt_eq ht hc rfl] at w1
        rw [← w0] at h0
        rw [← w1] at h1
        exact hne (h1.symm.trans h0)
      rw [h.owner_succ hk' ht', hsucc, hzero, add_zero, ih hk'.le ht']

variable {S : Sites ι} {L : Layout ι} {κ ε : ℝ} (h : IsSlim S L κ ε) {F A B : Finset ι}

/-- A cell containing a point that another one contains contains its weights. -/
theorem InCone.inter (hA : IsCellSet S A) (hB : IsCellSet S B) {y : Space}
    (hyA : InCone S.site A y) (hyB : InCone S.site B y) : InCone S.site (A ∩ B) y := by
  obtain ⟨c, hc, rfl⟩ := hyA
  obtain ⟨d, hd, e⟩ := hyB
  refine ⟨c, ⟨hc.nonneg, fun a ha => Finset.mem_inter.2 ⟨hc.support_subset ha, ?_⟩⟩, rfl⟩
  by_contra haB
  refine Finsupp.mem_support_iff.1 ha ?_
  have hBc := hB.centre_spec.2
  refine hB.centre_spec.1.eq_zero_of_combination_eq hA.centre_spec.1.1 (s := B) (s' := A)
    (c := ⇑d) (c' := ⇑c) (fun b hb => hBc.symm ▸ Finset.mem_coe.2 hb)
    (fun b hb => hA.centre_spec.2.symm ▸ Finset.mem_coe.2 hb) (fun b _ => hd.nonneg b)
    (fun b _ => hc.nonneg b) ?_ a (hc.support_subset ha) fun h => haB ?_
  · rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset d hd.support_subset (fun i r => r • S.site i)
        fun i _ => zero_smul ℝ (S.site i),
      Finsupp.sum_of_support_subset c hc.support_subset (fun i r => r • S.site i)
        fun i _ => zero_smul ℝ (S.site i)] at e
    exact e
  · rwa [hBc, Finset.mem_coe] at h

omit [DecidableEq ι] in
omit [DecidableEq ι] in
/-- The open cone is covered by the cones over the cells. -/
theorem exists_cell_inCone {y : Space} (hy : y ∈ future) :
    ∃ A : Finset ι, IsCellSet S A ∧ InCone S.site A y := by
  obtain ⟨x, hx, s, c, hs, hc, rfl⟩ := exists_isVertex_combination (S := S) hy
  refine ⟨hx.1.finite_contact.toFinset, ⟨x, hx, by simp⟩, InCone.sum _ fun a ha => ?_⟩
  exact (InCone.vertex (by simpa using hs a ha)).smul (hc a ha)

omit [DecidableEq ι] in
/-- Only finitely many cells meet a compact set of the open cone. -/
theorem finite_cells_meeting {D : Set Space} (hD : IsCompact D) (hDf : D ⊆ future) :
    {A : Finset ι | IsCellSet S A ∧ ∃ y ∈ D, InCone S.site A y}.Finite := by
  refine Set.Finite.of_finite_image (f := centre S)
    ((finite_isVertex_meeting (S := S) hD hDf).subset ?_) fun A hA B hB e =>
      Finset.coe_injective (by rw [← hA.1.centre_spec.2, ← hB.1.centre_spec.2, e])
  rintro _ ⟨A, ⟨hA, y, hy, c, hc, e⟩, rfl⟩
  refine ⟨hA.centre_spec.1, A, c, fun a ha => hA.centre_spec.2.symm ▸ Finset.mem_coe.2 ha,
    fun a _ => hc.nonneg a, ?_⟩
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset c hc.support_subset (fun i r => r • S.site i)
      fun i _ => zero_smul ℝ (S.site i)] at e
  exact e ▸ hy

namespace IsSlim

include h

/-- The position of a simplex point on a two-dimensional cell: pushed from below, fixed above. -/
theorem position_solid_face (hF : IsTwoCell S F) {c : ι →₀ ℝ}
    (hz : InCone S.site F (linearCombination ℝ S.site c)) (s : Finset ι) :
    L.position S κ (Sum.inl (L.below F, s)) c = linearCombination ℝ S.site c +
        (κ * L.stackHeight S F (L.len F) (linearCombination ℝ S.site c)) • L.dir S F ∧
      L.position S κ (Sum.inl (L.above F, s)) c = linearCombination ℝ S.site c := by
  have hL := h.isLayout
  obtain ⟨hb, ha, hne, hi⟩ := hL.cells F hF
  obtain ⟨hFb, hFa, -, -, -⟩ := hL.twoCell_spec hF
  set z := linearCombination ℝ S.site c
  have hform : L.form S F z = 0 := (hL.form_eq_zero_iff hF).2 hz.mem_span
  constructor
  · rcases h.position_solid (s := s) (hz.mono hFb) with ⟨hno, e⟩ | ⟨G, hG, hw, e⟩
    · have := not_lt.1 fun hlt => hno F (hL.mem_bottoms.2 ⟨hF, rfl⟩) ⟨hz.mono hFb, hlt⟩
      have h0 := L.stackHeight_nonneg S F (L.len F) z
      rw [e, show L.stackHeight S F (L.len F) z = 0 by nlinarith [h.pos], mul_zero, zero_smul,
        add_zero]
    · obtain ⟨hG2, hGA⟩ := hL.mem_bottoms.1 hG
      obtain rfl : G = F := by
        by_contra hne'
        have hp := h.facetForm_pos hG2 hw ha fun hsub =>
          hne' (hL.eq_of_subset_above hF hG2 hGA hsub)
        rw [hGA] at hp
        exact hp.ne' hform
      rw [e, hform, zero_div, sub_zero]
  · rcases h.position_solid (s := s) (hz.mono hFa) with ⟨-, e⟩ | ⟨G, hG, hw, -⟩
    · exact e
    · exfalso
      obtain ⟨hG2, hGA⟩ := hL.mem_bottoms.1 hG
      obtain ⟨hbG, -, -, hiG⟩ := hL.cells G hG2
      have hp := h.facetForm_pos hG2 hw hb fun hsub => by
        rcases hL.eq_below_or_above hG2 hb hsub with hh | hh
        · exact hne (hh.trans hGA)
        · have : G = F := by rw [← hiG, hGA, ← hh, Finset.inter_comm, hi]
          exact hne (this ▸ hGA)
      rw [hGA, facetForm_swap] at hp
      have : L.form S F z = 0 := hform
      rw [Layout.form] at this
      linarith

/-- The position of a carrier at a point of its exposed triangle: as deep as the rest of the
stack. -/
theorem position_carrier (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) {t : Finset ι}
    (ht : t ∈ L.stage F k) {v : Node ι} (hv : L.IsCarrier F k t v) {c : ι →₀ ℝ}
    (hc : IsWeights t c) :
    L.position S κ v c = linearCombination ℝ S.site c +
      (κ * (L.stackHeight S F (L.len F) (linearCombination ℝ S.site c) -
        L.stackHeight S F k (linearCombination ℝ S.site c))) • L.dir S F := by
  have hL := h.isLayout
  have hz : InCone S.site F (linearCombination ℝ S.site c) :=
    ⟨c, hc.mono ((hL.isTriangulation F hF k hk).subset t ht), rfl⟩
  have ho := (hL.isFlipSequence hF).offset_owner hk ht hc
  rw [Layout.IsCarrier.eq_def] at hv
  cases hown : owner (L.flip F) k t with
  | none =>
    rw [hown] at hv ho
    obtain ⟨s, -, -, rfl⟩ := hv
    rw [(h.position_solid_face hF hz s).1,
      show L.stackHeight S F k (linearCombination ℝ S.site c) = 0 from ho, sub_zero]
  | some j =>
    rw [hown] at hv ho
    obtain rfl := hv
    simp only [Layout.position]
    rw [show L.stackHeight S F k (linearCombination ℝ S.site c) = _ from ho, Option.elim_some]
    rfl

/-- **Glued tetrahedra agree on their common triangle.** -/
theorem position_eq_of_mate {u u' : Node ι} {t : Finset ι} (hm : L.Mate S u u' t) {c : ι →₀ ℝ}
    (hc : IsWeights t c) : L.position S κ u c = L.position S κ u' c := by
  have hL := h.isLayout
  have glued : ∀ {u u'}, L.Glued S u u' t → L.position S κ u c = L.position S κ u' c := by
    intro u u' hg
    cases hg with
    | inner => rfl
    | @lay F _ k _ hF hk ht hv =>
      have hf := hL.isFlip F hF k hk
      rw [h.position_carrier hF hk.le (hf.old_subset ht) hv hc]
      have hq : IsWeights (quadSet (L.flip F k)) c := hc.mono (by
        simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [quadSet_eq, Finset.insert_subset_iff])
      simp only [Layout.position]
      rw [(hf.height_eq_zero_iff ((hL.isFlipSequence hF).det_ne k hk) hq).2
        ⟨t, ht, hc.support_subset⟩, add_zero]
    | @cap F _ s _ hF ht hv hs hts =>
      rw [h.position_carrier hF le_rfl ht hv hc, sub_self, mul_zero, zero_smul, add_zero,
        (h.position_solid_face hF ⟨c, hc.mono ((hL.isTriangulation F hF _ le_rfl).subset t ht),
          rfl⟩ s).2]
  exact hm.elim glued fun hg => (glued hg).symm

/-- The position of a point of a tetrahedron lies over a cell. -/
theorem exists_cell_position {u : Node ι} (hu : L.IsTet S u) {c : ι →₀ ℝ}
    (hc : IsWeights (L.verts u) c) :
    ∃ A, IsCellSet S A ∧ L.IsOver A u ∧ InCone S.site A (L.position S κ u c) := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · exact ⟨A, hu.1, rfl, h.position_mem hu rfl hc⟩
  · exact ⟨L.below F, (h.isLayout.cells F hu.1).1, rfl, h.position_mem hu rfl hc⟩

/-- A multiple of a site is in no wedge. -/
theorem not_inWedge_site (hF : IsTwoCell S F) (a : ι) (r : ℝ) :
    ¬ L.InWedge S κ F (r • S.site a) := by
  intro hw
  have hL := h.isLayout
  have hnull := hL.null a
  obtain ⟨hFb, -, h3, -, -⟩ := hL.twoCell_spec hF
  have hpos := h.wedge_pos hF hw
  set y := r • S.site a
  have hwy := hw
  set p := y - L.form S F y • L.dir S F with hp
  have hhe : L.stackHeight S F (L.len F) p = L.stackHeight S F (L.len F) y := by
    have := hL.stackHeight_add_dir hF le_rfl p (L.form S F y)
    rwa [hp, sub_add_cancel, eq_comm] at this
  have := h.inCone_sub hF (hL.sub_form_mem_span hF y) (hhe ▸ hpos) (hL.form_nonneg hF hw.1).1
    (hhe.symm ▸ hw.2.le)
  rw [hhe, sub_add_cancel] at this
  obtain ⟨d, hd, ed⟩ := this
  have hnonneg : 0 ≤ polar (S.site a)
      (y - (ε * L.stackHeight S F (L.len F) y / 2) • siteMean S F) := by
    rw [← ed, map_linearCombination_eq_sum _ hd.support_subset]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hd.nonneg b)
      (polar_nonneg (S.site_mem a) (S.site_mem b))
  have hmean : 0 < polar (S.site a) (siteMean S F) := by
    obtain ⟨b, hb, hba⟩ := F.exists_mem_ne (by omega : 1 < F.card) a
    rw [siteMean, map_smul, map_sum, smul_eq_mul]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (by omega))) (Finset.sum_pos'
      (fun x _ => polar_nonneg (S.site_mem a) (S.site_mem x))
      ⟨b, hb, polar_site_pos hL.null hba.symm⟩)
  rw [map_sub, map_smul, map_smul, polar_self, hnull, mul_zero, smul_zero, smul_eq_mul,
    zero_sub, neg_nonneg] at hnonneg
  nlinarith [mul_pos (div_pos (mul_pos h.ε_pos hpos) two_pos) hmean]

/-- **The corners are at the sites.** -/
theorem position_single {u : Node ι} (hu : L.IsTet S u) {a : ι} (ha : a ∈ L.verts u) {r : ℝ}
    (hr : 0 ≤ r) : L.position S κ u (Finsupp.single a r) = r • S.site a := by
  have hL := h.isLayout
  have hlc : linearCombination ℝ S.site (Finsupp.single a r) = r • S.site a := by simp
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · have haA : a ∈ A := (hL.tri_isTriangulation A hu.1).subset s hu.2 ha
    have hz : InCone S.site A (linearCombination ℝ S.site (Finsupp.single a r)) :=
      ⟨_, isWeights_single haA hr, rfl⟩
    rcases h.position_solid (s := s) hz with ⟨-, e⟩ | ⟨G, hG, hw, -⟩
    · rw [e, hlc]
    · exact absurd (hlc ▸ hw) (h.not_inWedge_site (hL.mem_bottoms.1 hG).1 a r)
  · have haF : a ∈ F := (hL.isFlipSequence hu.1).quadSet_subset hu.2 ha
    have hc : IsWeights (L.verts (Sum.inr (F, j))) (Finsupp.single a r) := isWeights_single ha hr
    obtain ⟨hh0, hh1⟩ := hL.flat_height_mem hu.1 hu.2 hc
    have h0 : L.stackHeight S F (L.len F) (r • S.site a) = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => h.not_inWedge_site hu.1 a r ⟨?_, ?_⟩)
        (L.stackHeight_nonneg S F _ _)
      · exact (InCone.vertex ((hL.twoCell_spec hu.1).1 haF)).smul hr
      · rw [(hL.form_eq_zero_iff hu.1).2 (Submodule.smul_mem _ _
          (Submodule.subset_span (mem_image_of_mem S.site (Finset.mem_coe.2 haF))))]
        exact mul_pos (mul_pos two_pos h.pos) hpos
    rw [hlc, h0] at hh1
    rw [hlc] at hh0
    simp only [Layout.position, hlc, h0, le_antisymm hh1 hh0, sub_zero, mul_zero, zero_smul,
      add_zero]

/-- **Points off the corners are in the open cone.** -/
theorem position_mem_future {u : Node ι} (hu : L.IsTet S u) {c : ι →₀ ℝ}
    (hc : IsWeights (L.verts u) c) (htwo : 2 ≤ c.support.card) :
    L.position S κ u c ∈ future := by
  classical
  have hL := h.isLayout
  obtain ⟨A, hA, hAu, d, hd, hy⟩ := h.exists_cell_position hu hc
  rcases le_or_gt 2 d.support.card with hbig | hsmall
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hbig
    have hterm : ∀ i, d i • S.site i ∈ causal := fun i => smul_mem_causal (hd.nonneg i) (S.site_mem
        i)
    have hpos : ∀ i ∈ d.support, 0 < d i := fun i hi =>
      (hd.nonneg i).lt_of_ne' (Finsupp.mem_support_iff.1 hi)
    rw [← hy, Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_sdiff (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)), add_comm,
      Finset.sum_pair hab]
    refine add_mem_future (mem_future_of_quad_pos (add_mem_causal (hterm a) (hterm b)) ?_)
      (Finset.sum_induction _ (· ∈ causal) (fun _ _ => add_mem_causal)
        ⟨le_rfl, le_rfl, by simp [quad]⟩ fun i _ => hterm i)
    rw [quad_add, quad_smul, quad_smul, hL.null, hL.null, mul_zero, mul_zero, zero_add, zero_add,
      map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_pos (hpos b hb) (mul_pos (hpos a ha) (polar_site_pos hL.null hab))
  · exfalso
    obtain ⟨a₀, ha₀⟩ : A.Nonempty := Finset.card_pos.1 (by linarith [hA.four_le_card])
    obtain ⟨a, ha, hda⟩ : ∃ a ∈ A, d = Finsupp.single a (d a) := by
      rcases d.support.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
      · exact ⟨a₀, ha₀, by simp [Finsupp.support_eq_empty.1 h0]⟩
      · refine ⟨a, hd.support_subset ha, (Finsupp.support_subset_singleton.1 fun i hi => ?_)⟩
        rw [Finset.mem_singleton]
        exact Finset.card_le_one.1 (by omega) i hi a ha
    obtain ⟨s, hs, c₀, hc₀, e₀⟩ := (hL.tri_isTriangulation A hA).cover (S.site a) (InCone.vertex ha)
    have has : a ∈ s := by
      by_contra has
      -- weights on the other sites pair positively with the null vector
      have hz : polar (S.site a) (linearCombination ℝ S.site c₀) = 0 := by
        rw [e₀, polar_self, hL.null, mul_zero]
      rw [map_linearCombination_eq_sum _ hc₀.support_subset] at hz
      refine S.site_ne a ?_
      suffices h0 : c₀ = 0 by rw [← e₀, h0, map_zero]
      refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun b hb => ?_)
      have hbs := hc₀.support_subset hb
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hc₀.nonneg i)
        (polar_nonneg (S.site_mem a) (S.site_mem i))).1 hz b hbs
      exact (mul_pos ((hc₀.nonneg b).lt_of_ne' (Finsupp.mem_support_iff.1 hb))
        (polar_site_pos hL.null (fun e : a = b => has (e ▸ hbs)))).ne' this
    have hpos : L.position S κ (Sum.inl (A, s)) (Finsupp.single a (d a)) = L.position S κ u c := by
      rw [h.position_single (u := Sum.inl (A, s)) ⟨hA, hs⟩ has (hd.nonneg a), ← hy]
      conv_rhs => rw [hda, Finsupp.linearCombination_single]
    obtain ⟨he, -⟩ := h.position_injective (u' := Sum.inl (A, s)) hu ⟨hA, hs⟩ hAu rfl hc
      (isWeights_single has (hd.nonneg a)) hpos.symm
    have := Finset.card_le_card (Finsupp.support_single_subset (a := a) (b := d a))
    rw [← he, Finset.card_singleton] at this
    omega

/-- **The open cone is filled.** -/
theorem exists_position {y : Space} (hy : y ∈ future) :
    ∃ u c, L.IsTet S u ∧ IsWeights (L.verts u) c ∧ L.position S κ u c = y := by
  obtain ⟨A, hA, hyA⟩ := exists_cell_inCone (S := S) hy
  obtain ⟨u, c, hu, -, hc, e⟩ := h.exists_position_eq hA hyA
  exact ⟨u, c, hu, hc, e⟩

/-- Two cells with a two-dimensional cell around a point see it as one point. -/
theorem conn_of_adjacent (hF : IsTwoCell S F) {y : Space} (hy : InCone S.site F y)
    {u u' : Node ι} {c c' : ι →₀ ℝ} (hu : L.IsTet S u) (hu' : L.IsTet S u')
    (hA : L.IsOver (L.below F) u) (hA' : L.IsOver (L.above F) u')
    (hc : IsWeights (L.verts u) c) (hc' : IsWeights (L.verts u') c')
    (he : L.position S κ u c = y) (he' : L.position S κ u' c' = y) :
    c = c' ∧ L.Conn S c.support u u' := by
  have hL := h.isLayout
  obtain ⟨⟨t, ht, hd⟩, ed⟩ := (hL.isTriangulation F hF _ le_rfl).weightsAt_spec hy
  set d := weightsAt S.site (L.stage F (L.len F)) y
  obtain ⟨v, hv, -⟩ := hL.carrier_spec hF le_rfl ht
  obtain ⟨hvT, htv⟩ := hL.carrier_isTet hF le_rfl hv
  have ht' := ht
  rw [hL.stage_len F hF, hL.mem_faceTrace hF (hL.cells F hF).2.1] at ht'
  obtain ⟨-, -, s, hs, hts⟩ := ht'
  have hm : L.Mate S v (Sum.inl (L.above F, s)) t := Or.inl (.cap hF ht hv hs hts)
  have hz : InCone S.site F (linearCombination ℝ S.site d) := ed.symm ▸ hy
  have hps : L.position S κ (Sum.inl (L.above F, s)) d = y :=
    (h.position_solid_face hF hz s).2.trans ed
  have hvo : L.IsOver (L.below F) v := by
    rw [Layout.IsCarrier.eq_def] at hv
    cases ho : owner (L.flip F) (L.len F) t with
    | none =>
      rw [ho] at hv
      obtain ⟨_, -, -, rfl⟩ := hv
      rfl
    | some j =>
      rw [ho] at hv
      obtain rfl := hv
      rfl
  obtain ⟨h1, c1⟩ := h.position_injective hu hvT hA hvo hc (hd.mono htv)
    (he.trans ((h.position_eq_of_mate hm hd).trans hps).symm)
  have hu₂ : L.IsTet S (Sum.inl (L.above F, s)) := ⟨(hL.cells F hF).2.1, hs⟩
  obtain ⟨h2, c2⟩ := h.position_injective hu₂ hu' rfl hA' (hd.mono hts) hc' (hps.trans he'.symm)
  rw [← h2] at ⊢
  refine ⟨h1, .trans _ _ _ c1 (.trans _ _ _ ?_ (h1 ▸ c2))⟩
  exact .rel _ _ ⟨t, h1 ▸ hd.support_subset, hm⟩

/-- **Positions in the open cone determine points up to gluing.** -/
theorem position_injective_global {u u' : Node ι} {c c' : ι →₀ ℝ} (hu : L.IsTet S u)
    (hu' : L.IsTet S u') (hc : IsWeights (L.verts u) c) (hc' : IsWeights (L.verts u') c')
    (hy : L.position S κ u c ∈ future) (he : L.position S κ u c = L.position S κ u' c') :
    c = c' ∧ L.Conn S c.support u u' := by
  classical
  have hL := h.isLayout
  set y := L.position S κ u c with hydef
  obtain ⟨A, hA, hAu, hyA⟩ := h.exists_cell_position hu hc
  obtain ⟨A', hA', hAu', hyA'⟩ := h.exists_cell_position hu' hc'
  rw [← he] at hyA'
  -- one point over each cell around the position
  have hpick : ∀ B : Finset ι, ∃ (v : Node ι) (d : ι →₀ ℝ), IsCellSet S B → InCone S.site B y →
      L.IsTet S v ∧ L.IsOver B v ∧ IsWeights (L.verts v) d ∧ L.position S κ v d = y := fun B => by
    by_cases hB : IsCellSet S B ∧ InCone S.site B y
    · obtain ⟨v, d, h1, h2, h3, h4⟩ := h.exists_position_eq hB.1 hB.2
      exact ⟨v, d, fun _ _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨u, c, fun h1 h2 => absurd ⟨h1, h2⟩ hB⟩
  choose pick wt hpw using hpick
  let R : Finset ι → Finset ι → Prop := fun B C =>
    wt B = wt C ∧ L.Conn S (wt B).support (pick B) (pick C)
  have hR : Equivalence R := ⟨fun B => ⟨rfl, .refl _⟩,
    fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ .symm _ _ h2⟩,
    fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨h1.trans h3, .trans _ _ _ h2 (h1.symm ▸ h4)⟩⟩
  suffices hAA' : R A A' by
    obtain ⟨hw, hcon⟩ := hAA'
    obtain ⟨p1, p2, p3, p4⟩ := hpw A hA hyA
    obtain ⟨q1, q2, q3, q4⟩ := hpw A' hA' hyA'
    obtain ⟨e1, c1⟩ := h.position_injective hu p1 hAu p2 hc p3 p4.symm
    obtain ⟨e2, c2⟩ := h.position_injective q1 hu' q2 hAu' q3 hc' (q4.trans he)
    refine ⟨e1.trans (hw.trans e2), .trans _ _ _ c1 (.trans _ _ _ (e1 ▸ hcon) ?_)⟩
    rw [e1, hw]
    exact c2
  -- near the position only cells around it
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 isOpen_future y hy
  have hDf : Metric.closedBall y (r₀ / 2) ⊆ future :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball₀
  set K := (finite_cells_meeting (S := S) (isCompact_closedBall y (r₀ / 2)) hDf).toFinset
  have hfar : ∀ᶠ z in 𝓝 y, ∀ B ∈ K, InCone S.site B z → InCone S.site B y := by
    refine (Filter.eventually_all_finset _).2 fun B hB => ?_
    by_cases hyB : InCone S.site B y
    · exact Filter.Eventually.of_forall fun _ _ => hyB
    · filter_upwards [(hL.isClosed_cell ((Set.Finite.mem_toFinset _).1 hB).1).isOpen_compl.mem_nhds
        hyB] with z hz hzB
      exact absurd hzB hz
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hfar
  set r := min (r₀ / 2) r₁
  have hr : 0 < r := lt_min (by linarith) hr₁
  set U := Metric.ball y r
  have hUD : U ⊆ Metric.closedBall y (r₀ / 2) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans Metric.ball_subset_closedBall
  set I := K.filter fun B => InCone S.site B y
  have hcov : U ⊆ ⋃ B ∈ I, {z | InCone S.site B z} := fun z hz => by
    obtain ⟨B, hB, hzB⟩ := exists_cell_inCone (S := S) (hDf (hUD hz))
    have hBK : B ∈ K := (Set.Finite.mem_toFinset _).2 ⟨hB, z, hUD hz, hzB⟩
    exact mem_biUnion (Finset.mem_filter.2
      ⟨hBK, hball₁ (Metric.ball_subset_ball (min_le_right _ _) hz) B hBK hzB⟩) hzB
  have hI : ∀ B ∈ I, IsCellSet S B ∧ InCone S.site B y := fun B hB =>
    ⟨((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hB).1).1, (Finset.mem_filter.1 hB).2⟩
  have hmemI : ∀ B, IsCellSet S B → InCone S.site B y → B ∈ I := fun B hB hyB =>
    Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
      ⟨hB, y, Metric.mem_closedBall_self (by linarith), hyB⟩, hyB⟩
  refine rel_of_generic Metric.isOpen_ball (convex_ball y r) I
    (fun B => {z | InCone S.site B z}) (fun B hB => hL.isClosed_cell (hI B hB).1) hcov
    ((I.biUnion Finset.powerset).filter fun p => p.card ≤ 2)
    (fun p => Submodule.span ℝ (S.site '' p)) ?_ hR ?_ (hmemI A hA hyA) (hmemI A' hA' hyA')
    (hL.nonempty_interior_cell hA hyA (Metric.ball_mem_nhds y hr))
    (hL.nonempty_interior_cell hA' hyA' (Metric.ball_mem_nhds y hr))
  · intro p hp
    have h2 := finrank_span_finset_le_card (R := ℝ) (p.image S.site)
    rw [Finset.coe_image, Set.finrank] at h2
    have h3 := (Finset.mem_filter.1 hp).2
    have h4 : (p.image S.site).card ≤ p.card := Finset.card_image_le
    rw [finrank_space]
    omega
  · intro z _ hzgen B hB C hC hzB hzC
    obtain ⟨hBc, hyB⟩ := hI B hB
    obtain ⟨hCc, hyC⟩ := hI C hC
    rcases eq_or_ne B C with rfl | hne
    · exact hR.refl B
    have h3 : 3 ≤ (B ∩ C).card := by
      by_contra! hlt
      refine hzgen (B ∩ C) (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
        ⟨B, hB, Finset.mem_powerset.2 Finset.inter_subset_left⟩, by omega⟩) ?_
      exact (InCone.inter hBc hCc hzB hzC).mem_span
    set F := B ∩ C with hFdef
    have hF : IsTwoCell S F := ⟨B, C, hBc, hCc, hne, rfl, h3⟩
    have hyF : InCone S.site F y := InCone.inter hBc hCc hyB hyC
    have link : ∀ {B C : Finset ι}, IsCellSet S B → IsCellSet S C → InCone S.site B y →
        InCone S.site C y → B = L.below F → C = L.above F → R B C := by
      intro B C hBc hCc hyB hyC e1 e2
      obtain ⟨p1, p2, p3, p4⟩ := hpw B hBc hyB
      obtain ⟨q1, q2, q3, q4⟩ := hpw C hCc hyC
      exact h.conn_of_adjacent hF hyF p1 q1 (e1 ▸ p2) (e2 ▸ q2) p3 q3 p4 q4
    rcases hL.eq_below_or_above hF hBc Finset.inter_subset_left with e1 | e1 <;>
      rcases hL.eq_below_or_above hF hCc Finset.inter_subset_right with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · exact link hBc hCc hyB hyC e1 e2
    · exact hR.symm (link hCc hBc hyC hyB e2 e1)
    · exact absurd (e1.trans e2.symm) hne

/-- **Carriers of one stage at a common support are connected around it.** -/
theorem conn_of_isCarrier (hF : IsTwoCell S F) {k : ℕ} (hk : k ≤ L.len F) {t t' σ : Finset ι}
    (ht : t ∈ L.stage F k) (ht' : t' ∈ L.stage F k) {u u' : Node ι} (hu : L.IsCarrier F k t u)
    (hu' : L.IsCarrier F k t' u') (hσ : σ ⊆ t) (hσ' : σ ⊆ t') (h2 : 2 ≤ σ.card) :
    L.Conn S σ u u' := by
  classical
  let c : ι →₀ ℝ := Finsupp.onFinset σ (fun a => if a ∈ σ then 1 else 0) fun a ha =>
    of_not_not fun hn => ha (if_neg hn)
  have hsupp : c.support = σ := by
    ext a
    simp [c]
  have hc : IsWeights σ c := ⟨fun a => by simp only [c, Finsupp.onFinset_apply]; split_ifs <;>
    norm_num, hsupp.subset⟩
  obtain ⟨hT, hts⟩ := h.isLayout.carrier_isTet hF hk hu
  obtain ⟨hT', hts'⟩ := h.isLayout.carrier_isTet hF hk hu'
  have := (h.position_injective_global hT hT' (hc.mono (hσ.trans hts)) (hc.mono (hσ'.trans hts'))
    (h.position_mem_future hT (hc.mono (hσ.trans hts)) (hsupp ▸ h2))
    ((h.position_carrier hF hk ht hu (hc.mono hσ)).trans
      (h.position_carrier hF hk ht' hu' (hc.mono hσ')).symm)).2
  rwa [hsupp] at this

end IsSlim

end SpineCalculus.Filling
