/-
Tests for returning arcs.
-/
import Canon.Published2.ReturningArc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tests for returning arcs

The reverse of a returning arc is returning, and the two ends of a returning arc lie on the same
side of the curve in every annulus around it.  On the torus with a meridian, an arc that leaves the
meridian to the right and comes back from the right is returning, and an arc that goes once around
the torus is not.  An arc that crosses another curve of the system is not returning either.
-/

namespace Published2.ReturningArcSanity

open Published2.ReturningArc Set Topology Filter Real

/-- The reverse of a returning arc is returning. -/
theorem isReturningArc_reverse {F ι : Type*} [TopologicalSpace F] {C : ι → Set F} {γ : ℝ → F} {i : ι}
    {a b : ℝ} (h : IsReturningArc C γ i a b) : IsReturningArc C (fun t => γ (-t)) i (-b) (-a) := by
  obtain ⟨A, hA, hC, ha, hb⟩ := h.same_side
  have hneg_b : Tendsto (fun t : ℝ => -t) (𝓝[>] (-b)) (𝓝[<] b) := by
    simpa using tendsto_neg_nhdsGT_neg (a := b)
  have hneg_a : Tendsto (fun t : ℝ => -t) (𝓝[<] (-a)) (𝓝[>] a) := by
    simpa using tendsto_neg_nhdsLT_neg (a := a)
  exact {
    lt := neg_lt_neg h.lt
    continuousOn := h.continuousOn.comp continuous_neg.continuousOn
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    mem_left := by simpa using h.mem_right
    mem_right := by simpa using h.mem_left
    notMem := fun t ht j => h.notMem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ j
    same_side := ⟨A, hA, hC, hneg_b.eventually hb, hneg_a.eventually ha⟩ }

/-- The two ends of a returning arc lie on the same side in every annulus `B` around the curve. -/
theorem same_side_of_annulus {F ι : Type*} [TopologicalSpace F] {C : ι → Set F} {γ : ℝ → F} {i : ι}
    {a b : ℝ} (h : IsReturningArc C γ i a b) {B : Circle × ℝ → F} (hB : IsOpenEmbedding B)
    (hBC : B '' {p | p.2 = 0} = C i) :
    (∀ᶠ t in 𝓝[>] a, γ t ∈ B '' {p | 0 < p.2}) ∧ (∀ᶠ t in 𝓝[<] b, γ t ∈ B '' {p | 0 < p.2}) ∨
    (∀ᶠ t in 𝓝[>] a, γ t ∈ B '' {p | p.2 < 0}) ∧ ∀ᶠ t in 𝓝[<] b, γ t ∈ B '' {p | p.2 < 0} := by
  obtain ⟨A, hA, hC, ha, hb⟩ := h.same_side
  -- a thin annulus `A '' (S¹ × (-δ, δ))` lies in `B`
  obtain ⟨δ, hδ, hAB⟩ : ∃ δ > 0, ∀ z, ∀ s ∈ Ioo (-δ) δ, A (z, s) ∈ range B := by
    obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℝ))) (hB.isOpen_range.preimage hA.continuous) (by
        rintro ⟨z, s⟩ ⟨-, hs⟩
        obtain ⟨p, -, hp⟩ : A (z, s) ∈ B '' {p | p.2 = 0} := hBC ▸ hC ▸ ⟨_, hs, rfl⟩
        exact ⟨p, hp⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
    exact ⟨δ, hδ, fun z s hs => hUV ⟨hU trivial, hball (by simpa [abs_lt] using hs)⟩⟩
  -- its right half is connected, so it lies on one side in `B`
  have hpos : IsOpen (B '' {p | 0 < p.2}) := hB.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  have hneg : IsOpen (B '' {p | p.2 < 0}) := hB.isOpenMap _ (isOpen_lt continuous_snd continuous_const)
  have hdisj : Disjoint (B '' {p | 0 < p.2}) (B '' {p | p.2 < 0}) :=
    disjoint_image_of_injective hB.injective
      (disjoint_left.2 fun p (hp : 0 < p.2) (hp' : p.2 < 0) => lt_asymm hp hp')
  have hconn : IsPreconnected (A '' (univ ×ˢ Ioo 0 δ)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _ hA.continuous.continuousOn
  have hsub : A '' (univ ×ˢ Ioo 0 δ) ⊆ B '' {p | 0 < p.2} ∪ B '' {p | p.2 < 0} := by
    rintro _ ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨⟨w, r⟩, hr⟩ := hAB z s ⟨by linarith [hs.1], hs.2⟩
    rcases lt_trichotomy r 0 with h0 | rfl | h0
    · exact .inr ⟨_, h0, hr⟩
    · obtain ⟨p, hp, hp'⟩ : A (z, s) ∈ A '' {p | p.2 = 0} := hC ▸ hBC ▸ ⟨_, rfl, hr⟩
      exact (hs.1.ne' ((congr_arg Prod.snd (hA.injective hp')).symm.trans hp)).elim
    · exact .inl ⟨_, h0, hr⟩
  -- the two ends of the arc lie in this right half
  have hnhds : ∀ x ∈ C i, A '' (univ ×ˢ Ioo (-δ) δ) ∈ 𝓝 x := by
    rw [← hC]
    rintro _ ⟨⟨z, s⟩, rfl : s = 0, rfl⟩
    exact (hA.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds ⟨_, ⟨trivial, by simpa⟩, rfl⟩
  have hhalf : ∀ x ∈ A '' (univ ×ˢ Ioo (-δ) δ), x ∈ A '' {p | 0 < p.2} → x ∈ A '' (univ ×ˢ Ioo 0 δ) := by
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    obtain rfl := hA.injective h
    exact ⟨_, ⟨trivial, hp', hp.2.2⟩, rfl⟩
  have hleft : ∀ᶠ t in 𝓝[>] a, γ t ∈ A '' (univ ×ˢ Ioo 0 δ) := by
    have hcont : ContinuousWithinAt γ (Ioi a) a :=
      (h.continuousOn a (left_mem_Icc.2 h.lt.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT h.lt)
    filter_upwards [hcont (hnhds _ h.mem_left), ha] using fun t => hhalf _
  have hright : ∀ᶠ t in 𝓝[<] b, γ t ∈ A '' (univ ×ˢ Ioo 0 δ) := by
    have hcont : ContinuousWithinAt γ (Iio b) b :=
      (h.continuousOn b (right_mem_Icc.2 h.lt.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT h.lt)
    filter_upwards [hcont (hnhds _ h.mem_right), hb] using fun t => hhalf _
  rcases hconn.subset_or_subset hpos hneg hdisj hsub with h | h
  · exact .inl ⟨hleft.mono fun _ => @h _, hright.mono fun _ => @h _⟩
  · exact .inr ⟨hleft.mono fun _ => @h _, hright.mono fun _ => @h _⟩

/-- The meridian `{exp (i c)} × S¹` of the torus. -/
def meridian (c : ℝ) : Set (Circle × Circle) := {p | p.1 = Circle.exp c}

/-- An annulus around the meridian `{1} × S¹` of the torus. -/
noncomputable def annulus (p : Circle × ℝ) : Circle × Circle := (Circle.exp (arctan p.2), p.1)

theorem isOpenEmbedding_annulus : IsOpenEmbedding annulus := by
  have h1 : IsOpenEmbedding arctan := by
    refine ⟨arctan_strictMono.isEmbedding_of_ordConnected ?_, ?_⟩
    · rw [range_arctan]; exact ordConnected_Ioo
    · rw [range_arctan]; exact isOpen_Ioo
  have h2 : IsOpenEmbedding fun s : ℝ => Circle.exp (arctan s) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun s t hst => ?_)
      (isLocalHomeomorph_circleExp.isOpenMap.comp h1.isOpenMap)
    refine arctan_injective (Circle.exp_injOn_Icc (a := -(π / 2)) (b := π / 2) (by linarith [pi_pos])
      ⟨(neg_pi_div_two_lt_arctan s).le, (arctan_lt_pi_div_two s).le⟩
      ⟨(neg_pi_div_two_lt_arctan t).le, (arctan_lt_pi_div_two t).le⟩ hst)
  exact (h2.prodMap .id).comp (Homeomorph.prodComm _ _).isOpenEmbedding

theorem annulus_core : annulus '' {p | p.2 = 0} = meridian 0 := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨u, s⟩, rfl : s = 0, h⟩
    simpa [meridian, annulus, eq_comm] using (Prod.ext_iff.1 h).1
  · intro h
    exact ⟨(w, 0), rfl, by simpa [meridian, annulus, eq_comm] using h⟩

theorem mem_annulus {θ : ℝ} (hθ : θ ∈ Ioo (-1) 1) (w : Circle) :
    annulus (w, tan θ) = (Circle.exp θ, w) := by
  simp only [annulus]
  rw [arctan_tan (by linarith [pi_gt_three, hθ.1]) (by linarith [pi_gt_three, hθ.2])]

/-- On the torus with a meridian, an arc that leaves the meridian to the right and comes back from
the right is returning. -/
theorem isReturningArc_torus : IsReturningArc (fun _ : Unit => meridian 0)
    (fun t => (Circle.exp (t * (1 - t)), Circle.exp t)) () 0 1 := by
  have h0 : ∀ t ∈ Ioo (0 : ℝ) 1, t * (1 - t) ∈ Ioo 0 1 := fun t ht =>
    ⟨mul_pos ht.1 (by linarith [ht.2]), by nlinarith [ht.1, ht.2]⟩
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, (Circle.exp (t * (1 - t)), Circle.exp t) ∈
      annulus '' {p | 0 < p.2} := fun t ht =>
    ⟨(Circle.exp t, tan (t * (1 - t))), tan_pos_of_pos_of_lt_pi_div_two (h0 t ht).1
      (by linarith [pi_gt_three, (h0 t ht).2]), mem_annulus ⟨by linarith [(h0 t ht).1], (h0 t ht).2⟩ _⟩
  exact {
    lt := one_pos
    continuousOn := by fun_prop
    mem_left := by simp [meridian]
    mem_right := by simp [meridian]
    notMem := fun t ht _ h => (h0 t ht).1.ne' (Circle.exp_injOn_Icc (a := 0) (b := 1)
      (by linarith [pi_gt_three]) (Ioo_subset_Icc_self (h0 t ht)) (by simp) h)
    same_side := ⟨annulus, isOpenEmbedding_annulus, annulus_core,
      by filter_upwards [Ioo_mem_nhdsGT one_pos] using key,
      by filter_upwards [Ioo_mem_nhdsLT one_pos] using key⟩ }

/-- An arc that crosses another curve of the system is not returning. -/
theorem not_isReturningArc_two_meridians : ¬ IsReturningArc (fun j : Fin 2 => meridian (3 / 16 * j))
    (fun t => (Circle.exp (t * (1 - t)), Circle.exp t)) 0 0 1 := by
  intro h
  refine h.notMem (1 / 4) (by norm_num) 1 ?_
  simp only [meridian, mem_ofPred_eq]
  norm_num

/-- On the torus with a meridian, an arc that goes once around the torus leaves the meridian on one
side and comes back on the other, so it is not returning. -/
theorem not_isReturningArc_around : ¬ IsReturningArc (fun _ : Unit => meridian 0)
    (fun t => (Circle.exp (2 * π * t), 1)) () 0 1 := by
  intro h
  have hdisj : ∀ x, x ∈ annulus '' {p | 0 < p.2} → x ∉ annulus '' {p | p.2 < 0} := by
    rintro _ ⟨p, hp : 0 < p.2, rfl⟩ ⟨p', hp' : p'.2 < 0, h⟩
    exact lt_asymm hp (isOpenEmbedding_annulus.injective h ▸ hp')
  rcases same_side_of_annulus h isOpenEmbedding_annulus annulus_core with ⟨-, h1⟩ | ⟨h1, -⟩
  · obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsLT (show (9 / 10 : ℝ) < 1 by norm_num))).exists
    have h2 : 2 * π * t - 2 * π ∈ Ioo (-1) 0 :=
      ⟨by nlinarith [pi_gt_three, pi_lt_four, ht'.1], by nlinarith [pi_pos, ht'.2]⟩
    refine hdisj _ ht ⟨(1, tan (2 * π * t - 2 * π)), tan_neg_of_neg_of_pi_div_two_lt h2.2
      (by linarith [pi_gt_three, h2.1]), ?_⟩
    rw [mem_annulus ⟨h2.1, by linarith [h2.2]⟩, Circle.exp_sub_two_pi]
  · obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num))).exists
    have h2 : 2 * π * t ∈ Ioo 0 1 :=
      ⟨by have := ht'.1; positivity, by nlinarith [pi_gt_three, pi_lt_four, ht'.1, ht'.2]⟩
    exact hdisj _ ⟨(1, tan (2 * π * t)), tan_pos_of_pos_of_lt_pi_div_two h2.1
      (by linarith [pi_gt_three, h2.2]), mem_annulus ⟨by linarith [h2.1], h2.2⟩ _⟩ ht

end Published2.ReturningArcSanity
