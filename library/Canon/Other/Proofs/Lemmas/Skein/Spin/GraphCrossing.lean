import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CrossingBump
import Canon.Other.Proofs.Lemmas.Skein.Spin.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Spin.Splice

/-!
# The crossing of two graph knots

Push the left loop of a splice pair off the centre by the bump of the crossing model and put the
right loop in a thin slab of times. Their graph knots form a crossing in a cube over the chart,
whose A-smoothing is the spliced knot. So a sign that flips at Kauffman triples takes on the graph
knot of the spliced loop minus the product of its values on the two.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- The horizontal vector `v` at the time `x` of the circle. -/
def horizontalPoint (v : TangentBundle I F) (x : ℝ) :
    TangentBundle (I.prod (𝓡 1)) (F × Circle) :=
  horizontalBand (fun _ => v) (fun _ => x) 0

omit [IsManifold I ∞ F] in
lemma horizontalPoint_add_int (v : TangentBundle I F) (x : ℝ) (k : ℤ) :
    horizontalPoint v (x + k) = horizontalPoint v x := by
  simp only [horizontalPoint, horizontalBand,
    show turnExp (x + k) = turnExp x from turnExp_eq_turnExp.2 ⟨k, rfl⟩]

omit [IsManifold I ∞ F] in
lemma horizontalBand_eq (u : ℝ → TangentBundle I F) (β : ℝ → ℝ) (t : ℝ) :
    horizontalBand u β t = horizontalPoint (u t) (β t) := rfl

/-- The left loop pushed along the second axis by `r` times the bump. -/
def bumpLoop (I : ModelWithCorners ℝ E H) [IsManifold I ∞ F] (ψ : ℝ × ℝ → F) (c : ℝ)
    (u : ℝ → TangentBundle I F) (r t : ℝ) : TangentBundle I F :=
  open Classical in
  if ∃ k : ℤ, |t - k| ≤ c then chartVector I ψ (0, r * crossingBump (c / 4) 0 t) else u t

namespace IsSplicePair

variable {ψ : ℝ × ℝ → F} {c : ℝ} {u w : ℝ → TangentBundle I F} (h : IsSplicePair ψ c u w)
include h

lemma crossingBump_eq {t : ℝ} {k : ℤ} (ht : |t - k| < 1 / 2) :
    crossingBump (c / 4) 0 t = bend (((t - k) / (c / 4)) ^ 2) := by
  have := h.pos
  have e := crossingBump_add (c / 4) 0 ht k
  rwa [zero_add, sub_add_cancel] at e

lemma crossingBump_eq_zero {t : ℝ} (ht : ∀ k : ℤ, c / 8 ≤ |t - k|) :
    crossingBump (c / 4) 0 t = 0 := by
  rcases crossingBump_cases h.delta.1 0 t with h0 | ⟨b, k, hb, rfl, -⟩
  · exact h0
  · have := ht k
    rw [zero_add, add_sub_cancel_right] at this
    linarith

omit h in
lemma bumpLoop_near (r : ℝ) {t : ℝ} {k : ℤ} (ht : |t - k| ≤ c) :
    bumpLoop I ψ c u r t = chartVector I ψ (0, r * crossingBump (c / 4) 0 t) :=
  if_pos ⟨k, ht⟩

lemma bumpLoop_eq_of_zero {r t : ℝ} (ht : r * crossingBump (c / 4) 0 t = 0) :
    bumpLoop I ψ c u r t = u t := by
  unfold bumpLoop
  split_ifs with hk
  · obtain ⟨k, hk⟩ := hk
    rw [ht, h.left_eq_of_near hk]
    rfl
  · rfl

lemma contMDiff_bumpLoop :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ => bumpLoop I ψ c u p.1 p.2 := by
  have hB := contDiff_crossingBump h.delta.1 (show c / 4 < 1 / 2 by linarith [h.le]) 0
  intro p
  by_cases hk : ∃ k : ℤ, |p.2 - k| < c
  · obtain ⟨k, hk⟩ := hk
    have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        fun q : ℝ × ℝ => chartVector I ψ (0, q.1 * crossingBump (c / 4) 0 q.2) := by
      refine (h.smooth_chart.contMDiff_tangentMap (m := ∞) (by simp)).comp ?_
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)).comp
        ((contDiff_const.prodMk (contDiff_fst.mul (hB.comp contDiff_snd))).prodMk
          contDiff_const).contMDiff
    refine (hg p).congr_of_eventuallyEq ?_
    filter_upwards [(show Continuous fun q : ℝ × ℝ => |q.2 - k| by fun_prop).continuousAt
      |>.eventually_lt continuousAt_const hk] with q hq
    exact bumpLoop_near q.1 hq.le
  · push Not at hk
    refine ((h.smooth_left.comp contDiff_snd.contMDiff) p).congr_of_eventuallyEq ?_
    filter_upwards [(show Continuous fun q : ℝ × ℝ => |q.2 - p.2| by fun_prop).continuousAt
      |>.eventually_lt continuousAt_const (show |p.2 - p.2| < c / 2 by simp [h.pos])] with q hq
    refine h.bumpLoop_eq_of_zero ?_
    rw [h.crossingBump_eq_zero fun k => ?_, mul_zero]
    linarith [abs_sub_le p.2 q.2 (k : ℝ), abs_sub_comm p.2 q.2, hk k, h.pos]

lemma periodic_bumpLoop (r : ℝ) : Periodic (bumpLoop I ψ c u r) 1 := fun t => by
  by_cases hk : ∃ k : ℤ, |t - k| ≤ c
  · obtain ⟨k, hk⟩ := hk
    rw [bumpLoop_near r hk,
      bumpLoop_near r (k := k + 1) (by push_cast; simpa using hk),
      periodic_crossingBump (c / 4) 0 t]
  · unfold bumpLoop
    rw [if_neg hk, if_neg (fun ⟨k, e⟩ => hk ⟨k - 1, by
      push_cast; simpa [sub_sub_eq_add_sub] using e⟩), h.periodic_left t]

lemma bumpLoop_ne_zero (r t : ℝ) : (bumpLoop I ψ c u r t).2 ≠ 0 := by
  by_cases hk : ∃ k : ℤ, |t - k| ≤ c
  · obtain ⟨k, hk⟩ := hk
    rw [bumpLoop_near r hk]
    intro e
    exact one_ne_zero (α := ℝ) (Prod.ext_iff.1 (h.injective_chart _ (e.trans (map_zero _).symm))).2
  · rw [show bumpLoop I ψ c u r t = u t from if_neg hk]
    exact h.ne_zero_left t

lemma isHorizontalKnot_bumpLoop (r : ℝ) : IsHorizontalKnot (bumpLoop I ψ c u r) id :=
  isHorizontalKnot_graph (h.contMDiff_bumpLoop.comp (contDiff_const.prodMk contDiff_id).contMDiff)
    (h.periodic_bumpLoop r) (h.bumpLoop_ne_zero r)

/-- The left loop pushed off by the bump has a graph knot isotopic to that of the loop. -/
lemma isIsotopic_bumpLoop :
    (isHorizontalKnot_graph h.smooth_left h.periodic_left h.ne_zero_left).knot.IsIsotopic
      (h.isHorizontalKnot_bumpLoop 1).knot :=
  isIsotopic_knot_of_family h.contMDiff_bumpLoop contDiff_snd
    (fun r _ => h.isHorizontalKnot_bumpLoop r) _ _
    (fun _ => h.bumpLoop_eq_of_zero (zero_mul _)) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- The right loop in a slab of times of width `η`. -/
lemma isHorizontalKnot_slab {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    IsHorizontalKnot w fun t => η * slabHeight c t := by
  have hc := h.pos
  have hc' := h.le
  refine ⟨h.smooth_right, h.periodic_right,
    contDiff_const.mul (contDiff_slabHeight hc (by linarith)),
    fun t => ⟨0, by rw [slabHeight_periodic t]; simp⟩, fun s t hst ⟨k, hk⟩ => ?_,
    h.ne_zero_right, fun t ht => ?_⟩
  · have hb : ∀ x, |η * slabHeight c x| ≤ 1 / 4 := fun x => by
      rw [abs_mul, abs_of_pos hη]
      nlinarith [abs_slabHeight_le (c := c) x, abs_nonneg (slabHeight c x)]
    obtain ⟨b1, b2⟩ := abs_le.1 (hb s)
    obtain ⟨b3, b4⟩ := abs_le.1 (hb t)
    rw [int_eq_zero (n := k) (by linarith) (by linarith)] at hk
    simp only [Int.cast_zero, add_zero, mul_eq_mul_left_iff, hη.ne', or_false] at hk
    by_cases hnear : ∃ m : ℤ, |s - m| ≤ c ∨ |t - m| ≤ c
    · obtain ⟨m, hm⟩ := hnear
      have key : ∀ {a b : ℝ}, |a - m| ≤ c → (w a).proj = (w b).proj → ∃ k : ℤ, b = a + k := by
        intro a b ha e
        rw [h.right_eq_of_near ha] at e
        obtain ⟨m', hm'⟩ := h.right_meets b
          ⟨(a - m, 0), ⟨abs_le.1 ha, by norm_num⟩, e⟩
        rw [h.right_eq_of_near hm'] at e
        have e' : a - m = b - m' :=
          congrArg Prod.fst (h.isOpenEmbedding.injective (a₁ := ((a - m, 0) : ℝ × ℝ)) e)
        exact ⟨m' - m, by push_cast; linarith⟩
      rcases hm with hm | hm
      · exact key hm hst
      · obtain ⟨n, hn⟩ := key hm hst.symm
        exact ⟨-n, by push_cast; linarith⟩
    · push Not at hnear
      have mid : ∀ {x : ℝ}, (∀ m : ℤ, c < |x - m|) →
          slabHeight c x = x - ⌊x⌋ - 1 / 2 := fun {x} hx => by
        have h1 := hx ⌊x⌋
        have h2 := hx (⌊x⌋ + 1)
        rw [abs_of_nonneg (by linarith [Int.floor_le x])] at h1
        push_cast at h2
        rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])] at h2
        exact slabHeight_eq hc (by linarith) (by linarith)
      rw [mid fun m => (hnear m).1, mid fun m => (hnear m).2] at hk
      exact ⟨⌊t⌋ - ⌊s⌋, by push_cast; linarith⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, |t - m| < c := by
      by_contra! hfar
      have hev : (fun x => η * slabHeight c x) =ᶠ[𝓝 t] fun x => η * (x - ⌊t⌋ - 1 / 2) := by
        have h1 := hfar ⌊t⌋
        have h2 := hfar (⌊t⌋ + 1)
        rw [abs_of_nonneg (by linarith [Int.floor_le t])] at h1
        push_cast at h2
        rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one t])] at h2
        filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) + 3 * c / 4 < t by linarith)
          (show t < ⌊t⌋ + 1 - 3 * c / 4 by linarith)] with x hx
        rw [slabHeight_eq hc hx.1.le hx.2.le]
      rw [hev.deriv_eq, ((((hasDerivAt_id' t).sub_const _).sub_const _).const_mul η).deriv,
        mul_one] at ht
      exact hη.ne' ht
    have hev : (fun x => w x) =ᶠ[𝓝 t] fun x => segmentVector I ψ (x - m) := by
      filter_upwards [(show Continuous fun x : ℝ => |x - m| by fun_prop).continuousAt
        |>.eventually_lt continuousAt_const hm] with x hx
      exact h.right_eq_of_near hx.le
    rw [show w t = _ from hev.self_of_nhds, show curveVelocity I (fun v => (w v).proj) t =
      curveVelocity I (fun x => (segmentVector I ψ (x - m)).proj) t from
        congrArg (fun L : ℝ →L[ℝ] E => L 1)
          ((hev.fun_comp Bundle.TotalSpace.proj).mfderiv_eq (I := 𝓘(ℝ)) (I' := I)),
      h.curveVelocity_segmentVector (y := fun x => x - (m : ℝ)) (by fun_prop)]
    exact h.linearIndependent_segment (by simp) _

/-- The time of the right loop in the slab that the crossing uses. -/
lemma isHorizontalKnot_slab_eighth : IsHorizontalKnot w fun t => c / 8 * slabHeight c t :=
  h.isHorizontalKnot_slab (by linarith [h.pos]) (by linarith [h.le])

lemma disjoint_slab : Disjoint (h.isHorizontalKnot_bumpLoop 1).knot.image
    h.isHorizontalKnot_slab_eighth.knot.image := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
  rw [IsHorizontalKnot.support_knot] at ha hb
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain ⟨k, hk⟩ := turnExp_eq_turnExp.1 e2
  simp only [id_eq] at hk
  have hc := h.pos
  have hy : |c / 8 * slabHeight c y| ≤ c / 16 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < c / 8)]
    nlinarith [abs_slabHeight_le (c := c) y, abs_nonneg (slabHeight c y)]
  have ht : |t - (-k : ℤ)| ≤ c / 16 := by
    push_cast
    rw [sub_neg_eq_add, ← hk]
    exact hy
  change (w y).proj = (bumpLoop I ψ c u 1 t).proj at e1
  rw [bumpLoop_near 1 (ht.trans (by linarith)), proj_chartVector, one_mul,
    h.crossingBump_eq (lt_of_le_of_lt ht (by linarith [h.le]))] at e1
  set B := bend (((t - ((-k : ℤ) : ℝ)) / (c / 4)) ^ 2) with hB
  have hBpos : 0 < B := by
    refine bend_pos ?_
    rw [← sq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < c / 4)]
    have : |t - ((-k : ℤ) : ℝ)| / (c / 4) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith [div_nonneg (abs_nonneg (t - ((-k : ℤ) : ℝ))) (by linarith : (0 : ℝ) ≤ c / 4)]
  obtain ⟨m, hm⟩ := h.right_meets y
    ⟨(0, B), ⟨⟨by linarith, hc.le⟩, by linarith, (bend_le _).trans (by norm_num)⟩, e1.symm⟩
  rw [h.right_eq_of_near hm] at e1
  have := congrArg Prod.snd (h.isOpenEmbedding.injective (a₁ := ((y - m, 0) : ℝ × ℝ)) e1)
  exact hBpos.ne this

omit h in
/-- The parts of the two knots outside the cube. -/
private def outerPoints (c : ℝ) (u w : ℝ → TangentBundle I F) :
    Set (TangentBundle (I.prod (𝓡 1)) (F × Circle)) :=
  (fun t => horizontalPoint (u t) t) '' {t | c / 4 ≤ |t| ∧ |t| ≤ 1 / 2} ∪
    (fun t => horizontalPoint (w t) (c / 8 * slabHeight c t)) '' {t | c / 4 ≤ |t| ∧ |t| ≤ 1 / 2}

lemma disjoint_outerPoints : Disjoint (Bundle.TotalSpace.proj '' outerPoints c u w)
    (graphCrossingChart ψ (c / 4) '' modelBox) := by
  have hc := h.pos
  have hc' := h.le
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [graphCrossingChart, Torus.squash_eq_self (hp 0).le] at e1 e2
  have hp0 : |c / 4 * p 0| < c / 4 := by
    rw [abs_mul, abs_of_pos h.delta.1]; exact mul_lt_of_lt_one_right h.delta.1 (hp 0)
  have hp1 : |c / 4 * p 1| < c / 4 := by
    rw [abs_mul, abs_of_pos h.delta.1]; exact mul_lt_of_lt_one_right h.delta.1 (hp 1)
  rcases hz with ⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨t, ⟨ht1, ht2⟩, rfl⟩
  · obtain ⟨k, hk⟩ := turnExp_eq_turnExp.1 e2
    obtain ⟨a1, a2⟩ := abs_lt.1 hp0
    obtain ⟨b1, b2⟩ := abs_le.1 ht2
    rw [int_eq_zero (n := k) (by linarith) (by linarith), Int.cast_zero, add_zero] at hk
    rw [hk] at hp0
    linarith
  · change ψ (c / 4 * p 1, p 2) = (w t).proj at e1
    obtain ⟨m, hm⟩ := h.right_meets t ⟨(c / 4 * p 1, p 2),
      ⟨⟨by linarith [(abs_lt.1 hp1).1], by linarith [(abs_lt.1 hp1).2]⟩,
        abs_le.1 (hp 2).le⟩, e1⟩
    obtain ⟨a1, a2⟩ := abs_le.1 hm
    obtain ⟨b1, b2⟩ := abs_le.1 ht2
    obtain rfl := int_eq_zero (n := m) (by linarith) (by linarith)
    rw [h.right_eq_of_near hm] at e1
    have := congrArg Prod.fst (h.isOpenEmbedding.injective (a₂ := ((t - (0 : ℤ), 0) : ℝ × ℝ)) e1)
    simp only [Int.cast_zero, sub_zero] at this
    rw [this] at hp1
    linarith

lemma point_left {t : ℝ} (ht : c / 4 ≤ |t|) (ht' : |t| ≤ 1 / 2) :
    bumpLoop I ψ c u 1 t = u t := by
  refine h.bumpLoop_eq_of_zero ?_
  rw [one_mul, h.crossingBump_eq_zero fun k => ?_]
  rcases eq_or_ne k 0 with rfl | hk
  · simp; linarith [h.pos]
  · have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    linarith [abs_sub_abs_le_abs_sub (k : ℝ) t, abs_sub_comm (k : ℝ) t, h.le]

/-- The two knots are the crossing in the cube and the outer points. -/
lemma support_union_eq :
    ((h.isHorizontalKnot_bumpLoop 1).knot.union h.isHorizontalKnot_slab_eighth.knot
        h.disjoint_slab).support =
      outerPoints c u w ∪ localPiece (graphCrossingChart ψ (c / 4)) crossingModel := by
  have hc := h.pos
  have hc' := h.le
  have hd := h.delta.1
  rw [FramedLink.support_union, IsHorizontalKnot.support_knot, IsHorizontalKnot.support_knot]
  have left : ∀ {t : ℝ}, |t| < c / 4 → horizontalPoint (bumpLoop I ψ c u 1 t) t =
      tangentMap (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ (c / 4))
        ⟨modelPoint (t / (c / 4)) 0 (bend ((t / (c / 4)) ^ 2)), vertical⟩ := fun {t} ht => by
    have hsq : Torus.squash (t / (c / 4)) = t / (c / 4) := Torus.squash_eq_self (by
      rw [abs_div, abs_of_pos hd, div_le_one hd]; exact ht.le)
    have h0 : |t - ((0 : ℤ) : ℝ)| ≤ c := by
      rw [Int.cast_zero, sub_zero]; linarith
    rw [tangentMap_graphCrossingChart h.smooth_chart, bumpLoop_near 1 h0, one_mul,
      h.crossingBump_eq (h0.trans_lt (by linarith))]
    simp only [modelPoint_zero, modelPoint_one, modelPoint_two, mul_zero, hsq, Int.cast_zero,
      sub_zero, mul_div_cancel₀ _ hd.ne']
    rfl
  have right : ∀ {t : ℝ}, |t| < c / 4 → horizontalPoint (w t) (c / 8 * slabHeight c t) =
      tangentMap (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ (c / 4))
        ⟨modelPoint 0 (t / (c / 4)) 0, vertical⟩ := fun {t} ht => by
    rw [tangentMap_graphCrossingChart h.smooth_chart, h.right_eq t (ht.le.trans (by linarith)),
      slabHeight_eq_zero hc (by linarith) (k := 0) (by simpa using ht.le.trans (by linarith))]
    simp only [modelPoint_zero, modelPoint_one, modelPoint_two, mul_zero,
      Torus.squash_eq_self (show |(0 : ℝ)| ≤ 1 by simp), mul_div_cancel₀ _ hd.ne']
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · have e : horizontalBand (bumpLoop I ψ c u 1) id s =
          horizontalPoint (bumpLoop I ψ c u 1 (s - round s)) (s - round s) := by
        rw [horizontalBand_eq, show bumpLoop I ψ c u 1 (s - round s) = bumpLoop I ψ c u 1 s by
          simpa using (h.periodic_bumpLoop 1).sub_int_mul_eq (x := s) (round s), id,
          ← horizontalPoint_add_int _ (s - round s) (round s), sub_add_cancel]
      rw [e]
      rcases lt_or_ge |s - round s| (c / 4) with hs | hs
      · refine .inr ⟨_, ⟨.inl ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2 ⟨?_, by simp, ?_⟩⟩,
          (left hs).symm⟩
        · rw [abs_div, abs_of_pos hd, div_lt_one hd]; exact hs
        · rw [abs_of_nonneg (bend_nonneg _)]; exact (bend_le _).trans_lt (by norm_num)
      · rw [h.point_left hs (abs_sub_round s)]
        exact .inl (.inl ⟨_, ⟨hs, abs_sub_round s⟩, rfl⟩)
    · have e : horizontalBand w (fun t => c / 8 * slabHeight c t) s =
          horizontalPoint (w (s - round s)) (c / 8 * slabHeight c (s - round s)) := by
        rw [horizontalBand_eq, show w (s - round s) = w s by
          simpa using h.periodic_right.sub_int_mul_eq (x := s) (round s),
          show slabHeight c (s - round s) = slabHeight c s by
          simpa using slabHeight_periodic.sub_int_mul_eq (x := s) (round s)]
      rw [e]
      rcases lt_or_ge |s - round s| (c / 4) with hs | hs
      · refine .inr ⟨_, ⟨.inr ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2 ⟨by simp, ?_, by simp⟩⟩,
          (right hs).symm⟩
        rw [abs_div, abs_of_pos hd, div_lt_one hd]; exact hs
      · exact .inl (.inr ⟨_, ⟨hs, abs_sub_round s⟩, rfl⟩)
  · rintro z ((⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨t, -, rfl⟩) | ⟨p, ⟨hp, hbox⟩, rfl⟩)
    · exact .inl ⟨t, by rw [horizontalBand_eq, h.point_left h1 h2]; rfl⟩
    · exact .inr ⟨t, rfl⟩
    rcases hp with ⟨p1, p2⟩ | ⟨p0, p2⟩
    · refine .inl ⟨c / 4 * p 0, ?_⟩
      rw [horizontalBand_eq, id, left (by
        rw [abs_mul, abs_of_pos hd]; exact mul_lt_of_lt_one_right hd (hbox 0))]
      rw [mul_div_cancel_left₀ _ hd.ne', ← p2,
        ← eq_modelPoint_iff.2 ⟨rfl, p1, rfl⟩]
    · refine .inr ⟨c / 4 * p 1, ?_⟩
      rw [horizontalBand_eq, right (by
        rw [abs_mul, abs_of_pos hd]; exact mul_lt_of_lt_one_right hd (hbox 1))]
      rw [mul_div_cancel_left₀ _ hd.ne', ← eq_modelPoint_iff.2 ⟨p0, rfl, p2⟩]

omit h in
lemma spliceTime_zero (τ : ℝ) : spliceTime c (c / 8) 0 τ =
    2 * τ - 1 - cornerY (c / 4) (2 * τ - 1) +
      c / 8 * slabHeight c (cornerY (c / 4) (2 * τ - 1)) := by
  rw [spliceTime]; ring

/-- At an even centre the spliced knot runs along the left loop, turns and takes the right. -/
lemma point_even {σ : ℝ} (hσ : |σ| ≤ 1 / 2) :
    horizontalBand (spliceLoop (c / 4) u w) (spliceTime c (c / 8) 0) ((σ + 1) / 2) =
      if |σ| < c / 4 then tangentMap (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ (c / 4))
        ⟨smoothingArc (-1) ((σ / (c / 4) + 1) / 2), vertical⟩
      else if σ < 0 then horizontalPoint (u σ) σ
      else horizontalPoint (w σ) (c / 8 * slabHeight c σ) := by
  have hc := h.pos
  have hc' := h.le
  have hd := h.delta.1
  have e2 : 2 * ((σ + 1) / 2) - 1 = σ := by ring
  have hY := cornerY_even hd h.delta.2 0 (s := σ) (by simp; linarith)
  simp only [Int.cast_zero, mul_zero, sub_zero, add_zero] at hY
  rw [horizontalBand_eq, spliceTime_zero, e2]
  split_ifs with h1 h2
  · have hW := mul_width_lt hd h1
    have hW' := mul_pos hd (smoothingWidth_pos (σ / (c / 4)))
    obtain ⟨a1, a2⟩ := abs_lt.1 h1
    rw [h.spliceLoop_segment (k := 0) (m := 0) (τ := (σ + 1) / 2)
        (by
            rw [e2, hY]; simp only [Int.cast_zero, sub_zero]
            exact abs_le.2 ⟨by linarith, by linarith⟩)
        (by
            rw [e2, hY]; simp only [Int.cast_zero, sub_zero]
            exact abs_le.2 ⟨by linarith, by linarith⟩),
      tangentMap_graphCrossingChart h.smooth_chart, e2,
      slabHeight_eq_zero hc (by linarith) (k := 0)
        (by
            rw [hY]; simp only [Int.cast_zero, sub_zero]
            exact abs_le.2 ⟨by linarith, by linarith⟩)]
    have es : σ / (c / 4) * (c / 4) = σ := div_mul_cancel₀ _ hd.ne'
    have hp0 : c / 4 * smoothingArc (-1) ((σ / (c / 4) + 1) / 2) 0 = σ - cornerY (c / 4) σ := by
      rw [hY]
      simp only [smoothingArc, ContinuousMap.coe_mk, modelPoint_zero]
      rw [show 2 * ((σ / (c / 4) + 1) / 2) - 1 = σ / (c / 4) by ring]
      linear_combination (1 / 2 : ℝ) * es
    have hp1 : c / 4 * smoothingArc (-1) ((σ / (c / 4) + 1) / 2) 1 = cornerY (c / 4) σ := by
      rw [hY]
      simp only [smoothingArc, ContinuousMap.coe_mk, modelPoint_one]
      rw [show 2 * ((σ / (c / 4) + 1) / 2) - 1 = σ / (c / 4) by ring]
      linear_combination (1 / 2 : ℝ) * es
    rw [Torus.squash_eq_self, hp0, hp1, Int.cast_zero, sub_zero, mul_zero, add_zero]
    · rfl
    · refine le_of_mul_le_mul_left ?_ hd
      rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, hp0, hY]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · push Not at h1
    rw [mul_smoothingWidth_of_half_le hd (by linarith), abs_of_neg h2] at hY
    have hY0 : cornerY (c / 4) σ = ((0 : ℤ) : ℝ) := by rw [hY]; simp
    rw [spliceLoop, e2, if_pos ⟨0, hY0⟩, hY0,
      slabHeight_eq_zero hc (by linarith) (k := 0) (by simp; linarith)]
    simp
  · push Not at h1 h2
    rw [mul_smoothingWidth_of_half_le hd (by linarith), abs_of_nonneg h2] at hY
    rw [abs_of_nonneg h2] at h1 hσ
    have hY' : cornerY (c / 4) σ = σ := by rw [hY]; ring
    rw [spliceLoop, e2, hY', if_neg fun ⟨j, hj⟩ => by
      rw [hj] at h1 hσ
      have := int_eq_zero (n := j) (by linarith) (by linarith)
      rw [this, Int.cast_zero] at h1
      linarith, sub_self, zero_add]

/-- At an odd centre the spliced knot ends the right loop, turns and starts the left. -/
lemma point_odd {σ : ℝ} (hσ : |σ| ≤ 1 / 2) :
    horizontalBand (spliceLoop (c / 4) u w) (spliceTime c (c / 8) 0) ((σ + 2) / 2) =
      if |σ| < c / 4 then tangentMap (𝓡 3) (I.prod (𝓡 1)) (graphCrossingChart ψ (c / 4))
        ⟨smoothingArc 1 ((σ / (c / 4) + 1) / 2), vertical⟩
      else if σ < 0 then horizontalPoint (w σ) (c / 8 * slabHeight c σ)
      else horizontalPoint (u σ) σ := by
  have hc := h.pos
  have hc' := h.le
  have hd := h.delta.1
  have e2 : 2 * ((σ + 2) / 2) - 1 = σ + 1 := by ring
  have hY := cornerY_odd hd h.delta.2 0 (s := σ + 1) (by simp; linarith)
  simp only [Int.cast_zero, mul_zero, zero_add, add_sub_cancel_right] at hY
  rw [horizontalBand_eq, spliceTime_zero, e2]
  split_ifs with h1 h2
  · have hW := mul_width_lt hd h1
    have hW' := mul_pos hd (smoothingWidth_pos (σ / (c / 4)))
    obtain ⟨a1, a2⟩ := abs_lt.1 h1
    rw [h.spliceLoop_segment (k := 0) (m := 1) (τ := (σ + 2) / 2)
        (by
            rw [e2, hY]; simp only [Int.cast_zero, sub_zero]
            exact abs_le.2 ⟨by linarith, by linarith⟩)
        (by rw [e2, hY]; simp only [Int.cast_one]; exact abs_le.2 ⟨by linarith, by linarith⟩),
      tangentMap_graphCrossingChart h.smooth_chart, e2,
      slabHeight_eq_zero hc (by linarith) (k := 1)
        (by rw [hY]; simp only [Int.cast_one]; exact abs_le.2 ⟨by linarith, by linarith⟩)]
    have es : σ / (c / 4) * (c / 4) = σ := div_mul_cancel₀ _ hd.ne'
    have hp0 : c / 4 * smoothingArc 1 ((σ / (c / 4) + 1) / 2) 0 =
        σ + 1 - cornerY (c / 4) (σ + 1) := by
      rw [hY]
      simp only [smoothingArc, ContinuousMap.coe_mk, modelPoint_zero]
      rw [show 2 * ((σ / (c / 4) + 1) / 2) - 1 = σ / (c / 4) by ring]
      linear_combination (1 / 2 : ℝ) * es
    have hp1 : c / 4 * smoothingArc 1 ((σ / (c / 4) + 1) / 2) 1 =
        cornerY (c / 4) (σ + 1) - 1 := by
      rw [hY]
      simp only [smoothingArc, ContinuousMap.coe_mk, modelPoint_one]
      rw [show 2 * ((σ / (c / 4) + 1) / 2) - 1 = σ / (c / 4) by ring]
      linear_combination (1 / 2 : ℝ) * es
    rw [Torus.squash_eq_self, hp0, hp1, Int.cast_one, mul_zero, add_zero]
    · rfl
    · refine le_of_mul_le_mul_left ?_ hd
      rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, hp0, hY]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · push Not at h1
    rw [mul_smoothingWidth_of_half_le hd (by linarith), abs_of_neg h2] at hY
    rw [abs_of_neg h2] at h1 hσ
    have hY' : cornerY (c / 4) (σ + 1) = σ + 1 := by rw [hY]; ring
    rw [spliceLoop, e2, hY', if_neg fun ⟨j, hj⟩ => by
      have := int_eq_zero (n := j - 1) (by push_cast; linarith) (by push_cast; linarith)
      rw [show (j : ℝ) = 1 by exact_mod_cast (sub_eq_zero.1 this)] at hj
      linarith, sub_self, zero_add, h.periodic_right σ, slabHeight_periodic σ]
  · push Not at h1 h2
    rw [mul_smoothingWidth_of_half_le hd (by linarith), abs_of_nonneg h2] at hY
    have hY0 : cornerY (c / 4) (σ + 1) = ((1 : ℤ) : ℝ) := by rw [hY]; simp
    rw [spliceLoop, e2, if_pos ⟨1, hY0⟩, hY0,
      slabHeight_eq_zero hc (by linarith) (k := 1) (by simp; linarith)]
    simp

/-- The spliced knot is the A-smoothing in the cube and the outer points. -/
lemma range_splice_eq :
    range (horizontalBand (spliceLoop (c / 4) u w) (spliceTime c (c / 8) 0)) =
      outerPoints c u w ∪ localPiece (graphCrossingChart ψ (c / 4)) smoothingModelA := by
  have hd := h.delta.1
  have hper : Periodic (horizontalBand (spliceLoop (c / 4) u w) (spliceTime c (c / 8) 0)) 1 :=
    ((h.isHorizontalKnot_splice (η := c / 8) (by linarith [h.pos]) (by linarith [h.pos])
      (left_mem_Icc.2 zero_le_one)).isFramedLinkBand.periodic 0)
  have arc : ∀ {σ : ℝ}, |σ| < c / 4 → (σ / (c / 4) + 1) / 2 ∈ Ioo (0 : ℝ) 1 := fun {σ} hs => by
    have : |σ / (c / 4)| < 1 := by rwa [abs_div, abs_of_pos hd, div_lt_one hd]
    obtain ⟨a, b⟩ := abs_lt.1 this
    constructor <;> linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨τ, rfl⟩
    obtain ⟨k, hk | hk⟩ := exists_abs_sub_le (2 * τ - 1)
    · rw [← hper.sub_int_mul_eq k (x := τ),
        show τ - (k : ℝ) * 1 = ((2 * τ - 1 - 2 * k) + 1) / 2 by ring, h.point_even hk]
      split_ifs with h1 h2
      · refine .inr ⟨_, ?_, rfl⟩
        rw [smoothingModelA_inter_modelBox]
        exact .inl (mem_image_of_mem _ (arc h1))
      · exact .inl (.inl ⟨_, ⟨not_lt.1 h1, hk⟩, rfl⟩)
      · exact .inl (.inr ⟨_, ⟨not_lt.1 h1, hk⟩, rfl⟩)
    · rw [← hper.sub_int_mul_eq k (x := τ),
        show τ - (k : ℝ) * 1 = ((2 * τ - 1 - (2 * k + 1)) + 2) / 2 by ring, h.point_odd hk]
      split_ifs with h1 h2
      · refine .inr ⟨_, ?_, rfl⟩
        rw [smoothingModelA_inter_modelBox]
        exact .inr (mem_image_of_mem _ (arc h1))
      · exact .inl (.inr ⟨_, ⟨not_lt.1 h1, hk⟩, rfl⟩)
      · exact .inl (.inl ⟨_, ⟨not_lt.1 h1, hk⟩, rfl⟩)
  · rintro z ((⟨t, ⟨h1, h2⟩, rfl⟩ | ⟨t, ⟨h1, h2⟩, rfl⟩) | ⟨p, hp, rfl⟩)
    · rcases lt_or_ge t 0 with ht | ht
      · exact ⟨_, by rw [h.point_even h2, if_neg (not_lt.2 h1), if_pos ht]⟩
      · exact ⟨_, by rw [h.point_odd h2, if_neg (not_lt.2 h1), if_neg (not_lt.2 ht)]⟩
    · rcases lt_or_ge t 0 with ht | ht
      · exact ⟨_, by rw [h.point_odd h2, if_neg (not_lt.2 h1), if_pos ht]⟩
      · exact ⟨_, by rw [h.point_even h2, if_neg (not_lt.2 h1), if_neg (not_lt.2 ht)]⟩
    rw [smoothingModelA_inter_modelBox] at hp
    have back : ∀ {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 → |c / 4 * (2 * v - 1)| < c / 4 ∧
        (c / 4 * (2 * v - 1) / (c / 4) + 1) / 2 = v := fun {v} hv => by
      refine ⟨?_, by rw [mul_div_cancel_left₀ _ hd.ne']; ring⟩
      rw [abs_mul, abs_of_pos hd]
      exact mul_lt_of_lt_one_right hd (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    rcases hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> obtain ⟨b1, b2⟩ := back hv
    · exact ⟨_, by rw [h.point_even (b1.le.trans (by linarith [h.le])), if_pos b1, b2]⟩
    · exact ⟨_, by rw [h.point_odd (b1.le.trans (by linarith [h.le])), if_pos b1, b2]⟩

/-- The spliced loop at time one of the straightening has strictly increasing time. -/
lemma deriv_spliceTime_one_pos (τ : ℝ) :
    0 < deriv (spliceTime c (c / 8) 1) τ := by
  have hY : HasDerivAt (fun t => cornerY (c / 4) (2 * t - 1))
      (deriv (cornerY (c / 4)) (2 * τ - 1) * 2) τ :=
    (((contDiff_cornerY h.delta.1 h.delta.2).differentiable (by simp) _).hasDerivAt.comp τ
      ((((hasDerivAt_id' τ).const_mul 2).sub_const 1).congr_deriv (mul_one 2)))
  rw [show spliceTime c (c / 8) 1 = fun t => (1 - c / 8) * (2 * t - 1 -
      cornerY (c / 4) (2 * t - 1)) + c / 8 * cornerY (c / 4) (2 * t - 1) from
    funext fun t => by rw [spliceTime]; ring,
    (((((hasDerivAt_id' τ).const_mul 2).sub_const 1).fun_sub hY).const_mul (1 - c / 8)
      |>.fun_add (hY.const_mul (c / 8))).deriv]
  obtain ⟨d1, d2⟩ := deriv_cornerY_mem h.delta.1 h.delta.2 (2 * τ - 1)
  nlinarith [h.pos, h.le]

/-- The spliced knot is isotopic to the graph knot of the spliced loop. -/
lemma isIsotopic_splice {η : ℝ} (hη : η = c / 8) :
    (h.isHorizontalKnot_splice (η := η) (by linarith [h.pos]) (by linarith [h.pos])
      (left_mem_Icc.2 zero_le_one)).knot.IsIsotopic
      (isHorizontalKnot_graph h.contMDiff_spliceLoop
        (spliceLoop_periodic h.periodic_left h.periodic_right _)
        (fun τ => h.spliceLoop_ne_zero _ τ)).knot := by
  subst hη
  have hc := h.pos
  have hc' := h.le
  have hη0 : 0 < c / 8 := by linarith
  have hη4 : c / 8 ≤ c / 4 := by linarith
  have hsm := h.contMDiff_spliceLoop.comp (contDiff_snd (E := ℝ) (F := ℝ) (n := ∞)).contMDiff
  have hY := (contDiff_cornerY h.delta.1 h.delta.2).comp
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2 - 1 by fun_prop)
  refine .trans _ (h.isHorizontalKnot_splice hη0 hη4 (right_mem_Icc.2 zero_le_one)).knot _ ?_ ?_
  · exact isIsotopic_knot_of_family hsm (B := fun p => spliceTime c (c / 8) p.1 p.2)
      (((contDiff_const.sub (contDiff_fst.mul contDiff_const)).mul
        ((show ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * p.2 - 1 by fun_prop).sub hY)).add
        (contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul
          ((contDiff_slabHeight hc (by linarith)).comp hY)).add (contDiff_fst.mul hY))))
      (fun r hr => h.isHorizontalKnot_splice hη0 hη4 hr) _ _ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
  · have hT : ContDiff ℝ ∞ (spliceTime c (c / 8) 1) :=
      (h.isHorizontalKnot_splice hη0 hη4 (right_mem_Icc.2 zero_le_one)).smooth_time
    refine isIsotopic_knot_of_family hsm
      (B := fun p => (1 - p.1) * spliceTime c (c / 8) 1 p.2 + p.1 * p.2)
      (((contDiff_const.sub contDiff_fst).mul (hT.comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_snd))
      (fun r hr => isHorizontalKnot_of_deriv_pos h.contMDiff_spliceLoop
        (spliceLoop_periodic h.periodic_left h.periodic_right _)
        (fun τ => h.spliceLoop_ne_zero _ τ)
        ((contDiff_const (c := 1 - r)).mul hT |>.add ((contDiff_const (c := r)).mul contDiff_id))
        (fun t => ?_) fun t => ?_)
      _ _ (fun _ => rfl) (fun _ => rfl) (fun t => by simp) fun t => by simp
    · simp only
      rw [spliceTime, spliceTime, show 2 * (t + 1) - 1 = 2 * t - 1 + 2 by ring, cornerY_add_two,
        slabHeight_periodic]
      ring
    · rw [(((hT.differentiable (by simp) t).hasDerivAt.const_mul (1 - r)).fun_add
        ((hasDerivAt_id' t).const_mul r)).deriv]
      rcases eq_or_lt_of_le hr.1 with e | e
      · subst e
        simpa using h.deriv_spliceTime_one_pos t
      · nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (h.deriv_spliceTime_one_pos t).le]

variable [FiniteDimensional ℝ E] [T2Space F]
  {o : ManifoldOrientation (I.prod (𝓡 1)) (F × Circle)}
  {ε : FramedLink (I.prod (𝓡 1)) (F × Circle) → ℤˣ}

/-- **The crossing.** A sign that flips at Kauffman triples takes on the graph knot of the spliced
loop minus the product of its values on the two loops. -/
theorem flipSign_splice (hE : finrank ℝ E = 2) (hε : IsFlipSign o ε) :
    ε (isHorizontalKnot_graph h.contMDiff_spliceLoop
        (spliceLoop_periodic h.periodic_left h.periodic_right _)
        (fun τ => h.spliceLoop_ne_zero _ τ)).knot =
      -(ε (isHorizontalKnot_graph h.smooth_left h.periodic_left h.ne_zero_left).knot *
        ε h.isHorizontalKnot_slab_eighth.knot) := by
  obtain ⟨LA, hA, hflip⟩ := exists_smoothing_flip (o := o) hε.flip
    (φ := graphCrossingChart ψ (c / 4)) (by simp [hE]) (contMDiff_graphCrossingChart h.smooth_chart)
    (injective_graphCrossingChart h.isOpenEmbedding.injective h.delta.1 (by linarith [h.le]))
    (injective_mfderiv_graphCrossingChart h.smooth_chart h.injective_chart h.delta.1)
    (K := outerPoints c u w)
    (L := (h.isHorizontalKnot_bumpLoop 1).knot.union h.isHorizontalKnot_slab_eighth.knot
      h.disjoint_slab)
    ⟨h.disjoint_outerPoints, h.support_union_eq⟩
  have hiso := FramedLink.isIsotopic_of_support_eq (L := LA)
    (L' := (h.isHorizontalKnot_splice (η := c / 8) (by linarith [h.pos]) (by linarith [h.pos])
      (left_mem_Icc.2 zero_le_one)).knot)
    (by rw [hA.2, IsHorizontalKnot.support_knot, h.range_splice_eq])
  rw [← hε.isotopic (h.isIsotopic_splice rfl), ← hε.isotopic hiso, hflip, hε.union,
    hε.isotopic h.isIsotopic_bumpLoop]

end IsSplicePair

end Canon.Skein

end
