import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact parts of regions with punctured complement

A compact part of a contractible open region is pictured as a point when its complement in the
region is the punctured region. Closed balls in larger open ones, and thickened finite stars of
segments in thinner open neighbourhoods, are such parts: both are cut out along the rays from the
centre by continuous radii.

## Main definitions

* `Canon.IsPuncturedRegion`

## Main results

* `Canon.isPuncturedRegion_ball`
* `Canon.exists_isPuncturedRegion_segments`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

/-- `R` is open and contractible, `K` a compact part of it whose complement in `R` is homeomorphic
to `R` without a point. -/
def IsPuncturedRegion {X : Type*} [TopologicalSpace X] (R K : Set X) : Prop :=
  IsOpen R ∧ ContractibleSpace R ∧ IsCompact K ∧ K ⊆ R ∧
    ∃ p ∈ R, Nonempty (↥(R \ K) ≃ₜ ↥(R \ {p}))

/-- Open embeddings carry such regions to such regions. -/
theorem IsPuncturedRegion.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) {R K : Set X} (h : IsPuncturedRegion R K) :
    IsPuncturedRegion (f '' R) (f '' K) := by
  obtain ⟨hR, hc, hK, hKR, p, hp, ⟨g⟩⟩ := h
  refine ⟨hf.isOpenMap _ hR, (hf.toIsEmbedding.homeomorphImage R).symm.contractibleSpace,
    hK.image hf.continuous, image_mono hKR, f p, mem_image_of_mem f hp, ⟨?_⟩⟩
  exact (Homeomorph.setCongr (image_sdiff hf.injective R K).symm).trans
    (((hf.toIsEmbedding.homeomorphImage (R \ K)).symm.trans g).trans
      ((hf.toIsEmbedding.homeomorphImage (R \ {p})).trans
        (Homeomorph.setCongr (by rw [image_sdiff hf.injective, image_singleton]))))

/-- Open embeddings pull such regions in their range back to such regions. -/
theorem IsPuncturedRegion.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) {R K : Set Y} (h : IsPuncturedRegion R K)
    (hRf : R ⊆ range f) : IsPuncturedRegion (f ⁻¹' R) (f ⁻¹' K) := by
  obtain ⟨hR, hc, hK, hKR, p, hp, ⟨g⟩⟩ := h
  obtain ⟨q, rfl⟩ := hRf hp
  have hsurj : ∀ {U : Set Y}, U ⊆ R → f '' (f ⁻¹' U) = U := fun hU =>
    image_preimage_eq_of_subset (hU.trans hRf)
  let e : ∀ U ⊆ R, ↥(f ⁻¹' U) ≃ₜ ↥U := fun U hU =>
    (hf.toIsEmbedding.homeomorphImage (f ⁻¹' U)).trans (Homeomorph.setCongr (hsurj hU))
  refine ⟨hR.preimage hf.continuous, (e R subset_rfl).contractibleSpace,
    hf.isInducing.isCompact_preimage' hK (hKR.trans hRf), preimage_mono hKR, q, hp, ⟨?_⟩⟩
  exact (Homeomorph.setCongr (preimage_sdiff f R K).symm).trans (((e _ sdiff_subset).trans g).trans
    ((e _ sdiff_subset).symm.trans (Homeomorph.setCongr (by
      ext x; simp [hf.injective.eq_iff]))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector of norm one along a vector, zero for zero. -/
private def unitAlong (v : E) : E := ‖v‖⁻¹ • v

private theorem unitAlong_smul {t : ℝ} (ht : 0 < t) (v : E) :
    unitAlong (t • v) = unitAlong v := by
  rw [unitAlong, unitAlong, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv,
    mul_comm t⁻¹, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private theorem continuousAt_unitAlong {v : E} (hv : v ≠ 0) : ContinuousAt unitAlong v :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv)).smul continuousAt_id

private theorem norm_unitAlong_le (v : E) : ‖unitAlong v‖ ≤ 1 := by
  rw [unitAlong, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The function that is one on the points at distance `f` from zero along the rays. -/
private theorem continuous_norm_div [FiniteDimensional ℝ E] {f : E → ℝ} (hf : Continuous f)
    (hf0 : ∀ v, 0 < f v) : Continuous fun v : E => ‖v‖ / f (unitAlong v) := by
  have := FiniteDimensional.proper ℝ E
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨m, -, hm⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hf.continuousOn
    have hlim : Tendsto (fun w : E => ‖w‖ / f m) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.div_const (f m)).tendsto (0 : E)
    rw [ContinuousAt, norm_zero, zero_div]
    exact squeeze_zero (fun w => div_nonneg (norm_nonneg _) (hf0 _).le) (fun w =>
      div_le_div_of_nonneg_left (norm_nonneg _) (hf0 m)
        (hm (mem_closedBall_zero_iff.2 (norm_unitAlong_le _)))) hlim
  · exact continuous_norm.continuousAt.div (hf.continuousAt.comp (continuousAt_unitAlong hv))
      (hf0 _).ne'

/-- Radii along the rays from a centre that are positive, continuous and one below the other cut
out a punctured region. -/
theorem isPuncturedRegion_radii [FiniteDimensional ℝ E] (c : E) {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hf0 : ∀ v, 0 < f v) (hfg : ∀ v, f v < g v) :
    IsPuncturedRegion {x | ‖x - c‖ < g (‖x - c‖⁻¹ • (x - c))}
      {x | ‖x - c‖ ≤ f (‖x - c‖⁻¹ • (x - c))} := by
  have := FiniteDimensional.proper ℝ E
  have hg0 : ∀ v, 0 < g v := fun v => (hf0 v).trans (hfg v)
  set R := {x : E | ‖x - c‖ < g (unitAlong (x - c))}
  set K := {x : E | ‖x - c‖ ≤ f (unitAlong (x - c))}
  change IsPuncturedRegion R K
  have hsub : Continuous fun x : E => x - c := continuous_id.sub continuous_const
  have hR : IsOpen R := by
    have : R = (fun x : E => ‖x - c‖ / g (unitAlong (x - c))) ⁻¹' Iio 1 := by
      ext x; exact (div_lt_one (hg0 _)).symm
    exact this ▸ isOpen_Iio.preimage ((continuous_norm_div hg hg0).comp hsub)
  have hKc : IsClosed K := by
    have : K = (fun x : E => ‖x - c‖ / f (unitAlong (x - c))) ⁻¹' Iic 1 := by
      ext x; exact (div_le_one (hf0 _)).symm
    exact this ▸ isClosed_Iic.preimage ((continuous_norm_div hf hf0).comp hsub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  have hKM : K ⊆ closedBall c M := fun x hx => mem_closedBall_iff_norm.2
    (hx.trans ((le_abs_self _).trans (hM _ (mem_closedBall_zero_iff.2 (norm_unitAlong_le _)))))
  have hstar : StarConvex ℝ c R := starConvex_iff_forall_pos (by simp [R, unitAlong, hg0]) |>.2
    fun x hx a b ha hb hab => by
      have e : a • c + b • x - c = b • (x - c) := by
        rw [← eq_sub_iff_add_eq] at hab
        rw [hab, sub_smul, one_smul, smul_sub]; abel
      show ‖_‖ < g _
      rw [e, unitAlong_smul hb, norm_smul, Real.norm_of_nonneg hb.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith)) hx
  have hc : c ∈ R := by simp [R, unitAlong, hg0]
  refine ⟨hR, hstar.contractibleSpace ⟨c, hc⟩,
    (isCompact_closedBall c M).of_isClosed_subset hKc hKM,
    fun x hx => lt_of_le_of_lt hx (hfg _), c, hc, ?_⟩
  let a : E → ℝ := fun v =>
    g (unitAlong v) * (‖v‖ - f (unitAlong v)) / ((g (unitAlong v) - f (unitAlong v)) * ‖v‖)
  let b : E → ℝ := fun v =>
    (f (unitAlong v) * g (unitAlong v) + ‖v‖ * (g (unitAlong v) - f (unitAlong v))) /
      (g (unitAlong v) * ‖v‖)
  have hK0 : ∀ x ∈ R \ K, x - c ≠ 0 := fun x hx h => hx.2 (by simp [K, h, unitAlong, (hf0 _).le])
  have ha : ∀ x ∈ R \ K, 0 < a (x - c) := fun x hx => by
    have h1 : f (unitAlong (x - c)) < ‖x - c‖ := not_le.1 hx.2
    exact div_pos (mul_pos (hg0 _) (by linarith))
      (mul_pos (by linarith [hfg (unitAlong (x - c))]) (norm_pos_iff.2 (hK0 x hx)))
  have hb : ∀ x ∈ R \ {c}, 0 < b (x - c) := fun x hx => by
    have hx0 : x - c ≠ 0 := sub_ne_zero.2 hx.2
    have := hfg (unitAlong (x - c))
    exact div_pos (add_pos (mul_pos (hf0 _) (hg0 _)) (mul_pos (norm_pos_iff.2 hx0) (by linarith)))
      (mul_pos (hg0 _) (norm_pos_iff.2 hx0))
  refine ⟨
    { toFun := fun x => ⟨c + a (x.1 - c) • (x.1 - c), ?_, ?_⟩
      invFun := fun x => ⟨c + b (x.1 - c) • (x.1 - c), ?_, ?_⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun x => Subtype.ext ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · obtain ⟨x, hx⟩ := x
    have hpos := ha x hx
    have hv := norm_pos_iff.2 (hK0 x hx)
    have hd : 0 < g (unitAlong (x - c)) - f (unitAlong (x - c)) :=
      sub_pos.2 (hfg _)
    show c + a (x - c) • (x - c) ∈ R
    show ‖_‖ < g _
    rw [add_sub_cancel_left, unitAlong_smul hpos, norm_smul, Real.norm_of_nonneg hpos.le]
    show g _ * (‖x - c‖ - f _) / ((g _ - f _) * ‖x - c‖) * ‖x - c‖ < _
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hd hv)]
    calc g _ * (‖x - c‖ - f _) * ‖x - c‖
        < g _ * (g _ - f _) * ‖x - c‖ :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hx.1 _) (hg0 _)) hv
      _ = g _ * ((g _ - f _) * ‖x - c‖) := mul_assoc _ _ _
  · obtain ⟨x, hx⟩ := x
    exact fun h => (smul_ne_zero (ha x hx).ne' (hK0 x hx)) (add_eq_left.1 h)
  · obtain ⟨x, hx⟩ := x
    have hpos := hb x hx
    have hv : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    have hd : 0 < g (unitAlong (x - c)) - f (unitAlong (x - c)) := sub_pos.2 (hfg _)
    show ‖_‖ < g _
    rw [add_sub_cancel_left, unitAlong_smul hpos, norm_smul, Real.norm_of_nonneg hpos.le]
    show (f _ * g _ + ‖x - c‖ * (g _ - f _)) / (g _ * ‖x - c‖) * ‖x - c‖ < _
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (hg0 _) hv)]
    calc (f _ * g _ + ‖x - c‖ * (g _ - f _)) * ‖x - c‖
        < (f _ * g _ + g _ * (g _ - f _)) * ‖x - c‖ :=
          mul_lt_mul_of_pos_right (add_lt_add_right (mul_lt_mul_of_pos_right hx.1 hd) _) hv
      _ = g _ * (g _ * ‖x - c‖) := by ring
  · obtain ⟨x, hx⟩ := x
    have hpos := hb x hx
    have hv : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    have hd : 0 < g (unitAlong (x - c)) - f (unitAlong (x - c)) := sub_pos.2 (hfg _)
    show ¬‖_‖ ≤ f _
    rw [not_le, add_sub_cancel_left, unitAlong_smul hpos, norm_smul, Real.norm_of_nonneg hpos.le]
    show f _ < (f _ * g _ + ‖x - c‖ * (g _ - f _)) / (g _ * ‖x - c‖) * ‖x - c‖
    rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos (hg0 _) hv)]
    calc f _ * (g _ * ‖x - c‖) = f _ * g _ * ‖x - c‖ := (mul_assoc _ _ _).symm
      _ < (f _ * g _ + ‖x - c‖ * (g _ - f _)) * ‖x - c‖ :=
          mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (mul_pos hv hd)) hv
  · obtain ⟨x, hx⟩ := x
    have hpos := ha x hx
    have hv := norm_pos_iff.2 (hK0 x hx)
    have hd : 0 < g (unitAlong (x - c)) - f (unitAlong (x - c)) := sub_pos.2 (hfg _)
    show c + b (c + a (x - c) • (x - c) - c) • (c + a (x - c) • (x - c) - c) = x
    rw [add_sub_cancel_left, smul_smul]
    convert add_sub_cancel c x using 2
    refine (congrArg (· • (x - c)) ?_).trans (one_smul ℝ _)
    simp only [a, b] at hpos ⊢
    rw [unitAlong_smul hpos, norm_smul, Real.norm_of_nonneg hpos.le]
    have hr : 0 < ‖x - c‖ - f (unitAlong (x - c)) := sub_pos.2 (not_le.1 hx.2)
    have := hg0 (unitAlong (x - c))
    field_simp
    ring
  · obtain ⟨x, hx⟩ := x
    have hpos := hb x hx
    have hv : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    have hd : 0 < g (unitAlong (x - c)) - f (unitAlong (x - c)) := sub_pos.2 (hfg _)
    show c + a (c + b (x - c) • (x - c) - c) • (c + b (x - c) • (x - c) - c) = x
    rw [add_sub_cancel_left, smul_smul]
    convert add_sub_cancel c x using 2
    refine (congrArg (· • (x - c)) ?_).trans (one_smul ℝ _)
    simp only [a, b] at hpos ⊢
    rw [unitAlong_smul hpos, norm_smul, Real.norm_of_nonneg hpos.le]
    have := hg0 (unitAlong (x - c))
    have := hf0 (unitAlong (x - c))
    have : 0 < f (unitAlong (x - c)) * g (unitAlong (x - c)) +
        ‖x - c‖ * (g (unitAlong (x - c)) - f (unitAlong (x - c))) := by positivity
    field_simp
    ring
  · refine (continuous_const.add ?_).subtype_mk _
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hx0 := hK0 x.1 x.2
    have hu := continuousAt_unitAlong hx0
    have hfu := hf.continuousAt.comp hu
    have hgu := hg.continuousAt.comp hu
    exact (((hgu.mul (continuous_norm.continuousAt.sub hfu)).div
      ((hgu.sub hfu).mul continuous_norm.continuousAt)
      (mul_ne_zero (sub_ne_zero.2 (hfg _).ne') (norm_ne_zero_iff.2 hx0))).smul continuousAt_id).comp
        (x := x) (f := fun y : ↥(R \ K) => y.1 - c) (hsub.comp continuous_subtype_val).continuousAt
  · refine (continuous_const.add ?_).subtype_mk _
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hx0 : x.1 - c ≠ 0 := sub_ne_zero.2 x.2.2
    have hu := continuousAt_unitAlong hx0
    have hfu := hf.continuousAt.comp hu
    have hgu := hg.continuousAt.comp hu
    exact ((((hfu.mul hgu).add (continuous_norm.continuousAt.mul (hgu.sub hfu))).div
      (hgu.mul continuous_norm.continuousAt)
      (mul_ne_zero (hg0 _).ne' (norm_ne_zero_iff.2 hx0))).smul continuousAt_id).comp
        (x := x) (f := fun y : ↥(R \ {c}) => y.1 - c)
          (hsub.comp continuous_subtype_val).continuousAt

/-- A closed ball is pictured as a point in a larger open one. -/
theorem isPuncturedRegion_ball [FiniteDimensional ℝ E] (c : E) {r r' : ℝ} (hr : 0 < r)
    (h : r < r') : IsPuncturedRegion (ball c r') (closedBall c r) := by
  convert isPuncturedRegion_radii c (continuous_const (y := r)) (continuous_const (y := r'))
    (fun _ => hr) (fun _ => h) using 1 <;> ext x <;> simp [dist_eq_norm]

/-- A point of an open ball is pictured as a point. -/
theorem isPuncturedRegion_point (c : E) {r : ℝ} (hr : 0 < r) :
    IsPuncturedRegion (ball c r) {c} :=
  ⟨isOpen_ball, (convex_ball c r).contractibleSpace ⟨c, mem_ball_self hr⟩, isCompact_singleton,
    singleton_subset_iff.2 (mem_ball_self hr), c, mem_ball_self hr, ⟨Homeomorph.refl _⟩⟩

/-- Finitely many segments from a point lie in a part pictured as a point of a region in any
given neighbourhood. -/
theorem exists_isPuncturedRegion_segments [FiniteDimensional ℝ E] (c : E) (Q : Finset E)
    {O : Set E} (hO : IsOpen O) (hc : c ∈ O) (hQ : ∀ q ∈ Q, segment ℝ c q ⊆ O) :
    ∃ R K : Set E, IsPuncturedRegion R K ∧ R ⊆ O ∧ c ∈ K ∧ ∀ q ∈ Q, segment ℝ c q ⊆ K := by
  classical
  have := FiniteDimensional.proper ℝ E
  obtain ⟨ε₀, hε₀, hεO⟩ := ((isCompact_singleton (x := c)).union
    (Q.finite_toSet.isCompact_biUnion (f := fun q => segment ℝ c q) fun q _ =>
      (segment_eq_image' ℝ c q) ▸ isCompact_Icc.image
        (by fun_prop))).exists_thickening_subset_open hO
    (union_subset (singleton_subset_iff.2 hc) (iUnion₂_subset fun q hq => hQ q hq))
  set ε := ε₀ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨D, hD, hDb⟩ : ∃ D > (0 : ℝ), ∀ q ∈ Q, ‖q - c‖ ≤ D :=
    ⟨1 + ∑ q ∈ Q, ‖q - c‖,
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      fun q hq => (Finset.single_le_sum (f := fun q => ‖q - c‖)
      (fun _ _ => norm_nonneg _) hq).trans (le_add_of_nonneg_left zero_le_one)⟩
  set δ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  let w : E → E → ℝ := fun q u => ‖q - c‖ * max 0 (1 - ‖u - unitAlong (q - c)‖ / δ)
  let f : E → ℝ := fun u => (insert (fun _ => ε) (Q.image w)).sup' (Finset.insert_nonempty _ _)
    fun h => h u
  have hf : Continuous f := by
    refine Continuous.finset_sup'_apply _ fun h hh => ?_
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact continuous_const
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hh
      exact continuous_const.mul (continuous_const.max (continuous_const.sub
        ((continuous_id.sub continuous_const).norm.div_const δ)))
  have hfε : ∀ u, ε ≤ f u := fun u =>
    Finset.le_sup' (f := fun h : E → ℝ => h u)
      (Finset.mem_insert_self (fun _ => ε) (Q.image w))
  have hfw : ∀ u, ∀ q ∈ Q, w q u ≤ f u := fun u q hq =>
    Finset.le_sup' (fun h : E → ℝ => h u) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hq))
  refine ⟨_, _, isPuncturedRegion_radii c hf (hf.add (continuous_const (y := ε)))
    (fun u => hε.trans_le (hfε u)) (fun u => lt_add_of_pos_right _ hε), fun x hx => hεO ?_,
    by simp [hε.le.trans (hfε _)], fun q hq x hx => ?_⟩
  · rw [Metric.mem_thickening_iff]
    change ‖x - c‖ < f (unitAlong (x - c)) + ε at hx
    set u := unitAlong (x - c)
    obtain ⟨h, hh, hfh⟩ := Finset.exists_mem_eq_sup'
      (Finset.insert_nonempty (fun _ : E => ε) (Q.image w)) (fun h : E → ℝ => h u)
    rcases le_or_gt (f u) ε with hle | hlt
    · exact ⟨c, Or.inl rfl, by rw [dist_eq_norm]; simp only [ε] at *; linarith⟩
    · rcases Finset.mem_insert.1 hh with rfl | hh
      · exact absurd hfh hlt.ne'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hh
      change f u = w q u at hfh
      have hwpos : 0 < w q u := hfh ▸ hε.trans hlt
      have hmax : 0 < 1 - ‖u - unitAlong (q - c)‖ / δ := by
        by_contra hle'
        simp [w, max_eq_left (not_lt.1 hle')] at hwpos
      have hq0 : 0 < ‖q - c‖ := (norm_nonneg _).lt_of_ne' fun e => by simp [w, e] at hwpos
      have hclose : ‖u - unitAlong (q - c)‖ < δ := by
        rw [sub_pos, div_lt_one hδ] at hmax; exact hmax
      have hwle : w q u ≤ ‖q - c‖ := mul_le_of_le_one_right (norm_nonneg _) (max_le zero_le_one
        (sub_le_self _ (div_nonneg (norm_nonneg _) hδ.le)))
      rcases eq_or_ne x c with rfl | hxc'
      · exact ⟨x, Or.inl rfl, by simpa using hε₀⟩
      have hxc : x - c ≠ 0 := sub_ne_zero.2 hxc'
      set t := min ‖x - c‖ ‖q - c‖
      refine ⟨c + (t / ‖q - c‖) • (q - c), Or.inr (mem_iUnion₂.2 ⟨q, hq, ?_⟩), ?_⟩
      · rw [segment_eq_image']
        exact ⟨_, ⟨by positivity, div_le_one_of_le₀ (min_le_right _ _) hq0.le⟩, rfl⟩
      · rw [dist_eq_norm]
        have e : x - (c + (t / ‖q - c‖) • (q - c)) =
            (‖x - c‖ - t) • u + t • (u - unitAlong (q - c)) := by
          have hu : ‖x - c‖ • u = x - c := by
            simp [u, unitAlong, smul_smul, norm_ne_zero_iff.2 hxc]
          have hv : (t / ‖q - c‖) • (q - c) = t • unitAlong (q - c) := by
            rw [unitAlong, smul_smul, div_eq_mul_inv]
          rw [hv, sub_smul, smul_sub, hu]
          abel
        rw [e]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _)),
          Real.norm_of_nonneg (le_min (norm_nonneg _) hq0.le)]
        have h1 : ‖x - c‖ - t ≤ ε := by
          rw [sub_le_iff_le_add, ← min_add_add_left]
          exact le_min (le_add_of_nonneg_left hε.le) (by linarith)
        have h2 : t * ‖u - unitAlong (q - c)‖ ≤ D * δ :=
          mul_le_mul ((min_le_right _ _).trans (hDb q hq)) hclose.le (norm_nonneg _) hD.le
        have h3 : (‖x - c‖ - t) * ‖u‖ ≤ ε :=
          (mul_le_of_le_one_right (sub_nonneg.2 (min_le_left _ _)) (norm_unitAlong_le _)).trans h1
        have h4 : D * δ = ε := by simp only [δ]; field_simp
        simp only [ε] at *
        linarith
  · rw [segment_eq_image'] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    show ‖_‖ ≤ f _
    rcases ht0.eq_or_lt with rfl | htp
    · simp [hε.le.trans (hfε _)]
    change _ ≤ f (unitAlong _)
    rw [add_sub_cancel_left, unitAlong_smul htp, norm_smul, Real.norm_of_nonneg ht0]
    refine le_trans ?_ (hfw _ q hq)
    simp only [w, sub_self, norm_zero, zero_div, sub_zero, max_eq_right zero_le_one, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1

end Canon

end
