import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Descent
import Canon.Published3.Analysis.ClarkeDerivative
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# Tests for Clarke's generalised directional derivative

* For a function that is strictly differentiable it is the value of the derivative.
* For a function with a Lipschitz condition near the point the directions need not vary.
* The functions `‖x‖` and `-‖x‖` have the derivative `‖v‖` at the origin, so neither has a direction
  of descent there, although the second decreases in all directions.
* A direction of descent is one in which the function decreases at a rate that is bounded below.
  These directions form a convex set.
-/

namespace Published3.ClarkeDerivativeSanity

open Filter
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

omit [NormedSpace ℝ E] in
/-- The size of the steps tends to zero from above. -/
theorem eventually_pos (x v : E) :
    ∀ᶠ q : (E × ℝ) × E in (𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v, 0 < q.1.2 :=
  (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin

/-- The derivative is at least every value that the difference quotient has along some family of
steps. -/
theorem le_clarkeDerivative {v : E} {c : ℝ} (y w : ℝ → E) (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (hw : Tendsto w (𝓝[>] 0) (𝓝 v))
    (h : ∀ t > 0, (f (y t + t • w t) - f (y t)) / t = c) : (c : EReal) ≤ clarkeDerivative f x v := by
  refine le_limsup_of_frequently_le' (Tendsto.frequently
    (f := fun t : ℝ => ((y t, t), w t)) (l₁ := 𝓝[>] (0 : ℝ))
    ((hy.prodMk tendsto_id).prodMk hw) (Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact_mod_cast (h t ht).ge

/-- The derivative of a strictly differentiable function is the value of its differential. -/
theorem clarkeDerivative_of_hasStrictFDerivAt {f' : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f f' x)
    (v : E) : clarkeDerivative f x v = f' v := by
  set F : Filter ((E × ℝ) × E) := (𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v
  have hy : Tendsto (fun q : (E × ℝ) × E => q.1.1) F (𝓝 x) := tendsto_fst.comp tendsto_fst
  have h1 := Descent.tendsto_step x v
  have h2 := hf.isLittleO.comp_tendsto (k := fun q : (E × ℝ) × E => (q.1.1 + q.1.2 • q.2, q.1.1))
    (h1.prodMk_nhds hy)
  have h3 : (fun q : (E × ℝ) × E => q.1.2 • q.2) =O[F] fun q => q.1.2 := by
    have h4 : (fun q : (E × ℝ) × E => q.2) =O[F] fun _ => (1 : ℝ) :=
      (tendsto_snd (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (g := 𝓝 v)).isBigO_one ℝ
    simpa using (Asymptotics.isBigO_refl (fun q : (E × ℝ) × E => q.1.2) F).smul h4
  have h5 := (h2.trans_isBigO (by simpa [Function.comp_def] using h3)).tendsto_div_nhds_zero
  have h6 : Tendsto (fun q : (E × ℝ) × E => (f (q.1.1 + q.1.2 • q.2) - f q.1.1) / q.1.2) F
      (𝓝 (f' v)) := by
    have h7 := h5.add ((f'.continuous.tendsto v).comp
      (tendsto_snd (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (g := 𝓝 v)))
    rw [zero_add] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_pos x v] with q hq
    simp
    field_simp
    ring
  exact ((continuous_coe_real_ereal.tendsto _).comp h6).limsup_eq

/-- For a function with a Lipschitz condition near `x`, the directions of the steps need not vary:
this is the definition of the source. -/
theorem clarkeDerivative_of_lipschitzOnWith {K : NNReal} {s : Set E} (hs : s ∈ 𝓝 x)
    (hf : LipschitzOnWith K f s) (v : E) :
    clarkeDerivative f x v =
      limsup (fun q : E × ℝ => (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] 0) := by
  set F : Filter ((E × ℝ) × E) := (𝓝 x ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v
  set u : E × ℝ → EReal := fun q => (((f (q.1 + q.2 • v) - f q.1) / q.2 : ℝ) : EReal)
  have h0 : limsup (u ∘ Prod.fst) F = limsup u (𝓝 x ×ˢ 𝓝[>] 0) := by
    rw [limsup, limsup, ← map_map, map_fst_prod]
  have h1 : Tendsto (fun q : (E × ℝ) × E => q.1.1 + q.1.2 • v) F (𝓝 x) :=
    (Descent.tendsto_step x v).comp (f := fun q : (E × ℝ) × E => (q.1, v))
      (tendsto_fst.prodMk tendsto_const_nhds)
  refine le_antisymm ?_ ?_
  · have h2 : Tendsto (fun q : (E × ℝ) × E => ((K * ‖q.2 - v‖ : ℝ) : EReal)) F (𝓝 0) := by
      have : Tendsto (fun q : (E × ℝ) × E => (K * ‖q.2 - v‖ : ℝ)) F (𝓝 (K * ‖v - v‖)) :=
        ((tendsto_snd.sub_const v).norm).const_mul _
      rw [sub_self, norm_zero, mul_zero] at this
      exact (continuous_coe_real_ereal.tendsto _).comp this
    calc clarkeDerivative f x v
        ≤ limsup (u ∘ Prod.fst + fun q : (E × ℝ) × E => ((K * ‖q.2 - v‖ : ℝ) : EReal)) F := by
          refine limsup_le_limsup ?_
          filter_upwards [eventually_pos x v, Descent.tendsto_step x v hs, h1 hs] with q hq hq1 hq2
          have h3 := hf.dist_le_mul _ hq1 _ hq2
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hq.le, Real.norm_eq_abs] at h3
          simp only [Pi.add_apply, Function.comp_apply, u]
          norm_cast
          rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hq]
          linarith [le_abs_self (f (q.1.1 + q.1.2 • q.2) - f (q.1.1 + q.1.2 • v))]
      _ ≤ limsup (u ∘ Prod.fst) F +
          limsup (fun q : (E × ℝ) × E => ((K * ‖q.2 - v‖ : ℝ) : EReal)) F :=
          EReal.limsup_add_le (.inr (by rw [h2.limsup_eq]; exact EReal.zero_ne_top))
            (.inr (by rw [h2.limsup_eq]; exact EReal.zero_ne_bot))
      _ = _ := by rw [h2.limsup_eq, add_zero, h0]
  · have h2 : Tendsto (fun q : E × ℝ => (q, v)) (𝓝 x ×ˢ 𝓝[>] 0) F :=
      tendsto_id.prodMk tendsto_const_nhds
    exact limsSup_le_limsSup_of_le (by
      rw [show u = (fun q : (E × ℝ) × E => (((f (q.1.1 + q.1.2 • q.2) - f q.1.1) / q.1.2 : ℝ) :
        EReal)) ∘ fun q => (q, v) from rfl, ← map_map]
      exact map_mono h2)

/-- The norm has the derivative `‖v‖` at the origin. -/
theorem clarkeDerivative_norm (v : E) : clarkeDerivative (fun x : E => ‖x‖) 0 v = ‖v‖ := by
  refine le_antisymm ?_ (le_clarkeDerivative (fun _ => 0) (fun _ => v) tendsto_const_nhds
    tendsto_const_nhds fun t ht => ?_)
  · have h : Tendsto (fun q : (E × ℝ) × E => ((‖q.2‖ : ℝ) : EReal))
        ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 v) (𝓝 (‖v‖ : ℝ)) :=
      (continuous_coe_real_ereal.tendsto _).comp (tendsto_snd.norm)
    rw [← h.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_pos 0 v] with q hq
    norm_cast
    rw [div_le_iff₀ hq, sub_le_iff_le_add', mul_comm, ← norm_smul_of_nonneg hq.le]
    exact norm_add_le _ _
  · rw [zero_add, norm_zero, sub_zero, norm_smul_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne']

/-- The function `-‖x‖` too has the derivative `‖v‖` at the origin: it increases along the steps
that lead to the origin. -/
theorem le_clarkeDerivative_neg_norm (v : E) :
    (‖v‖ : EReal) ≤ clarkeDerivative (fun x : E => -‖x‖) 0 v := by
  refine le_clarkeDerivative (fun t => -(t • v)) (fun _ => v) ?_ tendsto_const_nhds fun t ht => ?_
  · have : Tendsto (fun t : ℝ => -(t • v)) (𝓝 0) (𝓝 (-((0 : ℝ) • v))) :=
      (continuous_id.smul continuous_const).neg.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · rw [neg_add_cancel, norm_zero, norm_neg, norm_smul_of_nonneg ht.le]
    field_simp
    ring

/-! ### Directions of descent -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- In a direction of descent the function decreases at a rate `c` that is bounded below. -/
theorem isDescentDirection_iff {f : M → ℝ} {z : M} {V : E} :
    IsDescentDirection f z V ↔ ∃ c > 0, ∀ᶠ q : (E × ℝ) × E in
      (𝓝 (chartAt E z z) ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V,
        f ((chartAt E z).symm (q.1.1 + q.1.2 • q.2)) ≤
          f ((chartAt E z).symm q.1.1) - c * q.1.2 := by
  constructor
  · intro h
    obtain ⟨c, hc, hc0⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨-c, neg_pos.2 (by exact_mod_cast hc0), ?_⟩
    filter_upwards [eventually_pos _ V, eventually_lt_of_limsup_lt hc] with q hq hlt
    have hlt : (f ((chartAt E z).symm (q.1.1 + q.1.2 • q.2)) - f ((chartAt E z).symm q.1.1)) /
      q.1.2 < c := by exact_mod_cast hlt
    rw [div_lt_iff₀ hq] at hlt
    linarith
  · rintro ⟨c, hc, h⟩
    refine lt_of_le_of_lt (limsup_le_of_le (a := ((-c : ℝ) : EReal)) (h := ?_))
      (by exact_mod_cast neg_neg_of_pos hc)
    filter_upwards [eventually_pos _ V, h] with q hq hle
    norm_cast
    rw [div_le_iff₀ hq]
    simp only [Function.comp_apply]
    linarith

/-- The directions of descent form a convex set. -/
theorem convex_isDescentDirection (f : M → ℝ) (z : M) :
    Convex ℝ {V : TangentSpace 𝓘(ℝ, E) z | IsDescentDirection f z V} := by
  have h : {V : TangentSpace 𝓘(ℝ, E) z | IsDescentDirection f z V} =
      {V | Descent.IsDescentAt f z V} := Set.ext fun V => isDescentDirection_iff
  rw [h]
  exact Descent.convex_setOf_isDescentAt f z

/-- The vector `v` is a direction of descent of a linear form `φ` exactly if `φ v < 0`. -/
theorem isDescentDirection_linear (φ : E →L[ℝ] ℝ) (x v : E) :
    IsDescentDirection (fun y : E => φ y) x v ↔ φ v < 0 := by
  change clarkeDerivative φ x v < 0 ↔ φ v < 0
  rw [clarkeDerivative_of_hasStrictFDerivAt φ.hasStrictFDerivAt]
  exact_mod_cast Iff.rfl

/-- At the top of the cone `-‖x‖` there is no direction of descent. -/
theorem not_isDescentDirection_neg_norm (v : E) :
    ¬ IsDescentDirection (fun x : E => -‖x‖) 0 v := fun h => by
  have h1 := (le_clarkeDerivative_neg_norm v).trans_lt h
  exact (norm_nonneg v).not_gt (by exact_mod_cast h1)

end Published3.ClarkeDerivativeSanity
