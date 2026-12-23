/-
Tests for neat immersions of flow categories and their coherent framings.
-/
import Canon.Lemmas.Links3.Khovanov.SquareFlow
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization
import Canon.Published3.Khovanov.FlowImmersion

/-!
# Tests for neat immersions of flow categories and their coherent framings

Every flow category of a diagram on the cube has a neat immersion with a coherent framing. For the
flow category of the square a curve in the half-plane gives a neat immersion if and only if its
velocity is never zero and it is perpendicular to the line at both ends, and a family of vectors
along the curve gives a coherent framing if and only if they are never tangent to it.
-/

namespace Published3.FlowImmersionSanity

open CategoryTheory StatementNotions StatementNotions.FlowCategory SquareFlow
open scoped ContDiff

universe u

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- **Framed neat immersions**: a neat immersion with a coherent framing is the same as a constant
family of framed neat immersions. -/
theorem isFramedFamily_iff {ι : PointMap F d} {φ : FrameMap F d} :
    IsFramedFamily b (fun _ => ι) (fun _ => φ) ↔ IsNeatImmersion b ι ∧ IsCoherentFraming b ι φ := by
  constructor
  · intro ⟨h, h'⟩
    have hc := h 0
    refine ⟨⟨fun x y f => ⟨(hc f).1, (hc f).2.2.2.2.1⟩, fun x y z f g => ((hc f).2.2.2.1 g).1,
      fun x y f => (hc f).2.2.2.2.2, fun x y s => ?_⟩, ⟨fun x y f => (hc f).2.1,
      fun x y f => (hc f).2.2.1, fun x y z f g => ((hc f).2.2.2.1 g).2, fun x y s => ?_⟩⟩
    all_goals
      obtain ⟨U, v, w, hU, hv, hw, h₁⟩ := h' s
      have hm : ContDiff ℝ ∞ fun p : Fin n → ℝ => ((0 : ℝ), p) := contDiff_prodMk_right 0
    · refine ⟨(fun p => ((0 : ℝ), p)) ⁻¹' U, fun p => v (0, p), hU.preimage hm.continuous,
        hv.comp hm.contDiffOn fun _ h => h, fun p => ?_⟩
      obtain ⟨h₂, h₃, -, h₄⟩ := h₁ 0 p
      exact ⟨h₂, h₃, h₄.1, h₄.2.1⟩
    · refine ⟨(fun p => ((0 : ℝ), p)) ⁻¹' U, fun p => v (0, p), fun k p => w k (0, p),
        hU.preimage hm.continuous, hv.comp hm.contDiffOn fun _ h => h,
        fun k => (hw k).comp hm.contDiffOn fun _ h => h, fun p => ?_⟩
      obtain ⟨h₂, h₃, h₄, h₅⟩ := h₁ 0 p
      exact ⟨h₂, h₃, h₄, h₅.2.2⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun _ x y f => ⟨(h.1 f).1, h'.1 f, h'.2 f, fun z g => ⟨h.2 f g, h'.3 f g⟩, (h.1 f).2,
      h.3 f⟩, fun x y s => ?_⟩
    obtain ⟨U, v, hU, hv, h₁⟩ := h.4 s
    obtain ⟨V, v', w, hV, hv', hw, h₂⟩ := h'.4 s
    refine ⟨Prod.snd ⁻¹' (U ∩ V), fun q => v q.2, fun k q => w k q.2,
      (hU.inter hV).preimage continuous_snd,
      hv.comp contDiff_snd.contDiffOn fun _ h => h.1,
      fun k => (hw k).comp contDiff_snd.contDiffOn fun _ h => h.2, fun _ p => ?_⟩
    obtain ⟨hU', h₃, h₄, h₅⟩ := h₁ p
    obtain ⟨hV', h₆, h₇, h₈⟩ := h₂ p
    refine ⟨⟨hU', hV'⟩, h₃, h₇, h₄, h₅, ?_⟩
    have h₉ : (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
        (fderiv ℝ v p).toLinearMap =
        (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
          (fderiv ℝ v' p).toLinearMap := by
      refine SetLike.coe_injective (Set.image_congr fun τ hτ => ?_)
      exact fderiv_eq_of_mem_vectorSpan (convex_permutohedron _) p.2
        ((hv.contDiffAt (hU.mem_nhds hU')).differentiableAt (by simp))
        ((hv'.contDiffAt (hV.mem_nhds hV')).differentiableAt (by simp))
        (fun q hq => (h₁ ⟨q, hq⟩).2.1.trans (h₂ ⟨q, hq⟩).2.1.symm) hτ
    change LinearIndependent ℝ fun k : {k : Σ i : Fin N, Fin (d i) //
        y.level b ≤ k.1 ∧ k.1 < x.level b} =>
      ((vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
        (fderiv ℝ v p).toLinearMap).mkQ (w k p)
    rwa [h₉]

/-- **Existence**: the flow category of every diagram on the cube has a neat immersion with a
coherent framing. -/
theorem exists_isCoherentFraming
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}) :
    ∃ (d : Fin n → ℕ) (ι : PointMap F d) (φ : FrameMap F d),
      IsNeatImmersion 0 ι ∧ IsCoherentFraming 0 ι φ := by
  obtain ⟨d, -, -, -, -, ι, φ, -, -, h, -⟩ := KhovanovFlow.exists_isCubicalEmbedding F
  exact ⟨d, ι, φ, isFramedFamily_iff.1 h⟩

section Square

variable {a c : ℝ → ℝ}

/-- **Neat immersions of the square**: a curve `(a, c)` that touches the line at its ends only gives
a neat immersion if and only if its velocity is never zero and it is perpendicular to the line at
both ends. -/
theorem isNeatImmersion_curve_iff (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (h₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ c t ∧ (c t = 0 ↔ |t| = 1)) :
    IsNeatImmersion 0 (curve a c) ↔ (∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv a t ≠ 0 ∨ deriv c t ≠ 0) ∧
      ∀ t, |t| = 1 → deriv a t = 0 := by
  have h₁ (t : ℝ) (ht : |t| = 1) : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ht.le
  constructor
  · intro h
    have key (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
        (deriv a t ≠ 0 ∨ deriv c t ≠ 0) ∧ (|t| = 1 → deriv a t = 0) := by
      obtain ⟨x, y, f, hx, hy, rfl⟩ := exists_time_eq ht
      obtain ⟨U, v, hU, hv, h₂⟩ := h.exists_contDiffOn f.1
      obtain ⟨h₃, h₄, h₅, h₆⟩ := h₂ f.2
      have h₇ {τ : Fin 2 → ℝ}
          (hτ : τ ∈ vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))) :
          fderiv ℝ v f.2 τ = (τ 0 - τ 1) • vec (deriv a (time f)) (deriv c (time f)) := by
        rw [time_eq f hx, ← fderiv_extension ha hc hx hy]
        exact fderiv_eq_of_mem_vectorSpan (convex_permutohedron _) f.2.2
          ((hv.contDiffAt (hU.mem_nhds h₃)).differentiableAt (by simp))
          ((contDiff_extension ha hc).differentiable (by simp)).differentiableAt
          (fun q hq => (h₂ ⟨q, hq⟩).2.1) hτ
      refine ⟨?_, fun ht' => ?_⟩
      · by_contra! h₈
        have h₉ := h₅ ![1, -1] ((mem_vectorSpan_iff f.1.1 hx hy).2 rfl)
          ((h₇ ((mem_vectorSpan_iff f.1.1 hx hy).2 rfl)).trans (by
            rw [vec_eq_zero_iff.2 h₈, smul_zero]))
        exact one_ne_zero (congrFun h₉ 0)
      · obtain ⟨τ, hτ, h₈⟩ := h₆ 1 (by simp [level, hy]) (by simp [level, hx]) (by
          rw [h₄]
          exact (congrArg (fun v => v.ofLp (.inl 1)) (curve_eq f hx hy)).trans
            ((vec_one _ _).trans ((h₀ _ ht).2.2 ht')))
        have h₉ := (h₇ hτ).symm.trans h₈
        have h₁₀ := congrArg (fun v => v.ofLp (.inl 1)) h₉
        have h₁₁ := congrArg (fun v => v.ofLp (.inr ⟨0, (0 : Fin 1)⟩)) h₉
        simp only [PiLp.smul_apply, vec_one, vec_inr, smul_eq_mul, PiLp.single_apply,
          if_true] at h₁₀ h₁₁
        rw [if_neg Sum.inr_ne_inl] at h₁₁
        exact (mul_eq_zero.1 h₁₁).resolve_left (left_ne_zero_of_mul_eq_one h₁₀)
    exact ⟨fun t ht => (key t ht).1, fun t ht => (key t (h₁ t ht)).2 ht⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun x y f => ⟨isBetween_curve f, curve_nonneg (fun t ht => (h₀ t ht).1) f⟩,
      fun x y z f g => curve_comp (fun t ht => (h₀ t (h₁ t ht)).2.2 ht) f g,
      fun x y f i => curve_eq_zero_iff (fun t ht => (h₀ t ht).2) f i, fun x y s =>
      ⟨Set.univ, extension a c x y, isOpen_univ, (contDiff_extension ha hc).contDiffOn, fun p =>
        ⟨trivial, rfl, fun τ hτ => eq_zero_of_fderiv_eq_zero ha hc h (show x ⟶ y from (s, p)) hτ,
        single_mem_map ha hc (fun t ht => (h₀ t ht).2) (fun t ht => ⟨h' t ht, ?_⟩)
          (show x ⟶ y from (s, p))⟩⟩⟩
    exact (h t (h₁ t ht)).resolve_left (not_not.2 (h' t ht))

/-- **Coherent framings of the square**: vectors `(u, w)` along a curve that gives a neat immersion,
which lie in the line at both ends, give a coherent framing if and only if they are never tangent to
the curve. -/
theorem isCoherentFraming_curve_iff {u w : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (h₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ c t ∧ (c t = 0 ↔ |t| = 1))
    (h : IsNeatImmersion 0 (curve a c)) (hw₀ : ∀ t, |t| = 1 → w t = 0) :
    IsCoherentFraming 0 (curve a c) (fun _ _ f _ => curve u w f) ↔
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv a t * w t ≠ deriv c t * u t := by
  obtain ⟨h₁, h₁'⟩ := (isNeatImmersion_curve_iff ha hc h₀).1 h
  constructor
  · intro h t ht h'
    obtain ⟨x, y, f, hx, hy, rfl⟩ := exists_time_eq ht
    obtain ⟨U, v, w', hU, hv, -, h₂⟩ := h.exists_contDiffOn f.1
    obtain ⟨h₃, -, h₅, h₆⟩ := h₂ f.2
    obtain ⟨s, hs, hs'⟩ : ∃ s, s * deriv a (time f) = u (time f) ∧
        s * deriv c (time f) = w (time f) := by
      rcases h₁ _ ht with h₇ | h₇
      · refine ⟨u (time f) / deriv a (time f), div_mul_cancel₀ _ h₇, ?_⟩
        field_simp
        linarith
      · refine ⟨w (time f) / deriv c (time f), ?_, div_mul_cancel₀ _ h₇⟩
        field_simp
        linarith
    refine h₆.ne_zero ⟨⟨0, (0 : Fin 1)⟩, by simp [level, hx, hy]⟩ ?_
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨![s / 2, -(s / 2)],
      (mem_vectorSpan_iff f.1.1 hx hy).2 rfl, ?_⟩
    refine (fderiv_eq_of_mem_vectorSpan (convex_permutohedron _) f.2.2
      ((hv.contDiffAt (hU.mem_nhds h₃)).differentiableAt (by simp))
      ((contDiff_extension ha hc).differentiable (by simp)).differentiableAt
      (fun q hq => (h₂ ⟨q, hq⟩).2.1) ((mem_vectorSpan_iff f.1.1 hx hy).2 rfl)).trans ?_
    refine Eq.trans ?_ ((h₅ _).trans (curve_eq f hx hy)).symm
    rw [fderiv_extension ha hc hx hy, ← time_eq f hx, ← hs, ← hs', vec, vec, smul_add, smul_smul,
      smul_smul]
    simp
  · intro h'
    have h₃ (k : Σ i : Fin 2, Fin (![1, 0] i)) : (k.1 : ℕ) = 0 := by
      rw [eq_mk k]
      rfl
    refine ⟨fun x y f _ => isBetween_curve f, fun x y f k hk => curve_eq_zero f fun h => hk ?_,
      fun x y z f g => funext fun _ => curve_comp hw₀ f g, fun x y s => ⟨Set.univ,
      extension a c x y, fun _ => extension u w x y, isOpen_univ,
      (contDiff_extension ha hc).contDiffOn, fun _ => (contDiff_extension hu hw).contDiffOn,
      fun p => ⟨trivial, rfl, fun _ => rfl, ?_⟩⟩⟩
    · simp only [level, zero_add, h₃]
      omega
    let f : x ⟶ y := (s, p)
    have h₄ : Subsingleton {k : Σ i : Fin 2, Fin (![1, 0] i) //
        y.level 0 ≤ k.1 ∧ k.1 < x.level 0} :=
      ⟨fun k l => Subtype.ext ((eq_mk k.1).trans (eq_mk l.1).symm)⟩
    refine (linearIndependent_subsingleton_index_iff _).2 fun k hk => ?_
    have h₅ := k.2
    simp only [level, zero_add, h₃] at h₅
    obtain ⟨τ, hτ, h₆⟩ := (Submodule.Quotient.mk_eq_zero _).1 hk
    have hx₂ := x.vertex.weight_le
    have hy : y.vertex.weight = 0 := by omega
    by_cases hx : x.vertex.weight = 2
    · have h₇ := ((fderiv_extension ha hc hx hy p τ).symm.trans h₆).trans (curve_eq f hx hy)
      rw [← time_eq f hx] at h₇
      have h₉ := congrArg (fun v => v.ofLp (.inl 1)) h₇
      have h₁₀ := congrArg (fun v => v.ofLp (.inr ⟨0, (0 : Fin 1)⟩)) h₇
      simp only [PiLp.smul_apply, vec_one, vec_inr, smul_eq_mul] at h₉ h₁₀
      refine h' _ (time_mem f hx hy) ?_
      rw [← h₉, ← h₁₀]
      ring
    · rw [vectorSpan_eq_bot s.1 fun h => hx h.1] at hτ
      obtain rfl : τ = 0 := hτ
      have h₇ := abs_time_eq_one f (by omega) hy
      have h₈ : curve u w f = 0 := h₆.symm.trans (map_zero _)
      rw [curve_eq_of_edge f (by omega) hy, vec_eq_zero_iff] at h₈
      refine h' _ (abs_le.1 h₇.le) ?_
      rw [h₁' _ h₇, h₈.1, zero_mul, mul_zero]

/-- **An arc**: the curve `(3t - t³, 1 - t²)` gives a neat immersion. -/
theorem isNeatImmersion_arc :
    IsNeatImmersion 0 (curve (fun t => 3 * t - t ^ 3) fun t => 1 - t ^ 2) := by
  refine (isNeatImmersion_curve_iff (by fun_prop) (by fun_prop) fun t => one_sub_sq).2
    ⟨fun t _ => ?_, fun t ht => ?_⟩
  · rw [deriv_cubic, deriv_one_sub_sq]
    by_contra! h
    nlinarith [h.1, h.2]
  · rw [deriv_cubic, ← sq_abs, ht]
    norm_num

/-- The normal vectors `(2t, 3 - 3t²)` of this arc give a coherent framing. -/
theorem isCoherentFraming_arc :
    IsCoherentFraming 0 (curve (fun t => 3 * t - t ^ 3) fun t => 1 - t ^ 2)
      fun _ _ f _ => curve (fun t => 2 * t) (fun t => 3 - 3 * t ^ 2) f := by
  refine (isCoherentFraming_curve_iff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t => one_sub_sq) isNeatImmersion_arc fun t ht => ?_).2 fun t _ h => ?_
  · rw [← sq_abs, ht]
    norm_num
  · rw [deriv_cubic, deriv_one_sub_sq] at h
    nlinarith [sq_nonneg t, sq_nonneg (3 - 3 * t ^ 2)]

/-- The horizontal vector is tangent to the arc at its highest point: it gives no framing. -/
theorem not_isCoherentFraming_horizontal :
    ¬ IsCoherentFraming 0 (curve (fun t => 3 * t - t ^ 3) fun t => 1 - t ^ 2)
      fun _ _ f _ => curve (fun _ => 1) (fun _ => 0) f := fun h => by
  refine (isCoherentFraming_curve_iff (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t => one_sub_sq) isNeatImmersion_arc fun _ _ => rfl).1 h 0 (by simp) ?_
  rw [deriv_one_sub_sq]
  simp

/-- The unit vector of `r₀`, which is not one of the coordinates of the half-plane, gives no
framing. -/
theorem not_isCoherentFraming_outside :
    ¬ IsCoherentFraming 0 (curve (fun t => 3 * t - t ^ 3) fun t => 1 - t ^ 2)
      fun x y _ _ => if y.vertex.weight = 0 ∧ x.vertex.weight ≠ 0 then
        EuclideanSpace.single (.inl 0) 1 else 0 := fun h => by
  obtain ⟨x, y, f, hx, hy, -⟩ := exists_time_eq (t := 0) (by simp)
  have h₁ := (h.isBetween f ⟨0, (0 : Fin 1)⟩).1 0 (by simp)
  rw [if_pos ⟨hy, by omega⟩] at h₁
  simp at h₁

/-- An arc beneath the line does not lie in the half-plane. -/
theorem not_isNeatImmersion_below :
    ¬ IsNeatImmersion 0 (curve (fun t => 3 * t - t ^ 3) fun t => -(1 - t ^ 2)) := fun h => by
  obtain ⟨x, y, f, hx, hy, hf⟩ := exists_time_eq (t := 0) (by simp)
  have h₁ := (h.mem_flowQuadrant f).2 1
  rw [curve_eq f hx hy, vec_one, hf] at h₁
  norm_num at h₁

/-- The last edges must have the ends of the arc as their points, and not the origin. -/
theorem not_isNeatImmersion_detached :
    ¬ IsNeatImmersion 0 fun x _ f => if x.vertex.weight = 1 then 0 else
      curve (fun t => 3 * t - t ^ 3) (fun t => 1 - t ^ 2) f := fun h => by
  obtain ⟨x, y, f, hx, hy, hf⟩ := exists_time_eq (t := 1) (by simp)
  obtain ⟨z, g, g', hz, rfl⟩ := exists_comp_eq f hx hy (by rw [hf, abs_one])
  have h₁ := h.map_comp g g'
  rw [if_neg (by omega), if_neg (by omega), if_pos hz, add_zero,
    curve_eq_zero g fun h => by omega, curve_eq _ hx hy, hf, vec_eq_zero_iff] at h₁
  norm_num at h₁

/-- A point that moves up on a vertical line and down again turns at its highest point: this is not
an immersion. -/
theorem not_isNeatImmersion_vertical :
    ¬ IsNeatImmersion 0 (curve (fun _ => 0) fun t => 1 - t ^ 2) := fun h => by
  refine (((isNeatImmersion_curve_iff (by fun_prop) (by fun_prop) fun t => one_sub_sq).1 h).1 0
    (by simp)).elim (fun h => h (deriv_const _ _)) fun h => h ?_
  rw [deriv_one_sub_sq, mul_zero, neg_zero]

/-- The parabola `(t, 1 - t²)` is not perpendicular to the line: it does not give a neat immersion,
although it is embedded. -/
theorem not_isNeatImmersion_parabola :
    ¬ IsNeatImmersion 0 (curve (fun t => t) fun t => 1 - t ^ 2) := fun h => by
  have := ((isNeatImmersion_curve_iff (by fun_prop) (by fun_prop) fun t => one_sub_sq).1 h).2 1
    abs_one
  rw [deriv_id''] at this
  exact one_ne_zero this

end Square

end Published3.FlowImmersionSanity
