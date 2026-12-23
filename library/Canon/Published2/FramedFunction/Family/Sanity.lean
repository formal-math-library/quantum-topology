import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Links2.FramedFunction.Curve
import Canon.Lemmas.Links2.FramedFunction.Isolated
import Canon.Published2.FramedFunction.Family

/-!
# Tests for families of framed functions

On the line the function `x` needs no vectors, nor does the minimum of `x²`.  The maximum of `-x²`
has two frames, which do not depend on the parameter.  The inflection point of `x³` is allowed from
`k = 1` on, and the minimum of `x⁴` never.  In the family `x³ - 3 q² x` the vectors point upwards.
In higher dimensions the maximum of `-|x|²` is framed by the orthonormal bases.

A larger `k` allows more, from the dimension on everything is allowed, and for negative `k` there
are no critical points.  On a single manifold there are suitable vectors if the critical points are
non-degenerate, of index at most `k`, and birth–death singularities, of index less than `k`.
-/

namespace Published2.FramedFunction.FamilySanity

open CobordismProgram.LongManifold Filter HigherBord
open scoped ContDiff Manifold Topology

section Line

variable {l : ℕ} {k : ℤ}

/-- The function `x` has no critical points, and so it needs no vectors. -/
theorem isTypicalFamily_id_iff (v : Total 0 1 l → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    IsTypicalFamily 1 k Set.univ (fun x : Total 0 1 l => x.2.1 0) v ↔ v = 0 := by
  rw [isTypicalFamily_line_iff (f := fun x => x.2.1 0) (g := fun e => e.2.1 0)
    (f' := fun _ => 1) (f'' := fun _ => 0) (f''' := fun _ => 0) (by fun_prop) (fun _ => rfl)
    (fun _ t => hasDerivAt_id t) (fun _ t => hasDerivAt_const t 1) fun _ t => hasDerivAt_const t 0]
  simp only [ne_eq, one_ne_zero, not_false_eq_true, true_and, false_and, or_false]
  refine ⟨fun h => funext h.1, ?_⟩
  rintro rfl
  exact ⟨fun _ => rfl, fun _ => continuousOn_const⟩

/-- The minimum of `x²` has the index `0` and needs no vectors. -/
theorem isTypicalFamily_sq_iff (v : Total 0 1 l → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    IsTypicalFamily 1 k Set.univ (fun x : Total 0 1 l => x.2.1 0 ^ 2) v ↔ 0 ≤ k ∧ v = 0 := by
  rw [isTypicalFamily_line_iff (f := fun x => x.2.1 0 ^ 2) (g := fun e => e.2.1 0 ^ 2)
    (f' := fun x => 2 * x.2.1 0) (f'' := fun _ => 2) (f''' := fun _ => 0) (by fun_prop)
    (fun _ => rfl) (fun _ t => by simpa using hasDerivAt_pow 2 t)
    (fun _ t => by simpa using (hasDerivAt_id' t).const_mul 2) fun _ t => hasDerivAt_const t 2]
  constructor
  · rintro ⟨h, -⟩
    have h1 (x : Total 0 1 l) : (x.2.1 0 = 0 → 0 ≤ k) ∧ v x = 0 := by
      obtain ⟨h1, h2⟩ | ⟨-, -, h1, h2⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ := h x
      · exact ⟨fun h3 => absurd (by simp [h3]) h1, h2⟩
      · exact ⟨fun _ => h1, h2⟩
      · norm_num at h1
      · norm_num at h1
    exact ⟨(h1 (0, 0, ExtSimplex.vertex 0)).1 rfl, funext fun x => (h1 x).2⟩
  · rintro ⟨hk, rfl⟩
    refine ⟨fun x => ?_, fun _ => continuousOn_const⟩
    rcases eq_or_ne (x.2.1 0) 0 with hx | hx
    · exact .inr (.inl ⟨by simp [hx], two_pos, hk, rfl⟩)
    · exact .inl ⟨by simpa using hx, rfl⟩

/-- The maximum of `-x²` is framed by one of the two unit vectors, the same for all parameters. -/
theorem isTypicalFamily_neg_sq_iff (v : Total 0 1 l → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    IsTypicalFamily 1 k Set.univ (fun x : Total 0 1 l => -x.2.1 0 ^ 2) v ↔ 1 ≤ k ∧
      ∃ a : ℝ, a ^ 2 = 1 ∧ v = lineFrame fun x => if x.2.1 0 = 0 then a else 0 := by
  rw [isTypicalFamily_line_iff (f := fun x => -x.2.1 0 ^ 2) (g := fun e => -e.2.1 0 ^ 2)
    (f' := fun x => -(2 * x.2.1 0)) (f'' := fun _ => -2) (f''' := fun _ => 0) (by fun_prop)
    (fun _ => rfl) (fun _ t => by simpa using (hasDerivAt_pow 2 t).fun_neg)
    (fun _ t => by simpa using ((hasDerivAt_id' t).const_mul 2).fun_neg)
    fun _ t => hasDerivAt_const t (-2)]
  constructor
  · rintro ⟨h, hc⟩
    have h1 (x : Total 0 1 l) (hx : x.2.1 0 = 0) :
        1 ≤ k ∧ (v x 0).2 0 ^ 2 = 1 ∧ v x = lineFrame (fun x => (v x 0).2 0) x := by
      obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, hk, a, ha, hv⟩ | ⟨-, h1, -⟩ := h x
      · simp [hx] at h1
      · norm_num at h1
      · have h1 : (v x 0).2 0 = a := by simp [hv]
        exact ⟨hk, by rw [h1]; linarith, by rw [lineFrame, h1, hv]⟩
      · norm_num at h1
    have h2 : Continuous fun q : ExtSimplex l => (v (0, 0, q) 0).2 0 := by
      have h3 : Continuous fun q : ExtSimplex l => ((0, 0, q) : Total 0 1 l) := by fun_prop
      have h4 := (hc 0).comp_continuous h3 fun q h4 => ?_
      · exact (continuous_apply 0).comp (continuous_snd.comp h4)
      · have h5 := (h1 (0, 0, q) rfl).2.1
        rw [show v (0, 0, q) 0 = 0 from h4] at h5
        simp at h5
    have := ExtSimplex.preconnectedSpace l
    obtain ⟨a, ha, h3⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ ∀ q : ExtSimplex l, (v (0, 0, q) 0).2 0 = a := by
      rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq h2.continuousOn
        (continuousOn_const (c := (1 : ℝ)))
        (fun q _ => (h1 (0, 0, q) rfl).2.1.trans (one_pow 2).symm) (fun _ => one_ne_zero)
        with h3 | h3
      · exact ⟨1, one_pow 2, fun q => h3 (Set.mem_univ q)⟩
      · exact ⟨-1, by norm_num, fun q => h3 (Set.mem_univ q)⟩
    refine ⟨(h1 (0, 0, ExtSimplex.vertex 0) rfl).1, a, ha, funext fun x => ?_⟩
    by_cases hx : x.2.1 0 = 0
    · have h4 : x = (0, 0, x.2.2) := Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => by
        rw [Fin.fin_one_eq_zero i, hx]; rfl) rfl)
      rw [(h1 x hx).2.2, lineFrame, lineFrame, if_pos hx, h4, h3]
    · obtain ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ := h x
      · simp [h1, lineFrame, hx]
      all_goals simp [hx] at h1
  · rintro ⟨hk, a, ha, rfl⟩
    refine ⟨fun x => ?_, fun i => (continuousOn_const (c := lineFrame (l := l) (fun _ => a)
      (0, 0, ExtSimplex.vertex 0) i)).congr fun x hx => ?_⟩
    · by_cases hx : x.2.1 0 = 0
      · refine .inr (.inr (.inl ⟨by simp [hx], by norm_num, hk, a, by linarith, ?_⟩))
        simp [lineFrame, hx]
      · exact .inl ⟨by simpa using hx, by simp [lineFrame, hx]⟩
    · simp only [Set.mem_ofPred_eq, ne_eq, lineFrame_eq_zero_iff, ite_eq_right_iff,
        Classical.not_imp] at hx
      simp [lineFrame, hx.2.1]

/-- The inflection point of `x³` is a birth–death singularity of index `0`.  So it needs `k ≥ 1`,
but no vectors. -/
theorem isTypicalFamily_cube_iff (v : Total 0 1 l → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    IsTypicalFamily 1 k Set.univ (fun x : Total 0 1 l => x.2.1 0 ^ 3) v ↔ 1 ≤ k ∧ v = 0 := by
  rw [isTypicalFamily_line_iff (f := fun x => x.2.1 0 ^ 3) (g := fun e => e.2.1 0 ^ 3)
    (f' := fun x => 3 * x.2.1 0 ^ 2) (f'' := fun x => 3 * (2 * x.2.1 0)) (f''' := fun _ => 3 * 2)
    (by fun_prop) (fun _ => rfl) (fun _ t => by simpa using hasDerivAt_pow 3 t)
    (fun _ t => by simpa using (hasDerivAt_pow 2 t).const_mul 3)
    fun _ t => by simpa using ((hasDerivAt_id' t).const_mul 2).const_mul 3]
  constructor
  · rintro ⟨h, -⟩
    have h1 (x : Total 0 1 l) : (x.2.1 0 = 0 → 1 ≤ k) ∧ v x = 0 := by
      obtain ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, -, h1, h2, -⟩ := h x
      · exact ⟨fun h3 => absurd (by simp [h3]) h1, h2⟩
      · simp_all
      · simp_all
      · exact ⟨fun _ => h1, h2⟩
    exact ⟨(h1 (0, 0, ExtSimplex.vertex 0)).1 rfl, funext fun x => (h1 x).2⟩
  · rintro ⟨hk, rfl⟩
    refine ⟨fun x => ?_, fun _ => continuousOn_const⟩
    rcases eq_or_ne (x.2.1 0) 0 with hx | hx
    · exact .inr (.inr (.inr ⟨by simp [hx], by simp [hx], hk, rfl, 1, by norm_num, by simp⟩))
    · exact .inl ⟨by simpa using hx, rfl⟩

/-- The minimum of `x⁴` is not allowed. -/
theorem not_isTypicalFamily_quartic (v : Total 0 1 l → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    ¬ IsTypicalFamily 1 k Set.univ (fun x : Total 0 1 l => x.2.1 0 ^ 4) v := by
  rw [isTypicalFamily_line_iff (f := fun x => x.2.1 0 ^ 4) (g := fun e => e.2.1 0 ^ 4)
    (f' := fun x => 4 * x.2.1 0 ^ 3) (f'' := fun x => 4 * (3 * x.2.1 0 ^ 2))
    (f''' := fun x => 4 * (3 * (2 * x.2.1 0))) (by fun_prop) (fun _ => rfl)
    (fun _ t => by simpa using hasDerivAt_pow 4 t)
    (fun _ t => by simpa using (hasDerivAt_pow 3 t).const_mul 4)
    fun _ t => by simpa using ((hasDerivAt_pow 2 t).const_mul 3).const_mul 4]
  rintro ⟨h, -⟩
  obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, -, -, w, h1, -⟩ := h (0, 0, ExtSimplex.vertex 0)
  all_goals simp at h1

/-- The function has to depend smoothly on the parameter. -/
theorem not_isTypicalFamily_abs (v : Total 0 1 1 → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    ¬ IsTypicalFamily 1 k Set.univ (fun x : Total 0 1 1 => x.2.1 0 + |x.2.2.1 0|) v := fun h => by
  obtain ⟨g, hg, h1⟩ := h.exists_contDiff (0, 0, ExtSimplex.vertex 1) trivial
  let P (u : ℝ) : Total 0 1 1 := (0, 0, ⟨![u, 1 - u], by simp [Fin.sum_univ_two]⟩)
  have hP : Continuous P := by
    refine continuous_const.prodMk (continuous_const.prodMk
      (Continuous.subtype_mk (continuous_pi fun i => ?_) _))
    fin_cases i <;> simp <;> fun_prop
  have hP0 : P 0 = (0, 0, ExtSimplex.vertex 1) := by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (funext fun i => ?_)))
    fin_cases i <;> simp [P, ExtSimplex.vertex]
  rw [nhdsWithin_univ, ← hP0] at h1
  have h2 : (fun u => |u|) =ᶠ[𝓝 0] fun u => g (0, 0, ![u, 1 - u]) := by
    filter_upwards [hP.continuousAt h1] with u hu
    simpa [P, Total.toAmbient] using hu
  have h3 : DifferentiableAt ℝ (fun u => g (0, 0, ![u, 1 - u])) 0 := by
    have h4 : ContDiff ℝ ∞ fun u : ℝ => ![u, 1 - u] := contDiff_pi.2 fun i => by
      fin_cases i <;> simp <;> fun_prop
    have h5 : ContDiff ℝ ∞ fun u => g (0, 0, ![u, 1 - u]) := by fun_prop
    exact h5.contDiffAt.differentiableAt (by simp)
  exact not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq h2)

/-- In the family `x³ - 3 q² x` two critical points meet for `q = 0`.  Near this point the vector at
the maximum points upwards, and so it does everywhere. -/
theorem isTypicalFamily_cubicFamily_iff (v : Total 0 1 1 → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    IsTypicalFamily 1 k Set.univ cubicFamily v ↔ 1 ≤ k ∧ v = lineFrame fun x =>
      if x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2 ∧ x.2.1 0 < 0 then (√(-3 * x.2.1 0))⁻¹ else 0 := by
  rw [isTypicalFamily_line_iff (f := cubicFamily)
    (g := fun e => e.2.1 0 ^ 3 - 3 * e.2.2 0 ^ 2 * e.2.1 0)
    (f' := fun x => 3 * (x.2.1 0 ^ 2 - x.2.2.1 0 ^ 2)) (f'' := fun x => 6 * x.2.1 0)
    (f''' := fun _ => 6) (by fun_prop) (fun _ => rfl) (fun q t => ?_) (fun q t => ?_)
    fun q t => by simpa using (hasDerivAt_id' t).const_mul 6]
  rotate_left
  · refine ((hasDerivAt_pow 3 t).fun_sub
      ((hasDerivAt_id' t).const_mul (3 * q.1 0 ^ 2))).congr_deriv ?_
    norm_num
    ring
  · refine (((hasDerivAt_pow 2 t).sub_const (q.1 0 ^ 2)).const_mul 3).congr_deriv ?_
    norm_num
    ring
  set τ : (Fin 0 → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1) with hτ
  have hτ1 : ‖τ‖ = 1 := by simp only [hτ, Prod.norm_def, norm_zero, pi_norm_const, norm_one]; simp
  constructor
  · rintro ⟨h, hc⟩
    -- At a maximum there is one vector, with known length.
    have h1 (x : Total 0 1 1) (hx : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2) (ht : x.2.1 0 < 0) :
        1 ≤ k ∧ ∃ a : ℝ, a ^ 2 = (-3 * x.2.1 0)⁻¹ ∧ v x = Pi.single 0 (a • τ) := by
      obtain ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, hk, a, ha, hv⟩ | ⟨-, h1, -⟩ := h x
      · simp [hx] at h1
      · linarith
      · refine ⟨hk, a, ?_, hv⟩
        have := ht.ne
        field_simp
        linarith
      · exact absurd h1 (by linarith)
    have h2 (x : Total 0 1 1) (hx : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2) (ht : x.2.1 0 < 0) :
        (v x 0).2 0 ≠ 0 := by
      obtain ⟨-, a, ha, hv⟩ := h1 x hx ht
      have h3 : a ≠ 0 := by
        rintro rfl
        have := inv_pos.2 (by linarith : 0 < -3 * x.2.1 0)
        linarith
      simpa [hv, hτ] using h3
    -- It points upwards near `q = 0`, and so on the path of maxima from there.
    have h3 (x : Total 0 1 1) (hx : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2) (ht : x.2.1 0 < 0) :
        0 < (v x 0).2 0 := by
      set e : ℝ := x.2.2.1 0 / -x.2.1 0 with he
      have he2 : e ^ 2 = 1 := by
        rw [he, div_pow, neg_sq, hx, div_self]
        rw [← hx]
        exact pow_ne_zero 2 ht.ne
      let P (u : ℝ) : Total 0 1 1 :=
        (0, fun _ => -u, ⟨![e * u, 1 - e * u], by simp [Fin.sum_univ_two]⟩)
      have hP : Continuous P := by
        refine continuous_const.prodMk ((by fun_prop : Continuous fun u : ℝ => fun _ : Fin 1 => -u)
          |>.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _))
        fin_cases i <;> simp <;> fun_prop
      have hPu (u : ℝ) : (P u).2.1 0 ^ 2 = (P u).2.2.1 0 ^ 2 := by
        simp [P, mul_pow, he2]
      have hPx : P (-x.2.1 0) = x := by
        have h3 : e * -x.2.1 0 = x.2.2.1 0 := div_mul_cancel₀ _ (neg_ne_zero.2 ht.ne)
        have h4 : x.2.2.1 0 + x.2.2.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2.2
        refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) (Subtype.ext
          (funext fun i => ?_)))
        · simp [P, Fin.fin_one_eq_zero i]
        · fin_cases i
          · exact h3
          · exact (by linarith : 1 - e * -x.2.1 0 = x.2.2.1 1)
      have hB0 (u : ℝ) (hu : u ∈ Set.Ioi 0) : (v (P u) 0).2 0 ≠ 0 :=
        h2 _ (hPu u) (neg_neg_of_pos hu)
      have hBc : ContinuousOn (fun u => (v (P u) 0).2 0) (Set.Ioi 0) := by
        have := (hc 0).comp hP.continuousOn fun u hu => fun h => hB0 u hu (by rw [h]; rfl)
        exact (continuous_apply 0).comp_continuousOn (continuous_snd.comp_continuousOn this)
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Set.Ioi (0 : ℝ), 0 < (v (P u) 0).2 0 := by
        obtain ⟨h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, -, -, -, w, hw, hwt⟩ := h (P 0)
        · simp [P] at h3
        · simp [P] at h3
        · simp [P] at h3
        · replace hw : 0 < w := by linarith
          have h4 : Tendsto P (𝓝[>] 0) (𝓝[{y | v y 0 ≠ 0}] (P 0)) :=
            hP.continuousWithinAt.tendsto_nhdsWithin fun u hu h => hB0 u hu (by rw [h]; rfl)
          have h5 := ((continuous_apply 0).comp continuous_snd).tendsto _ |>.comp (hwt.comp h4)
          have h6 : 0 < (‖w • τ‖⁻¹ • w • τ).2 0 := by
            have : 0 < ‖w • τ‖ := by rw [norm_smul, hτ1, mul_one]; exact norm_pos_iff.2 hw.ne'
            exact mul_pos (inv_pos.2 this) (mul_pos hw one_pos)
          obtain ⟨u, h7, hu⟩ := ((h5.eventually (lt_mem_nhds h6)).and self_mem_nhdsWithin).exists
          exact ⟨u, hu, pos_of_mul_pos_right (a := ‖v (P u) 0‖⁻¹) h7 (by positivity)⟩
      by_contra hx0
      rw [← hPx] at hx0
      have h3 := isPreconnected_Ioi.intermediate_value (neg_pos.2 ht) hu hBc
      obtain ⟨u', hu', h4⟩ := h3 ⟨not_lt.1 hx0, hu'.le⟩
      exact hB0 u' hu' h4
    refine ⟨(h1 (0, fun _ => -1, ExtSimplex.vertex 0) (by simp [ExtSimplex.vertex])
      (by simp)).1, funext fun x => ?_⟩
    by_cases hx : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2 ∧ x.2.1 0 < 0
    · obtain ⟨-, a, ha, hv⟩ := h1 x hx.1 hx.2
      have h4 := h3 x hx.1 hx.2
      rw [hv, lineFrame, if_pos hx, ← Real.sqrt_inv, ← ha, Real.sqrt_sq]
      simpa [hv, hτ] using h4.le
    · have h4 : v x = 0 := by
        obtain ⟨-, h4⟩ | ⟨-, -, -, h4⟩ | ⟨h4, h5, -⟩ | ⟨-, -, -, h4, -⟩ := h x
        · exact h4
        · exact h4
        · exact absurd ⟨by linarith, by linarith⟩ hx
        · exact h4
      simp [h4, lineFrame, hx]
  · rintro ⟨hk, hv⟩
    have hv0 (x : Total 0 1 1) (hx : ¬(x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2 ∧ x.2.1 0 < 0)) : v x = 0 := by
      simp [hv, lineFrame, hx]
    have hv1 (x : Total 0 1 1) (hx : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2) (ht : x.2.1 0 < 0) :
        v x = Pi.single 0 ((√(-3 * x.2.1 0))⁻¹ • τ) := by
      rw [hv, lineFrame, if_pos ⟨hx, ht⟩]
    have hv2 {x : Total 0 1 1} {i : ℕ} (hx : v x i ≠ 0) :
        x.2.1 0 < 0 ∧ i = 0 ∧ v x i = (√(-3 * x.2.1 0))⁻¹ • τ := by
      have h1 : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2 ∧ x.2.1 0 < 0 :=
        not_not.1 fun h => hx (congrFun (hv0 x h) i)
      rw [hv1 x h1.1 h1.2] at hx ⊢
      rcases eq_or_ne i 0 with rfl | hi
      · exact ⟨h1.2, rfl, Pi.single_eq_same _ _⟩
      · exact absurd (Pi.single_eq_of_ne hi _) hx
    refine ⟨fun x => ?_, fun i => ?_⟩
    · by_cases hx : x.2.1 0 ^ 2 = x.2.2.1 0 ^ 2
      · have h1 : 3 * (x.2.1 0 ^ 2 - x.2.2.1 0 ^ 2) = 0 := by rw [hx, sub_self, mul_zero]
        rcases lt_trichotomy (x.2.1 0) 0 with ht | ht | ht
        · refine .inr (.inr (.inl ⟨h1, by linarith, hk, (√(-3 * x.2.1 0))⁻¹, ?_, hv1 x hx ht⟩))
          rw [inv_pow, Real.sq_sqrt (by linarith)]
          have := ht.ne
          field_simp
          norm_num
        · refine .inr (.inr (.inr ⟨h1, by linarith, hk, hv0 x fun h => h.2.ne ht, 1, by norm_num,
            ?_⟩))
          rw [one_smul, hτ1, inv_one, one_smul]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          obtain ⟨h2, -, h3⟩ := hv2 hy
          have h4 : 0 < (√(-3 * y.2.1 0))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
          rw [h3, norm_smul, hτ1, mul_one, Real.norm_of_nonneg h4.le, smul_smul,
            inv_mul_cancel₀ h4.ne', one_smul]
        · exact .inr (.inl ⟨h1, by linarith, by omega, hv0 x fun h => h.2.not_gt ht⟩)
      · exact .inl ⟨by simpa [sub_eq_zero] using hx, hv0 x fun h => hx h.1⟩
    · have h1 : ContinuousOn (fun x : Total 0 1 1 => (√(-3 * x.2.1 0))⁻¹ • τ) {x | v x i ≠ 0} := by
        have h2 : Continuous fun x : Total 0 1 1 => √(-3 * x.2.1 0) := by fun_prop
        refine (h2.continuousOn.inv₀ fun x hx => ?_).smul continuousOn_const
        have := (hv2 hx).1
        exact (Real.sqrt_pos.2 (by linarith)).ne'
      exact h1.congr fun x hx => (hv2 hx).2.2

end Line

section Space

variable {d : ℕ} {k : ℤ}

/-- The maximum of `-|x|²` is framed by the orthonormal bases. -/
theorem isFramedMorsePoint_neg_norm_sq_iff {j : ℕ} (u : Fin j → EuclideanSpace ℝ (Fin d)) :
    IsFramedMorsePoint 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2)
      0 u ↔ j = d ∧ Orthonormal ℝ u := by
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := -innerSL ℝ
  have hB' (u w : EuclideanSpace ℝ (Fin d)) : B u w = -inner ℝ u w :=
    congrArg Neg.neg (innerSL_apply_apply ℝ u w)
  have hB : (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2) = fun y => B y y :=
    funext fun y => by rw [hB', real_inner_self_eq_norm_sq]
  have h1 (u w : EuclideanSpace ℝ (Fin d)) : Manifold.chartHessianB 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2) 0 u w = inner ℝ u w * -2 := by
    rw [Manifold.chartHessian_eq_fderiv_fderiv, hB, SecondDerivative.fderiv_fderiv_bilin_self]
    rw [add_apply, add_apply, ContinuousLinearMap.flip_apply, hB', hB', real_inner_comm]
    ring
  have h2 : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2) 0 := by
    have h2 := SecondDerivative.hasFDerivAt_bilin_self B 0
    rw [← hB, map_zero, map_zero, add_zero] at h2
    refine ⟨BoundarylessManifold.isInteriorPoint, Manifold.isCriticalPoint_iff_fderiv.2
      ⟨h2.differentiableAt, h2.fderiv⟩, fun u hu => ⟨u, ?_⟩⟩
    rw [h1]
    simpa using hu
  have h3 : Manifold.morseIndexB 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2) 0 = d := by
    rw [Manifold.morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => ?_]
    · exact finrank_euclideanSpace_fin
    · rw [h1]
      nlinarith [real_inner_self_pos.2 hu]
  unfold IsFramedMorsePoint
  rw [and_iff_right h2, h3, eq_comm, orthonormal_iff_ite]
  refine and_congr_right fun _ => forall₂_congr fun i j => ?_
  rw [h1]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- The maximum of `-x₁² - ⋯ - x_d²` is framed by the orthonormal bases. -/
theorem isTypicalFamily_neg_sum_sq_iff (v : Total 0 d 0 → ℕ → (Fin 0 → ℝ) × (Fin d → ℝ)) :
    IsTypicalFamily d k Set.univ (fun x : Total 0 d 0 => -∑ i, x.2.1 i ^ 2) v ↔ d ≤ k ∧
      ∃ e : Fin d → EuclideanSpace ℝ (Fin d), Orthonormal ℝ e ∧
        v = fun x i => if h : x.2.1 = 0 ∧ i < d then (0, (e ⟨i, h.2⟩).ofLp) else 0 := by
  -- The chart at the point `x`.
  let c (x : Total 0 d 0) (y : EuclideanSpace ℝ (Fin d)) : (Fin 0 → ℝ) × (Fin d → ℝ) :=
    (0, x.2.1 + y.ofLp)
  have hcd (x : Total 0 d 0) : HasFDerivAt (c x)
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] Fin 0 → ℝ).prod
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) 0 :=
    (hasFDerivAt_const _ _).prodMk ((EuclideanSpace.equiv (Fin d) ℝ).hasFDerivAt.const_add _)
  have hcd' (x : Total 0 d 0) (u : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (c x) 0 u = (0, u.ofLp) := by
    rw [(hcd x).fderiv]
    rfl
  have hc (x : Total 0 d 0) : IsParametrization Set.univ x (c x) := by
    refine ⟨.of_forall fun y => ?_, Prod.ext (Subsingleton.elim _ _) (add_zero _), ?_,
      .of_forall fun _ => trivial⟩
    · exact contDiffAt_const.prodMk
        (contDiffAt_const.add (EuclideanSpace.equiv (Fin d) ℝ).contDiff.contDiffAt)
    · rw [(hcd x).fderiv]
      exact fun u w h => (EuclideanSpace.equiv (Fin d) ℝ).injective (congrArg Prod.snd h)
  have hf (x : Total 0 d 0) : inMember (fun x => -∑ i, x.2.1 i ^ 2) x (c x) =
      fun y => -‖WithLp.toLp 2 x.2.1 + y‖ ^ 2 := funext fun y => by
    simp [inMember, c, EuclideanSpace.real_norm_sq_eq]
  have h0 (x : Total 0 d 0) (hx : x.2.1 = 0) : inMember (fun x => -∑ i, x.2.1 i ^ 2) x (c x) =
      fun y => -‖y‖ ^ 2 := by
    simp [hf, hx]
  have h1 (x : Total 0 d 0) (hx : x.2.1 ≠ 0) :
      fderiv ℝ (inMember (fun x => -∑ i, x.2.1 i ^ 2) x (c x)) 0 ≠ 0 := fun h => by
    rw [hf, fderiv_comp_add_left (f := fun y => -‖y‖ ^ 2), add_zero] at h
    have h1 := (hasStrictFDerivAt_norm_sq (WithLp.toLp 2 x.2.1)).hasFDerivAt.fun_neg.fderiv
    have h2 := DFunLike.congr_fun (h1.symm.trans h) (WithLp.toLp 2 x.2.1)
    simp at h2
    exact hx h2
  have h2 := (isFramedMorsePoint_neg_norm_sq_iff _).2
    ⟨rfl, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal⟩
  have h3 := (Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 h2.1).1.2
  have h4 (x : Total 0 d 0) : IsTypicalPoint k Set.univ (fun x => -∑ i, x.2.1 i ^ 2) v x (c x) ↔
      (x.2.1 ≠ 0 ∧ v x = 0) ∨ (x.2.1 = 0 ∧ d ≤ k ∧ ∃ e : Fin d → EuclideanSpace ℝ (Fin d),
        Orthonormal ℝ e ∧ v x = fun i => if h : i < d then (0, (e ⟨i, h⟩).ofLp) else 0) := by
    constructor
    · rintro ⟨j, u, hu, hj0, ⟨hj, rfl⟩ | ⟨hj, hjk⟩ | ⟨w, hj, -⟩⟩
      · exact .inl ⟨fun hx => hj (by rw [h0 x hx, h3]), funext fun i => hj0 i i.zero_le⟩
      · have hx : x.2.1 = 0 := not_not.1 fun hx => h1 x hx
          (Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 hj.1).1.2
        rw [h0 x hx] at hj
        obtain ⟨rfl, hu'⟩ := (isFramedMorsePoint_neg_norm_sq_iff u).1 hj
        refine .inr ⟨hx, hjk, u, hu', funext fun i => ?_⟩
        split_ifs with hi
        · exact (hu ⟨i, hi⟩).trans (hcd' x _)
        · exact hj0 i (not_lt.1 hi)
      · have hx : x.2.1 = 0 := not_not.1 fun hx => h1 x hx
          (Manifold.isCriticalPoint_iff_fderiv.1 hj.1.exists_ker_eq_span.1).2
        rw [h0 x hx] at hj
        obtain ⟨w', hw'⟩ := h2.1.2.2 _ (hj.linearIndependent.ne_zero (Fin.last j))
        exact absurd (hj.2.2.1 w') hw'
    · rintro (⟨hx, hv⟩ | ⟨hx, hk, e, he, hv⟩)
      · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i _ => congrFun hv i, .inl ⟨h1 x hx, rfl⟩⟩
      · refine ⟨d, e, fun i => ?_, fun i hi => ?_, .inr (.inl ⟨?_, hk⟩)⟩
        · rw [hcd', hv]
          exact dif_pos i.2
        · rw [hv]
          exact dif_neg hi.not_gt
        · rw [h0 x hx]
          exact (isFramedMorsePoint_neg_norm_sq_iff e).2 ⟨rfl, he⟩
  have h5 (x y : Total 0 d 0) (hx : x.2.1 = 0) (hy : y.2.1 = 0) : x = y :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (hx.trans hy.symm) (Subsingleton.elim _ _))
  constructor
  · intro h
    obtain ⟨hx, -⟩ | ⟨-, hk, e, he, hv⟩ :=
      (h4 (0, 0, ExtSimplex.vertex 0)).1 (h.isTypicalPoint_of (hc _))
    · exact absurd rfl hx
    refine ⟨hk, e, he, funext fun x => ?_⟩
    by_cases hx : x.2.1 = 0
    · rw [h5 x (0, 0, ExtSimplex.vertex 0) hx rfl, hv]
      simp
    · obtain ⟨-, h6⟩ | ⟨h6, -⟩ := (h4 x).1 (h.isTypicalPoint_of (hc x))
      · simp [h6, hx]
        rfl
      · exact absurd h6 hx
  · rintro ⟨hk, e, he, hv⟩
    refine ⟨fun x _ => by simpa using isSubmersiveOnAt_univ x, fun x _ =>
      ⟨fun e => -∑ i, e.2.1 i ^ 2, by fun_prop, .of_forall fun _ => rfl⟩,
      fun x _ => ⟨c x, hc x, (h4 x).2 ?_⟩, fun i =>
        Set.Subsingleton.continuousOn (fun x hx y hy => h5 x y ?_ ?_) _⟩
    · by_cases hx : x.2.1 = 0
      · exact .inr ⟨hx, hk, e, he, by simp [hv, hx]⟩
      · exact .inl ⟨hx, by simp [hv, hx]; rfl⟩
    · exact not_not.1 fun h => hx.2 (by simp [hv, h])
    · exact not_not.1 fun h => hy.2 (by simp [hv, h])

end Space

variable {r n d l : ℕ} {k k' : ℤ} {M : Set (Total r d l)} {f : Total r d l → ℝ}
  {v : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)} {x : Total r d l}

/-- The space `ℝ^r × ℝ^d` has the dimension `r + d` only. -/
theorem eq_of_isTypicalFamily_univ (h : IsTypicalFamily n k Set.univ f v) : n = r + d :=
  (finrank_verticalSpace h.submersion (Set.mem_univ (0, 0, ExtSimplex.vertex 0))).symm.trans
    (finrank_verticalSpace (fun x _ => isSubmersiveOnAt_univ x) (Set.mem_univ _))

/-- A larger bound allows more. -/
theorem isTypicalFamily_mono (hk : k ≤ k') (h : IsTypicalFamily n k M f v) :
    IsTypicalFamily n k' M f v :=
  h.mono hk

/-- From the dimension on the bound allows everything. -/
theorem isTypicalFamily_iff_of_le (hk : n ≤ k) :
    IsTypicalFamily n k M f v ↔ IsTypicalFamily n n M f v := by
  refine ⟨fun h => ⟨h.submersion, h.exists_contDiff, fun x hx => ?_, h.continuousOn⟩,
    isTypicalFamily_mono hk⟩
  obtain ⟨c, hc, j, u, hu, h0, hj⟩ := h.isTypicalPoint x hx
  refine ⟨c, hc, j, u, hu, h0, hj.imp_right (Or.imp (fun hj => ⟨hj.1, ?_⟩) ?_)⟩
  · have := (linearIndependent_of_frame hj.1.2.2).fintype_card_le_finrank
    simpa using this
  · rintro ⟨w, hj, -, hw⟩
    refine ⟨w, hj, ?_, hw⟩
    have := hj.linearIndependent.fintype_card_le_finrank
    simp at this
    omega

/-- For a negative bound there are no critical points and no vectors. -/
theorem isTypicalFamily_iff_of_neg (hk : k < 0) : IsTypicalFamily n k M f v ↔
    IsSubmersed n M ∧ (∀ x ∈ M, ∃ g : Ambient r d l → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ y in 𝓝[M] x, f y = g y.toAmbient) ∧
      ∀ x ∈ M, v x = 0 ∧ ∀ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ),
        IsParametrization M x c → fderiv ℝ (inMember f x c) 0 ≠ 0 := by
  constructor
  · refine fun h => ⟨h.submersion, h.exists_contDiff, fun x hx => ?_⟩
    have h1 {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}
        (hc : IsParametrization M x c) : v x = 0 ∧ fderiv ℝ (inMember f x c) 0 ≠ 0 := by
      obtain ⟨j, u, -, h0, ⟨h1, rfl⟩ | ⟨-, hj⟩ | ⟨w, -, hj, -⟩⟩ := h.isTypicalPoint_of hc
      · exact ⟨funext fun i => h0 i i.zero_le, h1⟩
      · omega
      · omega
    obtain ⟨c, hc, -⟩ := h.isTypicalPoint x hx
    exact ⟨(h1 hc).1, fun c hc => (h1 hc).2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_, fun i => ?_⟩
    · obtain ⟨c, hc⟩ := exists_isParametrization h1 hx
      exact ⟨c, hc, 0, Fin.elim0, fun i => i.elim0, fun i _ => congrFun (h3 x hx).1 i,
        .inl ⟨(h3 x hx).2 c hc, rfl⟩⟩
    · refine continuousOn_empty _ |>.mono fun x hx => hx.2 ?_
      rw [(h3 x hx.1).1]
      rfl

/-- On a single manifold the condition is one on the function.  It has suitable vectors if its
critical points are non-degenerate, of index at most `k`, and birth–death singularities, of index
less than `k`. -/
theorem exists_isTypicalFamily_iff {M : Set (Total r d 0)} {f : Total r d 0 → ℝ}
    (hM : IsSubmersed n M) (hf : ∀ x ∈ M, ∃ g : Ambient r d 0 → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ y in 𝓝[M] x, f y = g y.toAmbient) : (∃ v, IsTypicalFamily n k M f v) ↔
      ∀ x ∈ M, ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ), IsParametrization M x c ∧
        (fderiv ℝ (inMember f x c) 0 ≠ 0 ∨
          (Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c)
              0 ∧ Manifold.morseIndexB 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c) 0 ≤ k) ∨
          ∃ j : ℕ, BirthDeath.IsSingularity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c) 0 j ∧
            j < k) := by
  constructor
  · rintro ⟨v, h⟩ x hx
    obtain ⟨c, hc, j, u, -, -, ⟨h1, -⟩ | ⟨h1, hj⟩ | ⟨w, h1, hj, -⟩⟩ := h.isTypicalPoint x hx
    · exact ⟨c, hc, .inl h1⟩
    · exact ⟨c, hc, .inr (.inl ⟨h1.1, by rwa [h1.2.1]⟩)⟩
    · exact ⟨c, hc, .inr (.inr ⟨j, h1.1, hj⟩)⟩
  · intro h
    -- At each point there are vectors as in a family, for a single function.
    have h1 (x : Total r d 0) : ∃ vx : ℕ → (Fin r → ℝ) × (Fin d → ℝ), x ∈ M →
        ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ), IsParametrization M x c ∧
          ∃ (j : ℕ) (u : Fin j → EuclideanSpace ℝ (Fin n)),
            (∀ i : Fin j, vx i = fderiv ℝ c 0 (u i)) ∧ (∀ i, j ≤ i → vx i = 0) ∧
            ((fderiv ℝ (inMember f x c) 0 ≠ 0 ∧ j = 0) ∨
              (IsFramedMorsePoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c) 0 u ∧ j ≤ k) ∨
              ∃ w, IsFramedBirthDeathPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (inMember f x c) 0
                (Fin.snoc u w : Fin (j + 1) → EuclideanSpace ℝ (Fin n)) ∧ j < k) := by
      by_cases hx : x ∈ M
      swap
      · exact ⟨0, fun h => absurd h hx⟩
      obtain ⟨c, hc, h1⟩ := h x hx
      have key {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin n)) :
          ∃ vx : ℕ → (Fin r → ℝ) × (Fin d → ℝ),
            (∀ i : Fin m, vx i = fderiv ℝ c 0 (u i)) ∧ ∀ i, m ≤ i → vx i = 0 :=
        ⟨fun i => if h : i < m then fderiv ℝ c 0 (u ⟨i, h⟩) else 0, fun i => by simp,
          fun i hi => dif_neg hi.not_gt⟩
      obtain h1 | ⟨h1, hk⟩ | ⟨j, h1, hj⟩ := h1
      · exact ⟨0, fun _ => ⟨c, hc, 0, Fin.elim0, fun i => i.elim0, fun _ _ => rfl, .inl ⟨h1, rfl⟩⟩⟩
      · obtain ⟨u, hu⟩ :=
          exists_isFramedMorsePoint h1 (hc.contDiffAt_inMember (hf x hx)).contMDiffAt
        obtain ⟨vx, h2, h3⟩ := key u
        exact ⟨vx, fun _ => ⟨c, hc, _, u, h2, h3, .inr (.inl ⟨hu, hk⟩)⟩⟩
      · obtain ⟨t, ht⟩ := exists_isFramedBirthDeathPoint h1
        obtain ⟨vx, h2, h3⟩ := key (Fin.init t)
        refine ⟨vx, fun _ => ⟨c, hc, j, _, h2, h3, .inr (.inr ⟨t (Fin.last j), ?_, hj⟩)⟩⟩
        exact (congrArg (IsFramedBirthDeathPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (inMember f x c) 0) (Fin.snoc_init_self t)).mpr ht
    choose v h1 using h1
    -- They vanish outside the critical points, which are isolated.
    have h2 (y : Total r d 0) (hy : y ∈ M) : v y = 0 ∨
        ∃ c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ), IsParametrization M y c ∧
          fderiv ℝ (inMember f y c) 0 = 0 ∧ ∀ᶠ a in 𝓝[≠] 0, fderiv ℝ (inMember f y c) a ≠ 0 := by
      obtain ⟨c, hc, j, u, -, h0, ⟨-, rfl⟩ | ⟨h2, -⟩ | ⟨w, h2, -⟩⟩ := h1 y hy
      · exact .inl (funext fun i => h0 i i.zero_le)
      · exact .inr ⟨c, hc, (Manifold.isNondegenerateCriticalPoint_iff_fderiv.1 h2.1).1.2,
          h2.eventually_fderiv_ne_zero (hc.contDiffAt_inMember (hf y hy))⟩
      · exact .inr ⟨c, hc, (Manifold.isCriticalPoint_iff_fderiv.1 h2.1.exists_ker_eq_span.1).2,
          h2.eventually_fderiv_ne_zero⟩
    have h3 {x : Total r d 0} {c : EuclideanSpace ℝ (Fin n) → (Fin r → ℝ) × (Fin d → ℝ)}
        (hc : IsParametrization M x c) (hx : ∀ᶠ a in 𝓝[≠] 0, fderiv ℝ (inMember f x c) a ≠ 0) :
        ∀ᶠ y in 𝓝[M] x, y ≠ x → v y = 0 :=
      eventually_eq_zero hM hf
        (fun y hy => (h2 y hy).imp_right fun ⟨c, hc, h, _⟩ => ⟨c, hc, h⟩) hc hx
    refine ⟨v, hM, hf, fun x hx => ?_, fun i x hx => ?_⟩
    · obtain ⟨c, hc, j, u, hu, h0, hj⟩ := h1 x hx
      refine ⟨c, hc, j, u, hu, h0, hj.imp_right (Or.imp_right ?_)⟩
      rintro ⟨w, hw, hj⟩
      have h4 : 𝓝[{y ∈ M | v y j ≠ 0}] x = ⊥ := by
        refine eventually_false_iff_eq_bot.1 ?_
        filter_upwards [nhdsWithin_mono x (Set.sep_subset _ _) (h3 hc hw.eventually_fderiv_ne_zero),
          self_mem_nhdsWithin] with y hy hyj
        refine hyj.2 (congrFun (hy ?_) j)
        rintro rfl
        exact hyj.2 (h0 j le_rfl)
      exact ⟨w, hw, hj, h4 ▸ tendsto_bot⟩
    · obtain ⟨c, hc, -, h4⟩ := (h2 x hx.1).resolve_left fun h => hx.2 (congrFun h i)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_mono x (Set.sep_subset _ _) (h3 hc h4), self_mem_nhdsWithin]
        with y hy hyi
      rw [not_not.1 fun h => hyi.2 (congrFun (hy h) i)]

end Published2.FramedFunction.FamilySanity
