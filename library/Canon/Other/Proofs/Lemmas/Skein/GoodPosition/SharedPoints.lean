import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlideAdmissible
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.NearParameter
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sliding tangles that share their points near the slabs

Where the points of one tangle lie among those of another, their velocities in the coordinates of a
band are parallel. Passing a gate and the slid point see the velocity only up to a factor, so slabs
good for one tangle are good for another with the same points near them, and the slid tangles
again have the same points there.
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- Curves through one point, the first running in points of the second, have parallel
velocities there. -/
lemma exists_eq_smul_velocity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P Q : ℝ → V}
    {p q : V} {s s' : ℝ} (hP : HasDerivAt P p s) (hQ : HasDerivAt Q q s') (hq : q ≠ 0)
    (h0 : P s = Q s') (h : ∀ ε > 0, ∀ᶠ u in 𝓝 s, ∃ t, |t - s'| < ε ∧ Q t = P u) :
    ∃ a : ℝ, p = a • q := by
  obtain ⟨φ, hφ⟩ : ∃ φ : V →L[ℝ] ℝ, φ q = 1 := SeparatingDual.exists_eq_one hq
  set L : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - φ.smulRight q
  refine ⟨φ p, sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))⟩
  set C := 2 * (‖L‖ + 1) * (|φ p| + 1)
  set η' := min (η / C) (1 / (2 * (‖φ‖ + 1)))
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hQ.isLittleO.def hη')
  have key : ∀ᶠ u in 𝓝[≠] s, ‖L (slope P s u)‖ ≤ 2 * ‖L‖ * η' * |φ (slope P s u)| := by
    filter_upwards [nhdsWithin_le_nhds (h ε hε)] with u hu
    obtain ⟨t, ht, e⟩ := hu
    have hb := hball t (by simpa [Real.dist_eq] using ht)
    rw [Real.norm_eq_abs] at hb
    set w := Q t - Q s'
    have hφw : |t - s'| ≤ 2 * |φ w| := by
      have h1 := φ.le_opNorm (w - (t - s') • q)
      rw [map_sub, map_smul, hφ, smul_eq_mul, mul_one, Real.norm_eq_abs] at h1
      have h2 : ‖φ‖ * ‖w - (t - s') • q‖ ≤ |t - s'| / 2 := by
        refine (mul_le_mul_of_nonneg_left hb (norm_nonneg φ)).trans ?_
        have h3 : ‖φ‖ * η' ≤ 1 / 2 := by
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg φ)).trans ?_
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [norm_nonneg φ]
        nlinarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg (t - s'))]
      have h4 := abs_sub_abs_le_abs_sub (t - s') (φ w)
      rw [abs_sub_comm (t - s') (φ w)] at h4
      linarith
    have hLw : ‖L w‖ ≤ 2 * ‖L‖ * η' * |φ w| := by
      have e' : L w = L (w - (t - s') • q) := by simp [L, hφ]; module
      rw [e']
      refine (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg L)).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left hφw (mul_nonneg (norm_nonneg L) hη'.le)]
    have hsl : slope P s u = (u - s)⁻¹ • w := by rw [slope_def_module, h0, ← e]
    rw [hsl, map_smul, map_smul, norm_smul, smul_eq_mul, abs_mul, ← Real.norm_eq_abs (u - s)⁻¹]
    nlinarith [mul_le_mul_of_nonneg_left hLw (norm_nonneg (u - s)⁻¹)]
  have hlim := le_of_tendsto_of_tendsto
    ((L.continuous.tendsto p).comp (hasDerivAt_iff_tendsto_slope.1 hP)).norm
    (((φ.continuous.tendsto p).comp (hasDerivAt_iff_tendsto_slope.1 hP)).abs.const_mul
      (2 * ‖L‖ * η')) key
  have hC : 0 < C := by positivity
  have h5 : η' * C ≤ η := (le_div_iff₀ hC).1 (min_le_left _ _)
  simp only [L, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply] at hlim ⊢
  simp only [C] at h5
  nlinarith [mul_nonneg hη'.le (norm_nonneg L), mul_nonneg hη'.le (abs_nonneg (φ p)),
    norm_nonneg (p - φ p • q)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m n' m' : ℕ}

/-- A multiple of the velocity passes the same gate. -/
lemma Slab.Passes.smul {D : Slab F} {j : Fin D.numGates} {e : (ℝ × ℂ) × (ℝ × ℂ)} {v : ℝ × ℂ}
    (h : D.Passes j e v) {a : ℝ} (ha : a ≠ 0) : D.Passes j e (a • v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, mul_ne_zero ha h2, ?_⟩
  have : residual (a • v).1 (a • v).2 e.2 = residual v.1 v.2 e.2 := by
    simp only [residual, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul]
    congr 2
    field_simp
  rwa [this]

/-- A multiple of the velocity gives the same slid coordinates. -/
lemma Slab.slidCoords_smul (D : Slab F) (l : ℝ) (j : Fin D.numGates) (e : (ℝ × ℂ) × (ℝ × ℂ))
    {v : ℝ × ℂ} (hv : v.1 ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    D.slidCoords l j e (a • v) = D.slidCoords l j e v := by
  simp only [Slab.slidCoords, slideVector, slideVelocity, residual, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  congr 1
  refine Prod.ext rfl ?_
  simp only
  congr 1
  · simp only [smul_add, smul_smul]
    congr 2 <;> field_simp
  · congr 1
    rw [smul_smul]
    congr 2
    field_simp

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The framed points of the strands of a tangle are those of the tangle. -/
lemma Tangle.mem_support_iff_strands (T : Tangle F) {x : FramedPoint F} :
    x ∈ T.support ↔ ∃ c, ∃ s ∈ times c, T.strands c s = x := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 h
      exact ⟨.inl i, t, trivial, e⟩
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
      exact ⟨.inr i, t, ht, e⟩
  · rintro ⟨i | i, t, ht, e⟩
    · exact .inl (mem_iUnion.2 ⟨i, t, e⟩)
    · exact .inr (mem_iUnion.2 ⟨i, t, ht, e⟩)

variable {γ : Strands F n m} {δ : Strands F n' m'} [T2Space F]

/-- Where the points of a tangle lie among those of another one, its velocity is a non-zero
multiple of the other's. -/
lemma exists_coordVelocity_eq_smul (hT : IsTangle γ) (hT' : IsTangle δ) (b : LevelBand F)
    {c : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ times c) {d : Fin n' ⊕ Fin m'} {s' : ℝ}
    (hs' : s' ∈ times d) (hr : (γ c s).proj.1 ∈ b.range) (he : δ d s' = γ c s)
    (hsub : ∀ᶠ u in 𝓝 s, ∃ d', ∃ t ∈ times d', δ d' t = γ c u) :
    ∃ a : ℝ, a ≠ 0 ∧ coordVelocity b (γ c) s = a • coordVelocity b (δ d) s' := by
  have hi := hT.mem_innerTimes hs (b.isInteriorPoint hr)
  have hr' : (δ d s').proj.1 ∈ b.range := he.symm ▸ hr
  have hi' := hT'.mem_innerTimes hs' (b.isInteriorPoint hr')
  have hP : HasDerivAt (fun u => (b.coords (γ c u)).1) (coordVelocity b (γ c) s) s :=
    ((b.contDiffAt_coords_comp (hT.contMDiffAt hi) hr).fst.differentiableAt (by simp)).hasDerivAt
  have hQ : HasDerivAt (fun u => (b.coords (δ d u)).1) (coordVelocity b (δ d) s') s' :=
    ((b.contDiffAt_coords_comp (hT'.contMDiffAt hi') hr').fst.differentiableAt
      (by simp)).hasDerivAt
  have hne : coordVelocity b (γ c) s ≠ 0 :=
    (((b.linearIndependent_curve_iff (hT.contMDiffAt hi) hr).2 (hT.independent hi)).ne_zero 0 :)
  have hne' : coordVelocity b (δ d) s' ≠ 0 :=
    (((b.linearIndependent_curve_iff (hT'.contMDiffAt hi') hr').2
      (hT'.independent hi')).ne_zero 0 :)
  obtain ⟨a, ha⟩ := exists_eq_smul_velocity hP hQ hne'
    (congrArg (fun x => (b.coords x).1) he.symm) fun ε hε => by
      have hα : Tendsto (fun u => (γ c u).proj) (𝓝 s) (𝓝 (δ d s').proj) :=
        (congrArg (·.proj) he) ▸ (contMDiffAt_proj_comp (hT.contMDiffAt hi)).continuousAt
      filter_upwards [hsub, hα.eventually (hT'.eventually_exists_near hs' hε)]
        with u ⟨d', t, ht, e⟩ hu
      obtain ⟨t', -, hlt, hst⟩ := hu d' t ht (congrArg (·.proj) e)
      exact ⟨t', hlt, by rw [hT'.eq_of_sameTime hst, e]⟩
  exact ⟨a, fun h => hne (by rw [ha, h, zero_smul]), ha⟩

/-- Over an open set in which the points of one tangle lie among those of a second one, each
point is one of the second, with a parallel velocity. -/
lemma exists_shared_point (hT : IsTangle δ) (hT' : IsTangle γ) {O : Set F} (hO : IsOpen O)
    (hsub : ∀ d, ∀ t ∈ times d, (δ d t).proj.1 ∈ O → ∃ c, ∃ s ∈ times c, γ c s = δ d t)
    (b : LevelBand F) {d : Fin n' ⊕ Fin m'} {t : ℝ} (ht : t ∈ times d)
    (htO : (δ d t).proj.1 ∈ O) (hr : (δ d t).proj.1 ∈ b.range) :
    ∃ c, ∃ s ∈ times c, γ c s = δ d t ∧
      ∃ a : ℝ, a ≠ 0 ∧ coordVelocity b (δ d) t = a • coordVelocity b (γ c) s := by
  obtain ⟨c, s, hs, e⟩ := hsub d t ht htO
  refine ⟨c, s, hs, e, exists_coordVelocity_eq_smul hT hT' b ht hs hr e ?_⟩
  have hi := hT.mem_innerTimes ht (b.isInteriorPoint hr)
  have hc : ContinuousAt (fun u => (δ d u).proj.1) t :=
    continuous_fst.continuousAt.comp (contMDiffAt_proj_comp (hT.contMDiffAt hi)).continuousAt
  filter_upwards [hc.eventually_mem (hO.mem_nhds htO), (isOpen_innerTimes d).mem_nhds hi]
    with u hu hui
  exact hsub d u (innerTimes_subset_times d hui) hu

/-- A slab good for a tangle is good for a tangle whose points over the slab are among those of
the first. -/
theorem Slab.IsGood.of_shared {D : Slab F} (h : D.IsGood γ) (hT : IsTangle γ) (hT' : IsTangle δ)
    {O : Set F} (hO : IsOpen O) (hDO : D.region ⊆ O)
    (hsub : ∀ d, ∀ t ∈ times d, (δ d t).proj.1 ∈ O → ∃ c, ∃ s ∈ times c, γ c s = δ d t) :
    D.IsGood δ where
  covered d t ht hm := by
    obtain ⟨c, s, hs, e, a, ha, hv⟩ := exists_shared_point hT' hT hO hsub D.band ht (hDO hm)
      (D.band.strip_subset_range _ _ hm)
    obtain ⟨j, hj⟩ := h.covered c s hs (e.symm ▸ hm)
    exact ⟨j, by rw [hv, ← e]; exact hj.smul ha⟩
  separated d d' t ht t' ht' j hm hm' hj hj' hlev := by
    obtain ⟨c, s, hs, e⟩ := hsub d t ht (hDO hm)
    obtain ⟨c', s', hs', e'⟩ := hsub d' t' ht' (hDO hm')
    rw [← e] at hm hj hlev
    rw [← e'] at hm' hj' hlev
    exact hT'.sameTime_of_proj_eq ht ht' (congrArg (·.proj)
      ((e.symm.trans (hT.eq_of_sameTime (h.separated c c' s hs s' hs' j hm hm' hj hj' hlev)).symm)
        |>.trans e'))

/-- Shared points over slabs are slid alike. -/
theorem slideStrands_eq_of_shared {κ : Type*} {D : κ → Slab F}
    (hD : Pairwise (Disjoint on fun k => (D k).region)) (hgood : ∀ k, (D k).IsGood γ)
    (hT : IsTangle γ) (hT' : IsTangle δ) {O : Set F} (hO : IsOpen O)
    (hDO : ∀ k, (D k).region ⊆ O)
    (hsub : ∀ d, ∀ t ∈ times d, (δ d t).proj.1 ∈ O → ∃ c, ∃ s ∈ times c, γ c s = δ d t)
    (l : κ → ℝ) {d : Fin n' ⊕ Fin m'} {t : ℝ} (ht : t ∈ times d) {k : κ}
    (hk : (δ d t).proj.1 ∈ (D k).region) :
    ∃ c, ∃ s ∈ times c, slideStrands D l γ c s = slideStrands D l δ d t := by
  obtain ⟨c, s, hs, e, a, ha, hv⟩ := exists_shared_point hT' hT hO hsub (D k).band ht
    (hDO k hk) ((D k).band.strip_subset_range _ _ hk)
  refine ⟨c, s, hs, ?_⟩
  rw [← e] at hk
  obtain ⟨j, hj⟩ := (hgood k).covered c s hs hk
  show slideStrand D l (γ c) s = slideStrand D l (δ d) t
  rw [slideStrand_of_mem hD hk hj.1, slideStrand_of_mem hD (e ▸ hk) (e ▸ hj.1), Slab.slidBy,
    Slab.slidBy, ← e, hv, (D k).slidCoords_smul _ _ _ hj.2.1 ha]

end Canon.Skein

end
