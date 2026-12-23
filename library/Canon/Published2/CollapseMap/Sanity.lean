/-
Tests for the collapse map of a framed submanifold and for the map dual to a hypersurface.
-/
import Canon.Published2.CollapseMap
import Canon.Topology.CircleMapDegree.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Tests for collapse maps

For the collapse map of a framed submanifold: its values, the submanifold as the preimage of the
origin, continuity, and a framed point of a sphere.  For the dual of a hypersurface: its values,
the library's condition `ContinuousMap.Bicollar.IsCollapse`, continuity and where it fails, the
opposite side, the relation to the collapse map, and the degree along a loop that crosses the
hypersurface once, with a curve on a torus.
-/

namespace Published2.CollapseMap.Sanity

open Set Topology Real

noncomputable section

/-! ### Framed submanifolds -/

section Framed

variable {V E M : Type*} {φ : V × E → M}

/-- Value. A point of the product neighbourhood goes to its second coordinate. -/
theorem framed_apply (hφ : φ.Injective) (p : V) (v : E) : framed φ (φ (p, v)) = v :=
  hφ.extend_apply _ _ (p, v)

/-- Value. A point outside the product neighbourhood goes to infinity. -/
theorem framed_of_notMem {y : M} (hy : y ∉ range φ) : framed φ y = OnePoint.infty :=
  Function.extend_apply' _ _ _ hy

/-- Property. The submanifold is the preimage of the origin. -/
theorem framed_preimage_zero [Zero E] (hφ : φ.Injective) :
    framed φ ⁻¹' {((0 : E) : OnePoint E)} = range fun p => φ (p, 0) := by
  ext y
  simp only [mem_preimage, mem_singleton_iff, mem_range]
  by_cases hy : y ∈ range φ
  · obtain ⟨⟨p, v⟩, rfl⟩ := hy
    rw [framed_apply hφ, OnePoint.coe_eq_coe]
    constructor
    · rintro rfl
      exact ⟨p, rfl⟩
    · rintro ⟨q, hq⟩
      exact (congrArg Prod.snd (hφ hq)).symm
  · rw [framed_of_notMem hy]
    refine ⟨fun h => absurd h.symm (OnePoint.coe_ne_infty 0), ?_⟩
    rintro ⟨q, rfl⟩
    exact absurd (mem_range_self _) hy

/-- Property. The collapse map of a compact submanifold of a Hausdorff space is continuous. -/
theorem continuous_framed [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace M]
    [CompactSpace V] [T2Space M] (hφ : IsOpenEmbedding φ) : Continuous (framed φ) := by
  have hpre : ∀ s : Set (OnePoint E), OnePoint.infty ∉ s →
      framed φ ⁻¹' s = φ '' (univ ×ˢ ((↑) ⁻¹' s)) := by
    intro s hs
    ext y
    by_cases hy : y ∈ range φ
    · obtain ⟨⟨p, v⟩, rfl⟩ := hy
      simp [framed_apply hφ.injective, hφ.injective.mem_set_image]
    · refine iff_of_false (fun h => hs ?_) (fun h => hy (image_subset_range _ _ h))
      rwa [mem_preimage, framed_of_notMem hy] at h
  rw [continuous_def]
  intro s hs
  by_cases h : OnePoint.infty ∈ s
  · rw [← isClosed_compl_iff, ← preimage_compl, hpre _ (by simpa using h), preimage_compl]
    exact ((isCompact_univ.prod ((OnePoint.isOpen_def.1 hs).1 h)).image hφ.continuous).isClosed
  · rw [hpre s h]
    exact hφ.isOpenMap _ (isOpen_univ.prod (OnePoint.isOpen_def.1 hs).2)

/-- Example. A framed point of the sphere `ℝⁿ ∪ {∞}`, the origin with the coordinates of `ℝⁿ`:
its collapse map is the identity. -/
theorem framed_point (E : Type*) : framed (fun p : Unit × E => (p.2 : OnePoint E)) = id := by
  have hφ : Function.Injective fun p : Unit × E => (p.2 : OnePoint E) := fun p q h =>
    Prod.ext rfl (OnePoint.coe_injective h)
  funext y
  induction y using OnePoint.rec with
  | infty => exact framed_of_notMem (by rintro ⟨p, hp⟩; exact OnePoint.coe_ne_infty _ hp)
  | coe v => exact framed_apply hφ () v

end Framed

/-! ### The dual of a hypersurface -/

section Dual

variable {F M : Type*} [TopologicalSpace F] [TopologicalSpace M] {f : C(F, M)} (B : f.Bicollar)

/-- Half a turn of the circle is a change of sign. -/
theorem exp_mul_add_one (t : ℝ) : Circle.exp (π * (t + 1)) = -Circle.exp (π * t) := by
  have h : Circle.exp π = -1 := Circle.ext (by simp)
  rw [mul_add, mul_one, Circle.exp_add, h, mul_neg_one]

/-- Value. The dual map on the whole collar. -/
theorem dual_collar (x : F) (t : ℝ) :
    dual B (B.toFun (x, t)) = Circle.exp (π * (max (-1) (min t 1) + 1)) :=
  (B.isOpenEmbedding.injective.extend_apply _ _ (x, t)).trans (exp_mul_add_one _).symm

/-- Value. Across the band the map winds once around the circle: the argument of its value rises
from `0` to `2π`. -/
theorem dual_band (x : F) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    dual B (B.toFun (x, t)) = Circle.exp (π * (t + 1)) := by
  rw [dual_collar, min_eq_left ht.2, max_eq_right ht.1]

/-- Value. Every point outside the open band goes to `1`. -/
theorem dual_of_notMem {y : M} (hy : y ∉ B.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1)) : dual B y = 1 := by
  by_cases hr : y ∈ range B.toFun
  · obtain ⟨⟨x, t⟩, rfl⟩ := hr
    rw [dual_collar]
    have ht : t ∉ Ioo (-1 : ℝ) 1 := fun ht => hy ⟨_, ⟨mem_univ x, ht⟩, rfl⟩
    rcases le_or_gt t (-1) with h | h
    · rw [min_eq_left (h.trans (by norm_num)), max_eq_left h]
      simp
    · have h1 : 1 ≤ t := not_lt.1 fun h1 => ht ⟨h, h1⟩
      rw [min_eq_right h1, max_eq_right (by norm_num), Circle.exp_eq_one]
      exact ⟨1, by push_cast; ring⟩
  · exact Function.extend_apply' _ _ _ hr

/-- Property. The points with value `1` are exactly those outside the open band. -/
theorem dual_eq_one_iff {y : M} :
    dual B y = 1 ↔ y ∉ B.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
  refine ⟨?_, dual_of_notMem B⟩
  rintro h ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
  rw [dual_band B x ⟨ht.1.le, ht.2.le⟩, Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  have h1 : t + 1 = n * 2 := mul_left_cancel₀ pi_ne_zero (hn.trans (by ring))
  have h2 : (0 : ℝ) < n := by linarith [ht.1]
  have h3 : (n : ℝ) < 1 := by linarith [ht.2]
  have h4 : 0 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

/-- Property. The hypersurface is the preimage of the point `-1`. -/
theorem dual_preimage_neg_one : dual B ⁻¹' {-1} = range f := by
  have hpi : Circle.exp π = -1 := Circle.ext (by simp)
  ext y
  rw [mem_preimage, mem_singleton_iff]
  constructor
  · intro h
    have hy : y ∈ B.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
      by_contra hy
      rw [dual_of_notMem B hy] at h
      exact Circle.neg_ne_self 1 h.symm
    obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    rw [dual_band B x ⟨ht.1.le, ht.2.le⟩, ← hpi] at h
    have h0 : π * (t + 1) = π := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
      ⟨mul_nonneg pi_pos.le (by linarith [ht.1]), by nlinarith [pi_pos, ht.2]⟩
      ⟨pi_pos.le, by linarith [pi_pos]⟩ h
    have ht0 : t = 0 := by
      have := mul_left_cancel₀ pi_ne_zero (h0.trans (mul_one π).symm)
      linarith
    exact ⟨x, by rw [ht0, B.zero]⟩
  · rintro ⟨x, rfl⟩
    rw [← B.zero, dual_band B x (by norm_num), zero_add, mul_one, hpi]

/-- Example. For the origin of the real line, with any bicollar, the dual map has the value `-1` at
the origin. -/
theorem dual_origin (B : (ContinuousMap.const Unit (0 : ℝ)).Bicollar) : dual B 0 = -1 :=
  (dual_preimage_neg_one B).ge ⟨(), rfl⟩

/-- Link. A continuous map is a collapse map of the bicollar, in the sense of the library, if and
only if it is the dual map.  So there is at most one collapse map. -/
theorem isCollapse_iff (u : C(M, Circle)) : B.IsCollapse u ↔ ⇑u = dual B := by
  constructor
  · rintro ⟨h1, h2⟩
    funext y
    by_cases hy : y ∈ B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1)
    · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      rw [h1 x t ht, dual_band B x ht]
    · rw [h2 y hy, dual_of_notMem B fun h => hy (image_mono (prod_mono_right Ioo_subset_Icc_self) h)]
  · intro h
    rw [ContinuousMap.Bicollar.IsCollapse, h]
    exact ⟨fun x t ht => dual_band B x ht, fun y hy => dual_of_notMem B fun h =>
      hy (image_mono (prod_mono_right Ioo_subset_Icc_self) h)⟩

/-- Property. The dual map is continuous if the closed band is a closed set. -/
theorem continuous_dual (hB : IsClosed (B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))) :
    Continuous (dual B) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range B.toFun
  · obtain ⟨p, rfl⟩ := hy
    rw [← B.isOpenEmbedding.continuousAt_iff]
    have h : dual B ∘ B.toFun = fun p => Circle.exp (π * (max (-1) (min p.2 1) + 1)) :=
      funext fun p => dual_collar B p.1 p.2
    rw [h]
    fun_prop
  · have hy' : (B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ ∈ 𝓝 y :=
      hB.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)
    refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
    filter_upwards [hy'] with z hz
    exact (dual_of_notMem B fun h => hz (image_mono (prod_mono_right Ioo_subset_Icc_self) h)).symm

/-- Property. The dual map of a compact hypersurface in a Hausdorff space is continuous. -/
theorem continuous_dual_of_compact [CompactSpace F] [T2Space M] : Continuous (dual B) :=
  continuous_dual B
    ((isCompact_univ.prod isCompact_Icc).image B.toFun.continuous).isClosed

/-- The bicollar with its two sides exchanged. -/
def reverse : f.Bicollar where
  toFun := B.toFun.comp ⟨fun p => (p.1, -p.2), by fun_prop⟩
  isOpenEmbedding := B.isOpenEmbedding.comp
    ((Homeomorph.refl F).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  zero x := by simp [B.zero]

/-- Property. Exchanging the two sides of the hypersurface inverts the dual map. -/
theorem dual_reverse (y : M) : dual (reverse B) y = (dual B y)⁻¹ := by
  by_cases hy : y ∈ B.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    have h1 : B.toFun (x, t) = (reverse B).toFun (x, -t) := by simp [reverse]
    rw [dual_band B x ⟨ht.1.le, ht.2.le⟩, h1,
      dual_band (reverse B) x ⟨by linarith [ht.2], by linarith [ht.1]⟩, ← Circle.exp_neg,
      Circle.exp_eq_exp]
    exact ⟨1, by push_cast; ring⟩
  · rw [dual_of_notMem B hy, inv_one]
    refine dual_of_notMem _ fun h => hy ?_
    obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := h
    exact ⟨(x, -t), ⟨mem_univ x, by constructor <;> linarith [ht.1, ht.2]⟩, rfl⟩

/-- Link. The dual map is the collapse map of the open band, whose second coordinate is stretched to
the whole line, followed by the map from `ℝ ∪ {∞}` to the circle that sends `v` to
`exp (i (π + 2 arctan v))` and `∞` to `1`. -/
theorem dual_eq_framed (y : M) :
    dual B y = (framed (fun p : F × ℝ => B.toFun (p.1, 2 / π * arctan p.2)) y).elim 1
      fun v => Circle.exp (π + 2 * arctan v) := by
  have hφ : Function.Injective fun p : F × ℝ => B.toFun (p.1, 2 / π * arctan p.2) := by
    intro p q h
    have h' := B.isOpenEmbedding.injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (arctan_injective (mul_left_cancel₀ (by positivity) h'.2))
  by_cases hy : y ∈ B.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1)
  · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
    have h1 : arctan (tan (π / 2 * t)) = π / 2 * t :=
      arctan_tan (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2])
    have h2 : 2 / π * (π / 2 * t) = t := by field_simp
    have h3 := framed_apply hφ x (tan (π / 2 * t))
    simp only [h1, h2] at h3
    rw [h3, dual_band B x ⟨ht.1.le, ht.2.le⟩]
    simp only [OnePoint.elim_some, h1]
    congr 1
    ring
  · rw [dual_of_notMem B hy, framed_of_notMem, OnePoint.elim_infty]
    rintro ⟨⟨x, v⟩, rfl⟩
    refine hy ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
    have h1 := neg_pi_div_two_lt_arctan v
    have h2 := arctan_lt_pi_div_two v
    constructor
    · rw [div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
      linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
      linarith

/-- Property. Let a loop cross the band once, from the side `-1` to the side `1`, while its angle
runs from `a` to `b`, and stay outside the open band for the rest of the turn.  Then the dual map
turns once along the loop.  So the map is dual to the hypersurface: it counts crossings. -/
theorem mapDegree_crossing (hB : Continuous (dual B)) (γ : C(Circle, M)) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ a + 2 * π) {x : ℝ → F} {t : ℝ → ℝ} (ht : ContinuousOn t (Icc a b))
    (hta : t a = -1) (htb : t b = 1) (hin : ∀ s ∈ Icc a b, t s ∈ Icc (-1 : ℝ) 1 ∧
      γ (Circle.exp s) = B.toFun (x s, t s))
    (hout : ∀ s ∈ Icc b (a + 2 * π), γ (Circle.exp s) ∉ B.toFun '' (univ ×ˢ Ioo (-1 : ℝ) 1)) :
    Circle.mapDegree ((⟨dual B, hB⟩ : C(M, Circle)).comp γ) = 1 := by
  obtain ⟨G, hGexp⟩ := Circle.exists_lift ((⟨dual B, hB⟩ : C(M, Circle)).comp γ)
  have hGexp' : ∀ s, Circle.exp (G s) = dual B (γ (Circle.exp s)) := hGexp
  -- the change of the lift across the band
  have h1 : G b = G a + 2 * π := by
    have key := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (s := Icc a b) isPreconnected_Icc
      (g₁ := G) (g₂ := fun s => π * (t s + 1) + G a) G.continuous.continuousOn (by fun_prop)
      (fun s hs => ?_) (left_mem_Icc.2 hab) (by simp [hta])
    · refine (key (right_mem_Icc.2 hab)).trans ?_
      simp only [htb]
      ring
    · have h0 : Circle.exp (G a) = 1 := by
        rw [hGexp', (hin a (left_mem_Icc.2 hab)).2, hta, dual_band B _ (by norm_num)]
        simp
      simp only [Function.comp_apply]
      rw [hGexp', (hin s hs).2, dual_band B _ (hin s hs).1, Circle.exp_add, h0, mul_one]
  -- the lift is constant outside the band
  have h2 : G (a + 2 * π) = G b := by
    have key := Circle.isCoveringMap_exp.eqOn_of_comp_eqOn (s := Icc b (a + 2 * π))
      isPreconnected_Icc (g₁ := G) (g₂ := fun _ => G b) G.continuous.continuousOn continuousOn_const
      (fun s hs => ?_) (left_mem_Icc.2 hb) rfl
    · exact key (right_mem_Icc.2 hb)
    · simp only [Function.comp_apply]
      rw [hGexp', hGexp', dual_of_notMem B (hout s hs), dual_of_notMem B (hout b ⟨le_rfl, hb⟩)]
  exact Circle.mapDegree_eq_of_lift G.continuous hGexp (t := a) (by rw [h2, h1]; push_cast; ring)

end Dual

/-! ### A curve on the torus -/

/-- The curve `{-1} × S¹` on the torus. -/
def torusCurve : C(Circle, Circle × Circle) where
  toFun z := (-1, z)

/-- The line, wrapped once around the circle: it misses the point `1`, and the origin goes to
`-1`. -/
theorem isOpenEmbedding_wrap : IsOpenEmbedding fun t : ℝ => Circle.exp (π + 2 * arctan t) := by
  have h1 : IsOpenEmbedding arctan := by
    refine ⟨arctan_strictMono.isEmbedding_of_ordConnected ?_, ?_⟩
    · rw [range_arctan]
      exact ordConnected_Ioo
    · rw [range_arctan]
      exact isOpen_Ioo
  have h2 : IsOpenEmbedding fun s : ℝ => π + 2 * s :=
    ((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addLeft π)).isOpenEmbedding
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective ?_ fun s t h => ?_
  · exact isLocalHomeomorph_circleExp.comp (h2.comp h1).isLocalHomeomorph
  · have h3 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
      ⟨by linarith [neg_pi_div_two_lt_arctan s], by linarith [arctan_lt_pi_div_two s]⟩
      ⟨by linarith [neg_pi_div_two_lt_arctan t], by linarith [arctan_lt_pi_div_two t]⟩ h
    exact arctan_injective (by linarith)

/-- A bicollar of this curve, which runs around the torus. -/
def torusCollar : torusCurve.Bicollar where
  toFun := ⟨fun p => (Circle.exp (π + 2 * arctan p.2), p.1), by fun_prop⟩
  isOpenEmbedding := by
    have h := (isOpenEmbedding_wrap.prodMap (IsOpenEmbedding.id (X := Circle))).comp
      (Homeomorph.prodComm Circle ℝ).isOpenEmbedding
    convert h using 1
    funext p
    simp only [Function.comp_apply, Homeomorph.coe_prodComm, Prod.map, Prod.fst_swap, Prod.snd_swap,
      id_eq, ContinuousMap.coe_mk]
  zero z := Prod.ext (Circle.ext (by simp [torusCurve])) rfl

/-- Example. Along the circle `S¹ × {1}` of the torus, which crosses the curve `{-1} × S¹` once, the
dual map of the curve has degree `1`. -/
theorem torus_mapDegree_crossing :
    Circle.mapDegree ((⟨dual torusCollar, continuous_dual_of_compact _⟩ :
      C(Circle × Circle, Circle)).comp ⟨fun w => (w, 1), by fun_prop⟩) = 1 := by
  have hπ := pi_pos
  refine mapDegree_crossing torusCollar _ _ (a := π / 2) (b := 3 * π / 2) (by linarith)
    (by linarith) (x := fun _ => 1) (t := fun s => tan ((s - π) / 2)) ?_ ?_ ?_ ?_ ?_
  · refine continuousOn_tan_Ioo.comp (by fun_prop) fun s hs => ?_
    constructor <;> linarith [hs.1, hs.2]
  · rw [show (π / 2 - π) / 2 = -(π / 4) by ring, tan_neg, tan_pi_div_four]
  · rw [show (3 * π / 2 - π) / 2 = π / 4 by ring, tan_pi_div_four]
  · intro s hs
    have h1 : -(π / 2) < (s - π) / 2 := by linarith [hs.1]
    have h2 : (s - π) / 2 < π / 2 := by linarith [hs.2]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← tan_pi_div_four, ← tan_neg]
      exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨h1, h2⟩ (by linarith [hs.1])
    · rw [← tan_pi_div_four]
      exact strictMonoOn_tan.monotoneOn ⟨h1, h2⟩ ⟨by linarith, by linarith⟩ (by linarith [hs.2])
    · refine Prod.ext ?_ rfl
      simp only [torusCollar, ContinuousMap.coe_mk, arctan_tan h1 h2]
      congr 1
      ring
  · rintro s hs ⟨⟨x, t⟩, ⟨-, ht⟩, h⟩
    have h1 : Circle.exp (π + 2 * arctan t) = Circle.exp s := congrArg Prod.fst h
    have h2 : -(π / 4) < arctan t := by
      rw [← arctan_one, ← arctan_neg]
      exact arctan_strictMono ht.1
    have h3 : arctan t < π / 4 := by
      rw [← arctan_one]
      exact arctan_strictMono ht.2
    have h4 := Circle.exp_injOn_Ioc (a := π / 2) (b := π / 2 + 2 * π) (by simp)
      ⟨by linarith, by linarith⟩ ⟨by linarith [hs.1], hs.2⟩ h1
    linarith [hs.1]

/-- Example. Along the circle `{1} × S¹`, which is parallel to the curve, the dual map has degree
`0`. -/
theorem torus_mapDegree_parallel :
    Circle.mapDegree ((⟨dual torusCollar, continuous_dual_of_compact _⟩ :
      C(Circle × Circle, Circle)).comp ⟨fun w => (1, w), by fun_prop⟩) = 0 := by
  rw [← Circle.mapDegree_const 1]
  congr 1
  ext w : 1
  refine dual_of_notMem _ ?_
  rintro ⟨⟨x, t⟩, -, h⟩
  have h1 : Circle.exp (π + 2 * arctan t) = 1 := congrArg Prod.fst h
  have h2 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
    ⟨by linarith [neg_pi_div_two_lt_arctan t], by linarith [arctan_lt_pi_div_two t]⟩
    ⟨le_rfl, by linarith [pi_pos]⟩ (h1.trans Circle.exp_zero.symm)
  linarith [neg_pi_div_two_lt_arctan t]

/-! ### Where the dual map is not continuous -/

/-- The half-line `{(x, 0) | x > 0}` in the plane, with the parameter `log x`. -/
def halfLine : C(ℝ, ℝ × ℝ) where
  toFun s := (Real.exp s, 0)

/-- A bicollar of the half-line. -/
def halfLineCollar : halfLine.Bicollar where
  toFun := ⟨fun p => (Real.exp p.1, p.2), by fun_prop⟩
  isOpenEmbedding := isOpenEmbedding_exp.prodMap IsOpenEmbedding.id
  zero _ := rfl

/-- Non-example. The half-line has no collapse map: at its end point, which does not belong to it,
the dual map is not continuous. -/
theorem halfLine_not_continuous : ¬ Continuous (dual halfLineCollar) := by
  intro h
  have h1 : dual halfLineCollar (0, 0) = 1 := dual_of_notMem _ (by
    rintro ⟨⟨s, t⟩, -, h⟩
    exact (Real.exp_pos s).ne' (congrArg Prod.fst h))
  have h2 : ∀ s : ℝ, dual halfLineCollar (Real.exp s, 0) = -1 := fun s =>
    (dual_preimage_neg_one halfLineCollar).ge ⟨s, rfl⟩
  have h3 : Filter.Tendsto (fun s : ℝ => dual halfLineCollar (Real.exp s, 0)) Filter.atBot
      (𝓝 (dual halfLineCollar (0, 0))) :=
    (h.tendsto _).comp (tendsto_exp_atBot.prodMk_nhds tendsto_const_nhds)
  simp only [h2, h1] at h3
  exact Circle.neg_ne_self 1 (tendsto_nhds_unique tendsto_const_nhds h3)

end

end Published2.CollapseMap.Sanity
