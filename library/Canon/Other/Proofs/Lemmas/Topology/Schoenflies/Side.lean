import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The two sides of a bicollared sphere

A bicollared sphere in a vector space of dimension at least two is the zero set of a function
which follows the collar and is `±1` off it, and `1` far out.
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon.Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The collar parameter doubled and cut off at `±1`. -/
def ramp (t : ℝ) : ℝ := max (-1) (min 1 (2 * t))

theorem ramp_zero : ramp 0 = 0 := by simp [ramp]

theorem ramp_neg (t : ℝ) : ramp (-t) = -ramp t := by
  simp only [ramp, max_def, min_def]
  split_ifs <;> linarith

theorem abs_ramp_le (t : ℝ) : |ramp t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem ramp_of_lt {t : ℝ} (h : |ramp t| < 1) : |t| < 1 / 2 ∧ ramp t = 2 * t := by
  unfold ramp at *
  rw [abs_lt] at *
  rcases le_or_gt 1 (2 * t) with h' | h'
  · rw [min_eq_left h'] at h
    norm_num at h
  rw [min_eq_right h'.le] at *
  rcases le_or_gt (2 * t) (-1) with h'' | h''
  · rw [max_eq_left h''] at h
    norm_num at h
  exact ⟨⟨by linarith, by linarith⟩, max_eq_right h''.le⟩

theorem ramp_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 2) : ramp t = 2 * t := by
  rw [abs_le] at h
  rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem abs_ramp_eq_one {t : ℝ} (h : 1 / 2 ≤ |t|) : ramp t = 1 ∨ ramp t = -1 := by
  rw [ramp]
  rcases le_abs.1 h with h | h
  · exact Or.inl (by rw [min_eq_left (by linarith), max_eq_right (by norm_num)])
  · exact Or.inr (by rw [min_eq_right (by linarith), max_eq_left (by linarith)])

theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

/-- Cut a real number off into `(-1, 1)`, leaving `[-1/2, 1/2]` alone. -/
def cutOff (t : ℝ) : Ioo (-1 : ℝ) 1 :=
  ⟨max (-(1 / 2)) (min (1 / 2) t),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (min_lt_of_left_lt (by norm_num))⟩

theorem continuous_cutOff : Continuous cutOff :=
  Continuous.subtype_mk (by fun_prop) _

theorem cutOff_apply {t : Ioo (-1 : ℝ) 1} (h : |(t : ℝ)| ≤ 1 / 2) : cutOff t = t :=
  Subtype.ext (by
    rw [abs_le] at h
    simp only [cutOff]
    rw [min_eq_right h.2, max_eq_right h.1])

theorem coe_cutOff {t : ℝ} (h : |t| ≤ 1 / 2) : (cutOff t : ℝ) = t := by
  rw [abs_le] at h
  simp only [cutOff]
  rw [min_eq_right h.2, max_eq_right h.1]

/-- A set is preconnected if it lies next to its frontier inside one preconnected part of it. -/
theorem isPreconnected_of_frontier {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {O N : Set X} (hO : IsOpen O) (hne : O ≠ univ) (hN : IsPreconnected N) (hNO : N ⊆ O)
    (hnear : ∀ x ∈ frontier O, ∃ V ∈ 𝓝 x, V ∩ O ⊆ N) : IsPreconnected O := by
  rintro U V hU hV hcov ⟨a, haO, haU⟩ ⟨b, hbO, hbV⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have side : ∀ U V : Set X, IsOpen U → IsOpen V → O ⊆ U ∪ V → O ∩ (U ∩ V) = ∅ →
      (O ∩ U).Nonempty → (N ∩ U).Nonempty := by
    intro U V hU hV hcov hempty hUne
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.2 ⟨hUne, fun h ↦ hne (eq_univ_of_univ_subset
      (h ▸ inter_subset_left))⟩
    rw [(hO.inter hU).frontier_eq] at hx
    by_cases hxO : x ∈ O
    · have hxV : x ∈ V := (hcov hxO).resolve_left fun hxU ↦ hx.2 ⟨hxO, hxU⟩
      obtain ⟨y, hyV, hyO, hyU⟩ := mem_closure_iff_nhds.1 hx.1 V (hV.mem_nhds hxV)
      exact absurd (hempty.subset ⟨hyO, hyU, hyV⟩) (notMem_empty y)
    · obtain ⟨W, hW, hWN⟩ := hnear x (hO.frontier_eq ▸ ⟨closure_mono inter_subset_left hx.1, hxO⟩)
      obtain ⟨y, hyW, hyO, hyU⟩ := mem_closure_iff_nhds.1 hx.1 W hW
      exact ⟨y, hWN ⟨hyW, hyO⟩, hyU⟩
  obtain ⟨z, hz, hzUV⟩ := hN U V hU hV (hNO.trans hcov) (side U V hU hV hcov hempty ⟨a, haO, haU⟩)
    (side V U hV hU (by rwa [union_comm]) (by rwa [inter_comm V]) ⟨b, hbO, hbV⟩)
  exact notMem_empty z (hempty.subset ⟨hNO hz, hzUV⟩)

/-- The inversion in the unit sphere, `0` going to `0`. -/
def inv₁ (y : E) : E := (‖y‖ ^ 2)⁻¹ • y

theorem norm_inv₁ (y : E) : ‖inv₁ y‖ = ‖y‖⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [inv₁]
  rw [inv₁, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp [norm_ne_zero_iff.2 hy]

theorem inv₁_inv₁ (y : E) : inv₁ (inv₁ y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [inv₁]
  rw [inv₁, norm_inv₁, inv₁, smul_smul]
  have := norm_ne_zero_iff.2 hy
  rw [show ((‖y‖⁻¹) ^ 2)⁻¹ * (‖y‖ ^ 2)⁻¹ = (1 : ℝ) by field_simp, one_smul]

theorem inv₁_eq_zero {y : E} : inv₁ y = 0 ↔ y = 0 := by
  rw [← norm_eq_zero, norm_inv₁, inv_eq_zero, norm_eq_zero]

theorem continuousAt_inv₁ {y : E} (hy : y ≠ 0) : ContinuousAt inv₁ y :=
  ((continuous_norm.pow 2).continuousAt.inv₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))).smul
    continuousAt_id

theorem inv₁_smul {r : ℝ} (hr : 0 < r) (z : E) : inv₁ (r⁻¹ • z) = r • inv₁ z := by
  rw [inv₁, inv₁, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, smul_smul, smul_smul,
    mul_pow, mul_inv, inv_pow, inv_inv]
  congr 1
  field_simp

variable [FiniteDimensional ℝ E]

/-- A function that follows the doubled collar parameter and is `±1` elsewhere. -/
theorem exists_side (hrank : 1 < Module.rank ℝ E)
    {c : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 → E} (hc : IsOpenEmbedding c) :
    ∃ (c' : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 → E) (g : E → ℝ), IsOpenEmbedding c' ∧
      (∀ u, c' (u, ⟨0, by simp⟩) = c (u, ⟨0, by simp⟩)) ∧ Continuous g ∧
      (∀ p, g (c' p) = ramp p.2) ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x, |g x| < 1 → x ∈ range c') ∧ Bornology.IsBounded {x | g x < 1} := by
  obtain ⟨u₀, hu₀⟩ : (sphere (0 : E) 1).Nonempty :=
    (isConnected_sphere hrank 0 zero_le_one).nonempty
  have : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  let p₀ : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 := (⟨u₀, hu₀⟩, ⟨0, by simp⟩)
  have hK : IsCompact {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    ext t
    simp only [mem_image, mem_ofPred_eq, mem_Icc, abs_le]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ hs,
      fun h ↦ ⟨⟨t, by linarith [h.1], by linarith [h.2]⟩, h, rfl⟩⟩
  set C := c '' (univ ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2}) with hC_def
  have hC : IsCompact C := (isCompact_univ.prod hK).image hc.continuous
  let φ : E → Circle := Function.extend c (fun p ↦ Circle.exp (Real.pi * ramp p.2))
    fun _ ↦ Circle.exp Real.pi
  have hφc : ∀ p, φ (c p) = Circle.exp (Real.pi * ramp p.2) := fun p ↦
    hc.injective.extend_apply _ _ p
  have hφC : ∀ x ∉ C, φ x = Circle.exp Real.pi := by
    intro x hx
    by_cases hxr : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := hxr
      have hp : 1 / 2 ≤ |(p.2 : ℝ)| := (not_le.1 fun h ↦ hx ⟨p, ⟨mem_univ _, h⟩, rfl⟩).le
      rcases abs_ramp_eq_one hp with h | h
      · rw [hφc, h, mul_one]
      · rw [hφc, h, mul_neg, mul_one, Circle.exp_eq_exp]
        exact ⟨-1, by push_cast; ring⟩
    · exact Function.extend_apply' _ _ _ hxr
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [← hc.continuousAt_iff, show φ ∘ c = _ from funext hφc]
      exact (Circle.exp.continuous.comp (continuous_const.mul (continuous_ramp.comp
        (continuous_subtype_val.comp continuous_snd)))).continuousAt
    · exact continuousAt_const.congr (eventuallyEq_of_mem
        (hC.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (image_subset_range _ _ h))
        fun z hz ↦ (hφC z hz).symm)
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨φ, hφ⟩ (c p₀) 0 (by simp [hφc, p₀, ramp_zero])
  have hLc : ∀ p, L (c p) = Real.pi * ramp p.2 := by
    have := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := L ∘ c)
      (g₂ := fun p : sphere (0 : E) 1 × Ioo (-1 : ℝ) 1 ↦ Real.pi * ramp p.2)
      (L.continuous.comp hc.continuous) (continuous_const.mul (continuous_ramp.comp
        (continuous_subtype_val.comp continuous_snd)))
      (funext fun p ↦ (congrFun hL (c p)).trans (hφc p)) p₀ (by simp [hL₀, p₀, ramp_zero])
    exact congrFun this
  let g : E → ℝ := fun x ↦ max (-1) (min 1 (L x / Real.pi))
  have hgc : ∀ p, g (c p) = ramp p.2 := fun p ↦ by
    simp only [g, hLc, mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rw [min_eq_right (abs_le.1 (abs_ramp_le _)).2, max_eq_right (abs_le.1 (abs_ramp_le _)).1]
  have hgC : ∀ x ∉ C, g x = 1 ∨ g x = -1 := fun x hx ↦ by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((congrFun hL x).trans (hφC x hx))
    have hdiv : L x / Real.pi = 1 + 2 * k := by
      rw [hk]
      field_simp
    simp only [g, hdiv]
    rcases le_or_gt 0 k with h | h
    · have : (0 : ℝ) ≤ k := by exact_mod_cast h
      exact Or.inl (by rw [min_eq_left (by linarith), max_eq_right (by norm_num)])
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact Or.inr (by rw [min_eq_right (by linarith), max_eq_left (by linarith)])
  have hg : Continuous g := by fun_prop
  have hgabs : ∀ x, |g x| ≤ 1 := fun x ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgr : ∀ x, |g x| < 1 → x ∈ range c := fun x hx ↦ by
    by_contra h
    rcases hgC x fun hC ↦ h (image_subset_range _ _ hC) with h' | h' <;> · rw [h'] at hx; norm_num at hx
  -- far out `g` is constant
  obtain ⟨R, hR₀, hR⟩ := hC.isBounded.subset_closedBall_lt 0 (0 : E)
  have hout : IsPreconnected {x : E | R < ‖x‖} := by
    have : {x : E | R < ‖x‖} = (fun q : ℝ × E ↦ q.1 • q.2) '' (Ioi R ×ˢ sphere 0 1) := by
      ext x
      constructor
      · intro hx
        have hx0 : ‖x‖ ≠ 0 := (hR₀.trans hx).ne'
        exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0])⟩, by
          simp only [smul_smul, mul_inv_cancel₀ hx0, one_smul]⟩
      · rintro ⟨⟨r, v⟩, ⟨hr, hv⟩, rfl⟩
        change R < ‖r • v‖
        rwa [norm_smul, mem_sphere_zero_iff_norm.1 hv, mul_one, Real.norm_eq_abs,
          abs_of_pos (hR₀.trans hr)]
    rw [this]
    exact (isPreconnected_Ioi.prod (isConnected_sphere hrank 0 zero_le_one).isPreconnected).image
      _ (continuous_fst.smul continuous_snd).continuousOn
  have hvals : ∀ x, R < ‖x‖ → g x = 1 ∨ g x = -1 := fun x hx ↦ hgC x fun h ↦
    absurd (mem_closedBall_zero_iff.1 (hR h)) (not_le.2 hx)
  have hconst : (∀ x, R < ‖x‖ → g x = 1) ∨ ∀ x, R < ‖x‖ → g x = -1 := by
    refine or_iff_not_imp_left.2 fun h x hx ↦ ?_
    push Not at h
    obtain ⟨y, hy, hy1⟩ := h
    refine (hvals x hx).resolve_left fun hx1 ↦ ?_
    obtain ⟨z, hz, hz0⟩ := hout.intermediate_value hy hx hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g y) (g x) by
        rw [(hvals y hy).resolve_left hy1, hx1]; constructor <;> norm_num)
    rcases hvals z hz with h | h <;> · rw [hz0] at h; norm_num at h
  rcases hconst with h | h
  · refine ⟨c, g, hc, fun u ↦ rfl, hg, hgc, hgabs, hgr,
      (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    exact le_of_not_gt fun hlt ↦ (ne_of_lt hx) (h x hlt)
  · let negT : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 :=
      (Homeomorph.neg ℝ).subtype fun t ↦ by
        change _ ↔ -t ∈ Ioo (-1 : ℝ) 1
        simp [mem_Ioo, and_comm, neg_lt]
    let flip := (Homeomorph.refl (sphere (0 : E) 1)).prodCongr negT
    refine ⟨c ∘ flip, fun x ↦ -g x, hc.comp flip.isOpenEmbedding, fun u ↦ ?_, hg.neg, fun p ↦ ?_,
      fun x ↦ by rw [abs_neg]; exact hgabs x, fun x hx ↦ ?_,
      (isBounded_closedBall (x := (0 : E)) (r := R)).subset fun x hx ↦ ?_⟩
    · exact congrArg c (Prod.ext rfl (Subtype.ext neg_zero))
    · simp only [Function.comp_apply, hgc]
      change -ramp (-(p.2 : ℝ)) = _
      rw [ramp_neg, neg_neg]
    · rw [abs_neg] at hx
      obtain ⟨p, hp⟩ := hgr x hx
      exact ⟨flip.symm p, by rw [Function.comp_apply, flip.apply_symm_apply, hp]⟩
    · rw [mem_closedBall_zero_iff]
      refine le_of_not_gt fun hlt ↦ (ne_of_lt (show -g x < 1 from hx)) ?_
      rw [h x hlt, neg_neg]

end Canon.Schoenflies
