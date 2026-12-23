/-
Tests for the full twists of a space in a solid cylinder.
-/
import Canon.Geometry.Hyperbolic.ChainLink
import Canon.Lemmas.Links2.CylinderTwist.Basic
import Canon.Published2.CylinderTwist
import Canon.Published2.SolidTorusTwist
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for full twists in a solid cylinder

* Values: the discs of the cylinder are turned, all points off the cylinder are fixed.
* Example: in `ℂ × ℝ` a vertical strand becomes a helix; its two halves of a turn lie opposite to
  each other.
* Properties: the twists in one cylinder add up; they keep the exteriors of tubular neighbourhoods
  of the circle along which the space is twisted; one full twist of `ℂ × ℝ` does not extend over the
  wall.
* In the 3-sphere the twist is the twisting operation that the library has for chain links.
* In the open solid torus, cut along a meridian disc, it is the twist of the solid torus.
-/

namespace Published2.CylinderTwist.Sanity

open Metric Set Topology
open scoped Manifold ContDiff

/-- The smooth transition of Mathlib is a profile. -/
theorem isProfile_smoothTransition : IsProfile Real.smoothTransition :=
  ⟨Real.smoothTransition.contDiff, fun _ => Real.smoothTransition.zero_of_nonpos,
    fun _ => Real.smoothTransition.one_of_one_le⟩

/-- The identity is no profile: the turning would go on above the top of the cylinder. -/
theorem not_isProfile_id : ¬ IsProfile id := fun h => by
  simpa using h.2.2 2 one_le_two

variable {X : Type*} [TopologicalSpace X] {c : ℂ × ℝ → X} (hc : IsOpenEmbedding c) {φ : ℝ → ℝ}

/-- The map of the space turns a point of the open cylinder about the axis. -/
theorem twistMap_apply_mk (k : ℤ) {x : ℂ} (hx : ‖x‖ < 1) (t : ℝ) :
    twistMap hc φ k (c (x, t)) = c (Complex.exp (2 * Real.pi * k * φ t * Complex.I) * x, t) := by
  rw [twistMap_apply hc (p := (x, t)) hx, turn]
  congr 2
  rw [Circle.coe_exp]
  push_cast
  ring_nf

variable [T2Space X] (hφ : IsProfile φ) (k : ℤ)

/-- Value. A point of the open cylinder is turned about the axis. -/
theorem twist_apply_mk {x : ℂ} (hx : ‖x‖ < 1) (t : ℝ) {y : ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ}
    (hy : c (x, t) = y) :
    (twist hc hφ k y : X) = c (Complex.exp (2 * Real.pi * k * φ t * Complex.I) * x, t) :=
  (congrArg (twistMap hc φ k) hy.symm).trans (twistMap_apply_mk hc k hx t)

/-- Value. All other points are fixed. -/
theorem twist_eq_self_of_forall {y : ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ}
    (hy : ∀ x t, ‖x‖ < 1 → c (x, t) ≠ y) : twist hc hφ k y = y :=
  Subtype.ext <| twistMap_of_notMem hc fun ⟨p, hp, h⟩ =>
    hy p.1 p.2 (mem_ball_zero_iff.1 hp.1) h

/-- Only points between the bottom and the top are moved. -/
theorem twist_eq_self_of_le {x : ℂ} {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t)
    {y : ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ} (hy : c (x, t) = y) : twist hc hφ k y = y :=
  Subtype.ext <| twistMap_eq_self hc hφ fun ⟨p, hp, h⟩ => by
    obtain rfl := hc.injective (h.trans hy.symm)
    rcases ht with ht | ht
    exacts [hp.2.1.not_ge ht, hp.2.2.not_ge ht]

/-- Example. In `ℂ × ℝ` one full twist takes the point of the vertical strand through `1/2` at the
height where the profile is one half to the opposite point `-1/2`. -/
theorem twist_id_half {t : ℝ} (ht : φ t = 1 / 2) {y : ↥(id '' (sphere (0 : ℂ) 1 ×ˢ Icc 0 1))ᶜ}
    (hy : ((1 / 2 : ℂ), t) = y) :
    (twist (c := id) .id hφ 1 y : ℂ × ℝ) = (-(1 / 2 : ℂ), t) := by
  refine (twist_apply_mk .id hφ 1 (by norm_num) t hy).trans (Prod.ext ?_ rfl)
  have h : 2 * Real.pi * ((1 : ℤ) : ℂ) * ((φ t : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    rw [ht]
    push_cast
    ring
  change Complex.exp _ * (1 / 2) = _
  rw [h, Complex.exp_pi_mul_I, neg_one_mul]

/-- Twists in one cylinder with one profile add up. -/
theorem twist_add (l : ℤ) : twist hc hφ (k + l) = (twist hc hφ l).trans (twist hc hφ k) :=
  Homeomorph.ext fun y => Subtype.ext (twistMap_twistMap hc (y : X)).symm

/-- No full twist is the identity. -/
theorem twist_zero : twist hc hφ 0 = .refl _ :=
  Homeomorph.ext fun y => Subtype.ext (twistMap_zero hc (y : X))

/-- **A twist describes a homeomorphism of exteriors.**  It keeps every part of the cylinder that is
described by the distance from the axis and the height, such as a tubular neighbourhood of the
circle `c (∂D × {0})` that contains the wall, and so also the exterior of this neighbourhood. -/
theorem twist_mem_tube_iff (S : Set (ℝ × ℝ)) (y : ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ) :
    (twist hc hφ k y : X) ∈ c '' {p | (‖p.1‖, p.2) ∈ S} ↔
      (y : X) ∈ c '' {p | (‖p.1‖, p.2) ∈ S} := by
  obtain ⟨y, hy⟩ := y
  change twistMap hc φ k y ∈ _ ↔ _
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
    rw [twistMap_apply hc (mem_ball_zero_iff.1 hp), hc.injective.mem_set_image,
      hc.injective.mem_set_image, mem_setOf_eq, norm_fst_turn]
    rfl
  · rw [twistMap_of_notMem hc h]

/-- One full twist of `ℂ × ℝ` does not extend continuously over the wall: one half of a full turn
before the wall is none behind it. -/
theorem not_exists_continuous_extension :
    ¬ ∃ f : C(ℂ × ℝ, ℂ × ℝ), ∀ y : ↥(id '' (sphere (0 : ℂ) 1 ×ˢ Icc 0 1))ᶜ,
      f y = twist (c := id) .id hφ 1 y := by
  rintro ⟨f, hf⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hφ.1.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (φ 0) (φ 1) by
      rw [hφ.2.1 0 le_rfl, hφ.2.2 1 le_rfl]
      norm_num)
  have hn {r : ℝ} (hr : |r| ≠ 1) :
      ((r : ℂ), t) ∈ (id '' (sphere (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1))ᶜ := by
    rw [image_id]
    exact fun h => hr ((Complex.norm_real r).symm.trans (mem_sphere_zero_iff_norm.1 h.1))
  have hs (s : Set ℝ) : Filter.Tendsto (fun r : ℝ => f ((r : ℂ), t)) (𝓝[s] 1) (𝓝 (f (1, t))) :=
    (f.continuous.tendsto _).comp (((Complex.continuous_ofReal.tendsto' 1 1
      Complex.ofReal_one).prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
  have h1 : f (1, t) = (1, t) := tendsto_nhds_unique (hs (Ioi 1))
    ((((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).prodMk_nhds
      tendsto_const_nhds).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 1 < |r| := hr.trans_le (le_abs_self r)
        refine .trans ?_ (hf ⟨_, hn hr'.ne'⟩).symm
        refine (congrArg Subtype.val (twist_eq_self_of_forall .id hφ 1
          (y := ⟨((r : ℂ), t), hn hr'.ne'⟩) fun x s hx h => ?_)).symm
        have hx' := congrArg (fun p : ℂ × ℝ => ‖p.1‖) h
        simp only [id, Complex.norm_real, Real.norm_eq_abs] at hx'
        exact (hx.trans hr').ne hx'))
  have h2 : f (1, t) = (-1, t) := tendsto_nhds_unique (hs (Iio 1))
    ((((Complex.continuous_ofReal.neg.tendsto' 1 (-1) (by simp)).prodMk_nhds
      tendsto_const_nhds).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_self zero_lt_one)] with r hr
        have hr' : |r| < 1 := abs_lt.2 hr
        have h : 2 * Real.pi * ((1 : ℤ) : ℂ) * ((φ t : ℝ) : ℂ) * Complex.I =
            Real.pi * Complex.I := by
          rw [ht]
          push_cast
          ring
        have hr₁ : (twist (c := id) .id hφ 1 ⟨((r : ℂ), t), hn hr'.ne⟩ : ℂ × ℝ) =
            (Complex.exp (2 * Real.pi * (1 : ℤ) * φ t * Complex.I) * r, t) :=
          twist_apply_mk .id hφ 1 (by rwa [Complex.norm_real]) t rfl
        rw [h, Complex.exp_pi_mul_I, neg_one_mul] at hr₁
        exact ((hf ⟨_, hn hr'.ne⟩).trans hr₁).symm))
  have h3 := congrArg Prod.fst (h1.symm.trans h2)
  norm_num at h3

/-- In the 3-sphere the twist is the twisting operation along the disc `c (D × {0})` with which the
library describes links that arise from a chain link by twisting. -/
theorem twist_eq_twistMap {c : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsOpenEmbedding c) (y : ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ) :
    (twist hc hφ k y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      SpanningDisk.twistMap c φ k y := by
  obtain ⟨y, hy⟩ := y
  change twistMap hc φ k y = SpanningDisk.twistMap c φ k y
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ Icc 0 1)
  · rw [SpanningDisk.twistMap, if_pos h]
    have hy := Function.invFunOn_eq h
    have hm := Function.invFunOn_mem h
    conv_lhs => rw [← hy]
    rw [twistMap_apply_mk hc k (mem_ball_zero_iff.1 hm.1)]
  · rw [SpanningDisk.twistMap, if_neg h]
    exact twistMap_eq_self hc hφ fun h' => h (image_mono (prod_mono le_rfl Ioo_subset_Icc_self) h')

/-- The solid torus cut along the meridian disc over `1` is a solid cylinder. -/
theorem isOpenEmbedding_cut : IsOpenEmbedding fun p : ℂ × ℝ =>
    (Circle.exp (2 * Real.pi * Real.sigmoid p.2), p.1) := by
  have h : IsOpenEmbedding fun t : ℝ => Circle.exp (2 * Real.pi * Real.sigmoid t) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun s t h => ?_) ?_
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have hm' : Real.sigmoid s = Real.sigmoid t + m := by
        have := Real.two_pi_pos
        refine mul_left_cancel₀ this.ne' (hm.trans (by ring))
      have h1 : (m : ℝ) < 1 := by linarith [Real.sigmoid_lt_one s, Real.sigmoid_pos t]
      have h2 : (-1 : ℝ) < m := by linarith [Real.sigmoid_lt_one t, Real.sigmoid_pos s]
      have h0 : m = 0 := by
        have h1' : m < 1 := by exact_mod_cast h1
        have h2' : -1 < m := by exact_mod_cast h2
        omega
      exact Real.sigmoid_injective (by simpa [h0] using hm')
    · have h1 : IsOpenMap fun t : ℝ => 2 * Real.pi * Real.sigmoid t := by
        refine isOpenMap_of_hasStrictDerivAt (f' := fun t => 2 * Real.pi * deriv Real.sigmoid t)
          (fun t => analyticAt_sigmoid.hasStrictDerivAt.const_mul _) fun t => ?_
        rw [Real.deriv_sigmoid]
        have h1 := Real.sigmoid_pos t
        have h2 := Real.sigmoid_lt_one t
        have h3 := Real.pi_pos
        have : 0 < 1 - Real.sigmoid t := by linarith
        positivity
      exact isLocalHomeomorph_circleExp.isOpenMap.comp h1
  exact (h.prodMap .id).comp (Homeomorph.prodComm ℂ ℝ).isOpenEmbedding

/-- The open solid torus `S¹ × ℂ`, cut along the meridian disc over `1`, is a solid cylinder, and
the map that turns its discs, spread evenly over the circle, is the twist of the solid torus. -/
theorem twistMap_solidTorus (k : ℤ) (w : Circle) {z : ℂ} (hz : ‖z‖ < 1) :
    twistMap isOpenEmbedding_cut Real.sigmoid k (w, z) = SolidTorusTwist.openTwist k (w, z) := by
  have h0 : SolidTorusTwist.openTwist k (w, z) = (w, ((w ^ k : Circle) : ℂ) * z) := rfl
  rw [h0]
  by_cases h : ∃ t, Circle.exp (2 * Real.pi * Real.sigmoid t) = w
  · obtain ⟨t, rfl⟩ := h
    refine (twistMap_apply isOpenEmbedding_cut (p := (z, t)) hz).trans
      (Prod.ext rfl (congrArg (fun u : Circle => (u : ℂ) * z) ?_))
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    exact congrArg Circle.exp (by ring)
  · rw [twistMap_of_notMem isOpenEmbedding_cut fun ⟨p, hp, h'⟩ => h ⟨p.2, congrArg Prod.fst h'⟩]
    obtain ⟨x, rfl⟩ := Circle.exp_surjective w
    have hx : Int.fract (x / (2 * Real.pi)) = 0 := by
      by_contra hx
      obtain ⟨t, ht⟩ : Int.fract (x / (2 * Real.pi)) ∈ range Real.sigmoid :=
        Real.range_sigmoid ▸ ⟨(Int.fract_nonneg _).lt_of_ne' hx, Int.fract_lt_one _⟩
      refine h ⟨t, ?_⟩
      rw [ht, Circle.exp_eq_exp]
      refine ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
      have := Real.pi_ne_zero
      rw [Int.fract]
      push_cast
      field_simp
      ring
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 hx
    have h1 : Circle.exp x = 1 := by
      rw [← Circle.exp_int_mul_two_pi m, hm, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    rw [h1, one_zpow, Circle.coe_one, one_mul]

end Published2.CylinderTwist.Sanity
