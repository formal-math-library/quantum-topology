import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Published2.DiscAutomorphism.Sanity
import Canon.Published2.DiscAutomorphism.Strip

/-!
# Tests for the automorphisms of the disc on the strip

Inside the strip the map is the automorphism of the open disc, on the boundary lines that of the
circle.  The holomorphic bijections of the open strip onto the open disc are exactly these maps.
Towards the two ends of the strip the values tend to those of the automorphism at `±i`.
-/

namespace Published2.DiscAutomorphism.StripSanity

open Complex Filter HeegaardFloer Metric Set Topology
open scoped ComplexConjugate UnitDisc

/-- Inside the strip the map is a rotation after the automorphism of the open disc. -/
theorem onStrip_eq_onDisc (c : Circle) (a : 𝔻) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    onStrip c a w = (c • onDisc a (.mk (stripMap w) (norm_stripMap_lt h0 h1)) : 𝔻) := by
  simp [onStrip, onDisc]

/-- On the two boundary lines it is a rotation after the homeomorphism of the circle. -/
theorem onStrip_eq_onCircle (c : Circle) (a : 𝔻) {w : ℂ} (h : w.re = 0 ∨ w.re = 1) :
    onStrip c a w = (c * onCircle a ⟨stripMap w, mem_sphere_zero_iff_norm.2
      (h.elim norm_stripMap_of_re_eq_zero norm_stripMap_of_re_eq_one)⟩ : Circle) :=
  rfl

/-- Towards the two ends of the strip the map tends to the values of the automorphism at `±i`. -/
theorem tendsto_onStrip (c : Circle) (a : 𝔻) (w : ℂ) :
    Tendsto (fun t : ℝ => onStrip c a (w + t * I)) atTop
        (𝓝 (c * onCircle a ⟨I, by simp [Submonoid.unitSphere]⟩ : Circle)) ∧
      Tendsto (fun t : ℝ => onStrip c a (w + t * I)) atBot
        (𝓝 (c * onCircle a ⟨-I, by simp [Submonoid.unitSphere]⟩ : Circle)) := by
  have h : ∀ z : ℂ, ‖z‖ = 1 →
      ContinuousAt (fun z : ℂ => c * ((z - a) / (1 - conj (a : ℂ) * z))) z := fun z hz => by
    have h1 : 1 - conj (a : ℂ) * z ≠ 0 := fun h => by
      have h2 : ‖conj (a : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_mul, RCLike.norm_conj, hz, mul_one] at h2
      exact a.norm_lt_one.ne h2
    fun_prop (disch := assumption)
  exact ⟨(h I (by simp)).tendsto.comp (tendsto_stripMap_atTop w),
    (h (-I) (by simp)).tendsto.comp (tendsto_stripMap_atBot w)⟩

/-- The map is holomorphic on the closed strip. -/
theorem differentiableAt_onStrip (c : Circle) (a : 𝔻) {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    DifferentiableAt ℂ (onStrip c a) w := by
  have h2 : 1 - conj (a : ℂ) * stripMap w ≠ 0 := fun h => by
    have h2 : ‖conj (a : ℂ) * stripMap w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h2
    nlinarith [norm_stripMap_le h0 h1, a.norm_lt_one, norm_nonneg (a : ℂ), norm_nonneg (stripMap w)]
  have h3 := (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero h0 h1)).differentiableAt
  exact ((h3.sub_const _).div ((h3.const_mul _).const_sub 1) h2).const_mul _

/-- The map is a bijection of the open strip onto the open disc. -/
theorem bijOn_onStrip (c : Circle) (a : 𝔻) :
    BijOn (onStrip c a) (re ⁻¹' Ioo 0 1) (ball 0 1) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' h => ?_, fun z hz => ?_⟩
  · rw [onStrip_eq_onDisc _ _ hw.1 hw.2]
    exact mem_ball_zero_iff.2 (UnitDisc.norm_lt_one _)
  · rw [onStrip_eq_onDisc _ _ hw.1 hw.2, onStrip_eq_onDisc _ _ hw'.1 hw'.2] at h
    have h1 := (onDisc a).injective (MulAction.injective c (UnitDisc.coe_injective h))
    have h2 := congrArg (fun z : 𝔻 => stripInv z) h1
    simpa [FloerAnalysis.stripInv_stripMap ⟨hw.1.le, hw.2.le⟩,
      FloerAnalysis.stripInv_stripMap ⟨hw'.1.le, hw'.2.le⟩] using h2
  · let y : 𝔻 := (onDisc a).symm (c⁻¹ • .mk z (by simpa using hz))
    have h0 := re_stripInv_pos y.norm_lt_one
    have h1 := re_stripInv_lt_one y.norm_lt_one
    refine ⟨stripInv y, ⟨h0, h1⟩, ?_⟩
    rw [onStrip_eq_onDisc _ _ h0 h1]
    simp [stripMap_stripInv y.norm_lt_one, y]

/-- **The conformal maps of the strip onto the disc.**  A holomorphic bijection of the open strip
onto the open unit disc with holomorphic inverse is an automorphism of the disc on the strip, for
one rotation and one point of the disc. -/
theorem existsUnique_eqOn_onStrip {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (re ⁻¹' Ioo 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hfm : MapsTo f (re ⁻¹' Ioo 0 1) (ball 0 1))
    (hgm : MapsTo g (ball 0 1) (re ⁻¹' Ioo 0 1)) (hgf : LeftInvOn g f (re ⁻¹' Ioo 0 1))
    (hfg : LeftInvOn f g (ball 0 1)) :
    ∃! p : Circle × 𝔻, EqOn f (onStrip p.1 p.2) (re ⁻¹' Ioo 0 1) := by
  have mem : ∀ z : 𝔻, (z : ℂ) ∈ ball (0 : ℂ) 1 := fun z => by simpa using z.norm_lt_one
  have inv_mem : ∀ z ∈ ball (0 : ℂ) 1, stripInv z ∈ re ⁻¹' Ioo 0 1 := fun z hz =>
    ⟨re_stripInv_pos (by simpa using hz), re_stripInv_lt_one (by simpa using hz)⟩
  have map_mem : ∀ w ∈ re ⁻¹' Ioo (0 : ℝ) 1, ‖stripMap w‖ < 1 := fun w hw =>
    norm_stripMap_lt hw.1 hw.2
  have inv_map : ∀ w ∈ re ⁻¹' Ioo (0 : ℝ) 1, stripInv (stripMap w) = w := fun w hw =>
    FloerAnalysis.stripInv_stripMap ⟨hw.1.le, hw.2.le⟩
  let F : 𝔻 ≃ 𝔻 :=
    { toFun := fun z => .mk (f (stripInv z)) (by simpa using hfm (inv_mem z (mem z)))
      invFun := fun z => .mk (stripMap (g z)) (map_mem _ (hgm (mem z)))
      left_inv := fun z => by
        refine UnitDisc.coe_injective ?_
        simp only [UnitDisc.coe_mk, hgf (inv_mem z (mem z)), stripMap_stripInv z.norm_lt_one]
      right_inv := fun z => by
        refine UnitDisc.coe_injective ?_
        simp only [UnitDisc.coe_mk, inv_map _ (hgm (mem z)), hfg (mem z)] }
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c, hc⟩ := DiscAutomorphismTests.exists_circle_smul
    (hf.comp differentiableOn_stripInv fun z hz => inv_mem z hz)
    (g := stripMap ∘ g) (fun z hz => (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero
      (hgm hz).1.le (hgm hz).2.le)).differentiableAt.comp_differentiableWithinAt z (hg z hz))
    F (fun z => rfl) (fun z => rfl) (F.symm 0) (F.apply_symm_apply 0)
  refine ⟨(c, F.symm 0), fun w hw => ?_, fun p hp => ?_⟩
  · rw [onStrip_eq_onDisc _ _ hw.1 hw.2, ← hc]
    exact congrArg f (inv_map w hw).symm
  · have hp' : ∀ z, F z = p.1 • onDisc p.2 z := fun z => UnitDisc.coe_injective <| by
      refine (hp (inv_mem z (mem z))).trans ?_
      rw [onStrip_eq_onDisc _ _ (inv_mem z (mem z)).1 (inv_mem z (mem z)).2]
      simp only [stripMap_stripInv z.norm_lt_one, UnitDisc.mk_coe]
    have h2 : p.2 = F.symm 0 := by
      rw [Equiv.eq_symm_apply, hp', DiscAutomorphismTests.onDisc_self]
      exact UnitDisc.coe_injective (by simp)
    let z : 𝔻 := (onDisc p.2).symm (.mk (1 / 2) (by norm_num))
    have h1 := (hp' z).symm.trans (h2 ▸ hc z)
    refine Prod.ext (Circle.ext ?_) h2
    simpa [z] using congrArg UnitDisc.coe h1

/-- A value on the boundary: for the rotation by `i` and `a = i / 2` the point `1` of the strip goes
to `(4 + 3 i) / 5`. -/
theorem onStrip_one : onStrip ⟨I, by simp [Submonoid.unitSphere]⟩ (.mk (I / 2) (by norm_num)) 1 =
    (4 + 3 * I) / 5 := by
  have h : stripMap 1 = 1 := by
    have h1 : (-1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg im h
    rw [stripMap, mul_one, exp_pi_mul_I, div_eq_one_iff_eq h1]
    linear_combination I_mul_I
  have h1 : conj (I / 2) = -(I / 2) := by simp [map_ofNat, neg_div]
  have h2 : (1 - -(I / 2) * 1 : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  change I * ((stripMap 1 - I / 2) / (1 - conj (I / 2) * stripMap 1)) = _
  rw [h, h1, mul_div_assoc', div_eq_iff h2]
  linear_combination (-4 / 5) * I_mul_I

end Published2.DiscAutomorphism.StripSanity
