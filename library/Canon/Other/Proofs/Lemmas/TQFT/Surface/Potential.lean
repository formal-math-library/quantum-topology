import Canon.Other.Proofs.Lemmas.Manifold.Disc.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Ends
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDiscBordism
import Canon.Other.Proofs.Lemmas.TQFT.Surface.RadialCorrection

/-!
# Morse functions from potentials with logarithmic poles

A function on the plane with logarithmic singularities at finitely many points and at infinity
gives, on every disc with small enough holes about these points and a big enough radius, an
adapted Morse function with the same critical points, incoming circles being those about which it
tends to `-∞`.
-/

open Metric Set Filter Canon.TQFT
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon.Manifold

/-- A function on the plane that is `weight i * log ‖z - centre i‖` plus a smooth function near
each centre and `total * log ‖z‖` plus a smooth function of `z⁻¹` near infinity. -/
structure Potential (n : ℕ) where
  /-- The singular points. -/
  centre : Fin n → ℂ
  /-- The strengths of the singularities. -/
  weight : Fin n → ℝ
  /-- The strength at infinity. -/
  total : ℝ
  /-- The function. -/
  toFun : ℂ → ℝ
  injective_centre : Function.Injective centre
  weight_ne : ∀ i, weight i ≠ 0
  total_ne : total ≠ 0
  contDiffAt : ∀ z, z ∉ range centre → ContDiffAt ℝ ∞ toFun z
  near : ∀ i, ∃ δ > 0, ∃ h : ℂ → ℝ, ContDiffOn ℝ ∞ h (ball (centre i) δ) ∧
    ∀ z ∈ ball (centre i) δ, z ≠ centre i → toFun z = weight i * Real.log ‖z - centre i‖ + h z
  far : ∃ δ > 0, ∃ k : ℂ → ℝ, ContDiffOn ℝ ∞ k (ball 0 δ) ∧
    ∀ z, δ⁻¹ < ‖z‖ → toFun z = total * Real.log ‖z‖ + k z⁻¹

namespace Potential

variable {n p q : ℕ} (P : Potential n)

/-- A point away from the centres where the derivative vanishes. -/
def IsCrit (z : ℂ) : Prop :=
  z ∉ range P.centre ∧ fderiv ℝ P.toFun z = 0

/-- The sign of a boundary circle: the strength at a hole, minus the strength at infinity. -/
def side : Option (Fin n) → ℝ
  | some i => P.weight i
  | none => -P.total

/-- The inversion has no singular derivative away from the origin. -/
theorem fderiv_comp_inv_ne_zero {G : ℂ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hG : DifferentiableAt ℝ G z⁻¹) (h : fderiv ℝ G z⁻¹ ≠ 0) :
    fderiv ℝ (fun x ↦ G x⁻¹) z ≠ 0 := fun h0 ↦ h <| by
  have hd := ((hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ)
  have h1 := hG.hasFDerivAt.comp z hd
  have h2 := h1.fderiv
  rw [show G ∘ Inv.inv = fun x : ℂ ↦ G x⁻¹ from rfl, h0] at h2
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h3 := DFunLike.congr_fun h2 (-(v * z ^ 2))
  simp at h3
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hz), mul_one] at h3
  exact h3.symm

/-- A potential gives adapted Morse functions on discs with small holes about its centres and a
big radius, with its critical points, equal to an increasing affine function of it except in
zones about the circles where it is beyond the given bounds on the side of that circle. -/
theorem exists_function {ε lo hi : ℝ} (hε : 0 < ε)
    (hfin : {z | P.IsCrit z}.Finite)
    (hcore : ∀ z, P.IsCrit z → (∀ i, ε ≤ ‖z - P.centre i‖) ∧ ε * ‖z‖ ≤ 1)
    (hlohi : lo < hi) (hval : ∀ z, P.IsCrit z → P.toFun z ∈ Ioo lo hi)
    (hinj : InjOn P.toFun {z | P.IsCrit z})
    (hnd : ∀ z, P.IsCrit z → ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P.toFun) z u v = 0) → u = 0) :
    ∃ r₁ > 0, ∀ D : HoledDisc n, D.centre = P.centre → D.radius < r₁ → 1 / r₁ < D.outer →
      ∀ (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))
        (h : Function.Bijective (Sum.elim c d)),
        (∀ i, 0 < P.side (c i)) → (∀ j, P.side (d j) < 0) →
        ∃ (f : (D.bordism c d h).carrier → ℝ) (α β : ℝ), 0 < α ∧
          IsAdaptedMorseFunction (collarModel 1) f (D.bordism c d h).inBoundary
            (D.bordism c d h).outBoundary ∧
          (∀ x, IsCriticalPoint (collarModel 1) f x ↔
            P.IsCrit ((D.domain (HoledDisc.boundary c d h)).val x)) ∧
          (∀ z, P.IsCrit z → z ∈ D.interiorSet) ∧
          (∀ x, (∀ i, ε ≤ ‖(D.domain (HoledDisc.boundary c d h)).val x - P.centre i‖) →
            ε * ‖(D.domain (HoledDisc.boundary c d h)).val x‖ ≤ 1 →
            f x = α * P.toFun ((D.domain (HoledDisc.boundary c d h)).val x) + β) ∧
          ∀ x, f x = α * P.toFun ((D.domain (HoledDisc.boundary c d h)).val x) + β ∨
            ∃ e, (e.elim (1 < ε * ‖(D.domain (HoledDisc.boundary c d h)).val x‖)
              fun i ↦ ‖(D.domain (HoledDisc.boundary c d h)).val x - P.centre i‖ < ε) ∧
              (0 < P.side e ∧ f x < α * lo + β ∨ P.side e < 0 ∧ α * hi + β < f x) := by
  choose δ hδ hfun hsm heq using P.near
  obtain ⟨δ', hδ', k, hk, hkeq⟩ := P.far
  have hcor := fun i ↦ exists_radialCorrection (hδ i) (P.weight_ne i) (hsm i)
    (if 0 < P.weight i then lo else hi)
  choose ρ₁ hρ₁ hcor using hcor
  obtain ⟨ρ', hρ', hcor'⟩ := exists_radialCorrection hδ' (neg_ne_zero.2 P.total_ne) hk
    (if 0 < -P.total then lo else hi)
  obtain ⟨ρ₀, h0, hsmall⟩ : ∃ ρ₀ > (0 : ℝ), (ρ₀ ≤ ρ' ∧ 8 * ρ₀ < δ' ∧ 4 * ρ₀ < ε) ∧
      ∀ i, ρ₀ ≤ ρ₁ i ∧ 4 * ρ₀ < δ i ∧ ρ₀ * (2 * (‖P.centre i‖ + 4 * ρ₀)) < 1 / 4 ∧
        ∀ j, i ≠ j → 8 * ρ₀ < ‖P.centre i - P.centre j‖ := by
    have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), (ρ ≤ ρ' ∧ 8 * ρ < δ' ∧ 4 * ρ < ε) ∧
        ∀ i, ρ ≤ ρ₁ i ∧ 4 * ρ < δ i ∧ ρ * (2 * (‖P.centre i‖ + 4 * ρ)) < 1 / 4 ∧
          ∀ j, i ≠ j → 8 * ρ < ‖P.centre i - P.centre j‖ := by
      have hlt : ∀ (g : ℝ → ℝ) (b : ℝ), Continuous g → g 0 < b → ∀ᶠ x in 𝓝 (0 : ℝ), g x < b :=
        fun g b hg hb ↦ hg.continuousAt.eventually (gt_mem_nhds hb)
      refine ((ge_mem_nhds hρ').and ((hlt _ _ (by fun_prop) (by simpa using hδ')).and
        (hlt _ _ (by fun_prop) (by simpa using hε)))).and (eventually_all.2 fun i ↦
          (ge_mem_nhds (hρ₁ i)).and ((hlt _ _ (by fun_prop) (by simpa using hδ i)).and
            ((hlt _ _ (by fun_prop) (by norm_num)).and (eventually_all.2 fun j ↦ ?_))))
      rcases eq_or_ne i j with hij | hij
      · exact .of_forall fun x hne ↦ absurd hij hne
      · have hpos : 0 < ‖P.centre i - P.centre j‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 (P.injective_centre.ne hij))
        exact (hlt _ _ (by fun_prop) (by simpa using hpos)).mono fun x hx _ ↦ hx
    obtain ⟨ρ, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨ρ, h2, h1⟩
  obtain ⟨⟨hρ₀', hδ'', hρε⟩, hρi⟩ := hsmall
  refine ⟨ρ₀, h0, fun D hD hDr hDR c d hbij hc hd ↦ ?_⟩
  have hR : 1 < ρ₀ * D.outer := by
    rw [div_lt_iff₀ h0] at hDR
    linarith
  have hrinv : D.outer⁻¹ ∈ Ioo (0 : ℝ) ρ₀ := by
    refine ⟨inv_pos.2 D.outer_pos, ?_⟩
    rw [inv_lt_iff_one_lt_mul₀ D.outer_pos]
    linarith
  choose A₀ hA₀ using fun i ↦ hcor i ρ₀ ⟨h0, (hρi i).1⟩ D.radius ⟨D.radius_pos, hDr⟩
  obtain ⟨A', hA'⟩ := hcor' ρ₀ ⟨h0, hρ₀'⟩ D.outer⁻¹ hrinv
  obtain ⟨A, hAlo, hA1, hA2⟩ : ∃ A, A < lo ∧ (∀ i, A ≤ A₀ i) ∧ A ≤ A' :=
    ((eventually_lt_atBot lo).and ((eventually_all.2 fun i ↦ eventually_le_atBot (A₀ i)).and
      (eventually_le_atBot A'))).exists
  obtain ⟨B, hBhi, hB1, hB2⟩ : ∃ B, hi < B ∧ (∀ i, A₀ i ≤ B) ∧ A' ≤ B :=
    ((eventually_gt_atTop hi).and ((eventually_all.2 fun i ↦ eventually_ge_atTop (A₀ i)).and
      (eventually_ge_atTop A'))).exists
  let V : Option (Fin n) → ℝ := fun e ↦ if 0 < P.side e then A else B
  have hV : ∀ (w A₁ : ℝ), A ≤ A₁ → A₁ ≤ B → 0 ≤ w * (A₁ - if 0 < w then A else B) := by
    intro w A₁ h₁ h₂
    split_ifs with hw
    · exact mul_nonneg hw.le (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hw) (by linarith)
  choose cf hcsm hc0 hcr hcd using fun i ↦ hA₀ i (V (some i)) (hV _ _ (hA1 i) (hB1 i))
  obtain ⟨g, hgsm, hg0, hgr, hgd⟩ := hA' (V none) (hV _ _ hA2 hB2)
  let g' : ℂ → ℝ := fun z ↦ if z = 0 then 0 else g z⁻¹
  let F : ℂ → ℝ := fun z ↦ P.toFun z + (∑ i, cf i z) + g' z
  -- the zones
  have hfar : ∀ i z, ‖z - P.centre i‖ ≤ 3 * ρ₀ → (∀ j, j ≠ i → 2 * ρ₀ < ‖z - P.centre j‖) ∧
      2 * ρ₀ * ‖z‖ < 1 := by
    intro i z hz
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have := norm_sub_le_norm_sub_add_norm_sub (P.centre i) z (P.centre j)
      rw [norm_sub_rev (P.centre i) z] at this
      linarith [(hρi i).2.2.2 j hj.symm]
    · have := norm_add_le (z - P.centre i) (P.centre i)
      rw [sub_add_cancel] at this
      nlinarith [(hρi i).2.2.1, norm_nonneg z, norm_nonneg (P.centre i)]
  have hg'0 : ∀ z : ℂ, 2 * ρ₀ * ‖z‖ ≤ 1 → g' z = 0 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [g']
    · simp only [g', if_neg hz0]
      refine hg0 _ ?_
      rw [sub_zero, norm_inv, inv_eq_one_div, le_div_iff₀ (norm_pos_iff.2 hz0)]
      exact hz
  have hFcore : ∀ z : ℂ, (∀ i, 2 * ρ₀ ≤ ‖z - P.centre i‖) → 2 * ρ₀ * ‖z‖ ≤ 1 →
      F z = P.toFun z := fun z hi hz ↦ by
    simp [F, hg'0 z hz, Finset.sum_eq_zero fun i _ ↦ hc0 i z (hi i)]
  have hFnear : ∀ i z, ‖z - P.centre i‖ ≤ 3 * ρ₀ → z ≠ P.centre i →
      F z = P.weight i * Real.log ‖z - P.centre i‖ + hfun i z + cf i z := fun i z hz hne ↦ by
    obtain ⟨hother, hout⟩ := hfar i z hz
    have hsum : ∑ j, cf j z = cf i z := Finset.sum_eq_single i
      (fun j _ hj ↦ hc0 j z (hother j hj).le) (by simp)
    simp only [F, hg'0 z hout.le, hsum, add_zero]
    rw [heq i z (mem_ball_iff_norm.2 (by linarith [(hρi i).2.1])) hne]
  have hFfar : ∀ z : ℂ, 1 ≤ 3 * ρ₀ * ‖z‖ →
      F z = -P.total * Real.log ‖z⁻¹‖ + k z⁻¹ + g z⁻¹ := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero, mul_zero] at hz; linarith
    have hsum : ∑ j, cf j z = 0 := Finset.sum_eq_zero fun j _ ↦ hc0 j z <| le_of_lt <| by
      by_contra hj
      have := norm_add_le (z - P.centre j) (P.centre j)
      rw [sub_add_cancel] at this
      nlinarith [(hρi j).2.2.1, norm_nonneg z, norm_nonneg (P.centre j)]
    have hbig : δ'⁻¹ < ‖z‖ := by
      rw [inv_lt_iff_one_lt_mul₀ hδ']
      nlinarith [norm_pos_iff.2 hz0]
    simp only [F, g', hsum, if_neg hz0, add_zero, hkeq z hbig, norm_inv, Real.log_inv]
    ring
  have hFsm : ∀ z, z ∉ range P.centre → ContDiffAt ℝ ∞ F z := fun z hz ↦ by
    refine ((P.contDiffAt z hz).add (ContDiffAt.sum fun i _ ↦
      hcsm i z fun h ↦ hz ⟨i, h.symm⟩)).add ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_const.mul continuous_norm).continuousAt.eventually
        (gt_mem_nhds (show 2 * ρ₀ * ‖(0 : ℂ)‖ < 1 by simp))] with x hx
      exact hg'0 x hx.le
    · refine ((hgsm _ (inv_ne_zero hz0)).comp z (contDiffAt_inv ℝ hz0)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with x hx
      simp [g', show x ≠ 0 from hx]
  -- beyond the bound in the zones, and no critical point there
  have hbound : ∀ (w x : ℝ), 0 < w * ((if 0 < w then lo else hi) - x) →
      0 < w ∧ x < lo ∨ w < 0 ∧ hi < x := by
    intro w x hx
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · rw [if_neg hw.not_gt] at hx
      exact .inr ⟨hw, by nlinarith⟩
    · simp at hx
    · rw [if_pos hw] at hx
      exact .inl ⟨hw, by nlinarith⟩
  have hzone_near : ∀ i z, ‖z - P.centre i‖ ≤ 2 * ρ₀ → z ≠ P.centre i →
      fderiv ℝ F z ≠ 0 ∧ (0 < P.weight i ∧ F z < lo ∨ P.weight i < 0 ∧ hi < F z) := by
    intro i z hz hne
    refine ⟨?_, hbound _ _ (hFnear i z (by linarith) hne ▸ (hcd i z hne hz).2)⟩
    have hev : F =ᶠ[𝓝 z] fun x ↦ P.weight i * Real.log ‖x - P.centre i‖ + hfun i x + cf i x := by
      filter_upwards [(continuous_norm.comp (continuous_sub_right _)).continuousAt.eventually
        (gt_mem_nhds (show ‖z - P.centre i‖ < 3 * ρ₀ by linarith)),
        isOpen_ne.mem_nhds hne] with x hx hx'
      exact hFnear i x hx.le hx'
    rw [hev.fderiv_eq]
    exact (hcd i z hne hz).1
  have hzone_far : ∀ z : ℂ, 1 ≤ 2 * ρ₀ * ‖z‖ →
      fderiv ℝ F z ≠ 0 ∧ (0 < -P.total ∧ F z < lo ∨ -P.total < 0 ∧ hi < F z) := by
    intro z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero, mul_zero] at hz; linarith
    have hle : ‖z⁻¹ - 0‖ ≤ 2 * ρ₀ := by
      rw [sub_zero, norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hz0)]
      exact hz
    have hg := hgd _ (inv_ne_zero hz0) hle
    simp only [sub_zero] at hg
    refine ⟨?_, hbound _ _ (hFfar z (by nlinarith [norm_nonneg z]) ▸ hg.2)⟩
    have hev : F =ᶠ[𝓝 z] fun x ↦ -P.total * Real.log ‖x⁻¹‖ + k x⁻¹ + g x⁻¹ := by
      filter_upwards [(continuous_const.mul continuous_norm).continuousAt.eventually
        (lt_mem_nhds (show 1 < 3 * ρ₀ * ‖z‖ by nlinarith [norm_pos_iff.2 hz0]))] with x hx
      exact hFfar x hx.le
    rw [hev.fderiv_eq]
    refine fderiv_comp_inv_ne_zero (G := fun x ↦ -P.total * Real.log ‖x‖ + k x + g x) hz0 ?_ hg.1
    refine (((contDiffAt_const.mul ((contDiffAt_norm ℝ (inv_ne_zero hz0)).log
      (norm_ne_zero_iff.2 (inv_ne_zero hz0)))).add ?_).add
        (hgsm _ (inv_ne_zero hz0))).differentiableAt (by simp)
    exact hk.contDiffAt (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 (by linarith)))
  -- where the function is critical
  have hcrit : ∀ z ∈ D.carrier, z ∉ range P.centre ∧
      (fderiv ℝ F z = 0 ↔ P.IsCrit z) ∧ (P.IsCrit z → F =ᶠ[𝓝 z] P.toFun) := by
    intro z hz
    have hz' : z ∉ range P.centre := by
      rintro ⟨i, rfl⟩
      have := hz.1 i
      rw [hD] at this
      simp at this
      linarith [D.radius_pos]
    have hout : P.IsCrit z → (∀ i, 2 * ρ₀ < ‖z - P.centre i‖) ∧ 2 * ρ₀ * ‖z‖ < 1 := fun h ↦ by
      obtain ⟨h1, h2⟩ := hcore z h
      refine ⟨fun i ↦ by linarith [h1 i], ?_⟩
      rcases eq_or_ne z 0 with rfl | h'
      · simp
      · nlinarith [norm_pos_iff.2 h']
    have hev : (∀ i, 2 * ρ₀ < ‖z - P.centre i‖) ∧ 2 * ρ₀ * ‖z‖ < 1 → F =ᶠ[𝓝 z] P.toFun := by
      rintro ⟨h1, h2⟩
      filter_upwards [eventually_all.2 fun i ↦
        (continuous_norm.comp (continuous_sub_right _)).continuousAt.eventually
            (lt_mem_nhds (h1 i)),
        (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds h2)]
        with x hx hx'
      exact hFcore x (fun i ↦ (hx i).le) hx'.le
    refine ⟨hz', ⟨fun h ↦ ?_, fun h ↦ (hev (hout h)).fderiv_eq.trans h.2⟩, fun h ↦ hev (hout h)⟩
    by_cases hnear : ∃ i, ‖z - P.centre i‖ ≤ 2 * ρ₀
    · obtain ⟨i, hi⟩ := hnear
      exact absurd h (hzone_near i z hi fun hh ↦ hz' ⟨i, hh.symm⟩).1
    by_cases hfar' : 1 ≤ 2 * ρ₀ * ‖z‖
    · exact absurd h (hzone_far z hfar').1
    push Not at hnear hfar'
    exact ⟨hz', ((hev ⟨hnear, hfar'⟩).fderiv_eq (𝕜 := ℝ)).symm.trans h⟩
  -- values on the boundary circles
  have hend : ∀ e u, F (D.endCollar e (u, 0)) = V e := by
    rintro (_ | i) u
    · have hn := D.norm_endCollar_none (u, 0)
      rw [collarProfile_zero, neg_zero, Real.exp_zero, mul_one] at hn
      rw [hFfar _ (by rw [hn]; nlinarith [D.outer_pos])]
      have := hgr (D.endCollar none (u, 0))⁻¹ (by rw [sub_zero, norm_inv, hn])
      simpa only [sub_zero] using this
    · have hn := D.norm_endCollar_some i (u, 0)
      rw [collarProfile_zero, Real.exp_zero, mul_one, hD] at hn
      rw [hFnear i _ (by linarith) fun h ↦
          by rw [h, sub_self, norm_zero] at hn; linarith [D.radius_pos]]
      exact hcr i _ hn
  set W := D.bordism c d hbij with hW
  set Ω := D.domain (HoledDisc.boundary c d hbij)
  have hAB : A < B := by linarith
  let f : W.carrier → ℝ := fun x ↦ (F (Ω.val x) - A) / (B - A)
  have hlt : ∀ {a b : ℝ}, a < b → (a - A) / (B - A) < (b - A) / (B - A) := fun {a b} h ↦
    div_lt_div_of_pos_right (by linarith) (by linarith)
  have hfc : ∀ z ∈ D.carrier, ContDiffAt ℝ ∞ (fun y ↦ (F y - A) / (B - A)) z := fun z hz ↦
    ((hFsm z (hcrit z hz).1).sub contDiffAt_const).div_const _
  have hiff : ∀ x, IsCriticalPoint (collarModel 1) f x ↔ P.IsCrit (Ω.val x) := fun x ↦ by
    have hsm := hFsm _ (hcrit _ (Ω.val_mem x)).1
    refine ((isCriticalPoint_comp_iff (g := fun y ↦ (F y - A) / (B - A))
      ((Ω.contMDiff_val x).mdifferentiableAt (by simp)) (Ω.bijective_differential_val x).2
      ((hfc _ (Ω.val_mem x)).differentiableAt (by simp))).trans ?_).trans
      (hcrit _ (Ω.val_mem x)).2.1
    have hh := ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const A).mul_const (B - A)⁻¹
    have hh' : HasFDerivAt (fun y ↦ (F y - A) / (B - A))
        ((B - A)⁻¹ • fderiv ℝ F (Ω.val x)) (Ω.val x) := by simpa only [div_eq_mul_inv] using hh
    rw [hh'.fderiv, smul_eq_zero_iff_right (inv_ne_zero (by linarith))]
  have hin : ∀ z, P.IsCrit z → z ∈ D.interiorSet := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := hcore z hz
    refine ⟨fun i ↦ by rw [hD]; linarith [h1 i], ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · simpa using D.outer_pos
    · by_contra hcon
      nlinarith [norm_pos_iff.2 hz0, not_lt.1 hcon]
  have hbd : ∀ x : W.carrier, Ω.val x ∉ D.interiorSet →
      (∃ i u, x = W.inCollar (circlePowerIncl p i u, 0)) ∨
      ∃ j u, x = W.outCollar (circlePowerIncl q j u, 0) := by
    intro x hx
    have hx' : x ∈ Ω.collar '' {y | y.2 = 0} := by
      by_contra hcon
      exact hx ((D.carrier_diff _).subset ⟨Ω.val_mem x, mt Ω.val_mem_image_zero_iff.1 hcon⟩)
    obtain ⟨⟨y | y, t⟩, rfl : t = 0, rfl⟩ := hx' <;> obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl y
    exacts [.inl ⟨i, u, rfl⟩, .inr ⟨i, u, rfl⟩]
  have hvin : ∀ i u, f (W.inCollar (circlePowerIncl p i u, 0)) = 0 := fun i u ↦ by
    show (F (D.endCollar ((HoledDisc.boundary c d hbij).index (Sum.inl (circlePowerIncl p i u)))
      (_, halfLineCoord (0 : EuclideanHalfSpace 1))) - A) / (B - A) = 0
    rw [show halfLineCoord (0 : EuclideanHalfSpace 1) = 0 from halfLineCoord_zero, hend]
    simp only [HoledDisc.boundary, HoledDisc.boundaryPoint, Sum.elim_inl,
      circleIndex_incl, V, if_pos (hc i), sub_self, zero_div]
  have hvout : ∀ j u, f (W.outCollar (circlePowerIncl q j u, 0)) = 1 := fun j u ↦ by
    show (F (D.endCollar ((HoledDisc.boundary c d hbij).index (Sum.inr (circlePowerIncl q j u)))
      (_, halfLineCoord (0 : EuclideanHalfSpace 1))) - A) / (B - A) = 1
    rw [show halfLineCoord (0 : EuclideanHalfSpace 1) = 0 from halfLineCoord_zero, hend]
    simp only [HoledDisc.boundary, HoledDisc.boundaryPoint, Sum.elim_inr,
      circleIndex_incl, V, if_neg (hd j).not_gt, div_self (show B - A ≠ 0 by linarith)]
  have hcv : ∀ x, IsCriticalPoint (collarModel 1) f x → f x ∈ Ioo 0 1 := fun x hx ↦ by
    have hP := (hiff x).1 hx
    have h := hval _ hP
    rw [← ((hcrit _ (Ω.val_mem x)).2.2 hP).eq_of_nhds] at h
    have hBA : 0 < B - A := by linarith
    exact ⟨div_pos (by linarith [h.1]) hBA, (div_lt_one hBA).2 (by linarith [h.2])⟩
  have hextr : ∀ x, (IsMaxOn f univ x ∨ IsMinOn f univ x) → Ω.val x ∈ D.interiorSet →
      f x ∈ Ioo (0 : ℝ) 1 := fun x hx hxi ↦ by
    refine hcv x ((hiff x).2 ((hcrit _ (Ω.val_mem x)).2.1.1 ?_))
    have hex : IsLocalExtr F (Ω.val x) := by
      have hsub : D.interiorSet ⊆ D.carrier := fun z hz ↦ ⟨fun i ↦ (hz.1 i).le, hz.2.le⟩
      rcases hx with hx | hx
      · refine .inr ((D.isOpen_interiorSet.eventually_mem hxi).mono fun y hy ↦ ?_)
        have hle : (F y - A) / (B - A) ≤ (F (Ω.val x) - A) / (B - A) :=
          hx (mem_univ (⟨y, hsub hy⟩ : W.carrier))
        rw [div_le_div_iff_of_pos_right (show (0:ℝ) < B - A by linarith)] at hle
        show F y ≤ F (Ω.val x)
        linarith
      · refine .inl ((D.isOpen_interiorSet.eventually_mem hxi).mono fun y hy ↦ ?_)
        have hle : (F (Ω.val x) - A) / (B - A) ≤ (F y - A) / (B - A) :=
          hx (mem_univ (⟨y, hsub hy⟩ : W.carrier))
        rw [div_le_div_iff_of_pos_right (show (0:ℝ) < B - A by linarith)] at hle
        show F (Ω.val x) ≤ F y
        linarith
    exact hex.fderiv_eq_zero
  have hvbd : ∀ x, Ω.val x ∉ D.interiorSet → f x = 0 ∨ f x = 1 := fun x hx ↦ by
    rcases hbd x hx with ⟨i, u, rfl⟩ | ⟨j, u, rfl⟩
    exacts [.inl (hvin i u), .inr (hvout j u)]
  have hsmooth : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f := fun x ↦
    (hfc _ (Ω.val_mem x)).contMDiffAt.comp x (Ω.contMDiff_val x)
  have hrange : ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    intro x
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
        hsmooth.continuous.continuousOn
    obtain ⟨b, -, hb⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
        hsmooth.continuous.continuousOn
    refine ⟨le_trans ?_ (ha (mem_univ x)), le_trans (hb (mem_univ x)) ?_⟩
    · by_cases h : Ω.val a ∈ D.interiorSet
      · exact (hextr a (.inr ha) h).1.le
      · rcases hvbd a h with h' | h' <;> linarith
    · by_cases h : Ω.val b ∈ D.interiorSet
      · exact (hextr b (.inl hb) h).2.le
      · rcases hvbd b h with h' | h' <;> linarith
  refine ⟨f, (B - A)⁻¹, -A * (B - A)⁻¹, inv_pos.2 (by linarith), ?_, hiff, hin, fun x h1 h2 ↦ ?_,
    fun x ↦ ?_⟩
  · refine ⟨⟨hsmooth, fun x hx ↦ ?_⟩, hrange, ?_, ?_, W.boundary_eq_union, ?_, ?_, fun {x} ↦ hcv x⟩
    · have hP := (hiff x).1 hx
      have hnb : x ∉ Ω.collar '' {y | y.2 = 0} := fun h ↦ by
        exact ((D.carrier_diff _).symm.subset (hin _ hP)).2 (Ω.val_mem_image_zero_iff.2 h)
      refine isNondegenerateCriticalPoint_comp
        (((Ω.isLocalDiffeomorphAt_val hnb).isInteriorPoint_iff (by simp)).2
          BoundarylessManifold.isInteriorPoint)
        ((Ω.contMDiff_val x).of_le (WithTop.coe_le_coe.2 le_top)) (Ω.bijective_differential_val x)
        ((hfc _ (Ω.val_mem x)).of_le (WithTop.coe_le_coe.2 le_top)) ?_ fun u hu ↦ ?_
      · have := (isCriticalPoint_comp_iff ((Ω.contMDiff_val x).mdifferentiableAt (by simp))
          (Ω.bijective_differential_val x).2
          ((hfc _ (Ω.val_mem x)).differentiableAt (by simp))).1 hx
        exact this
      · have hev := (hcrit _ (Ω.val_mem x)).2.2 hP
        have hev2 : fderiv ℝ (fun y ↦ (F y - A) / (B - A)) =ᶠ[𝓝 (Ω.val x)]
            fun y ↦ (B - A)⁻¹ • fderiv ℝ P.toFun y := by
          filter_upwards [hev.fderiv (𝕜 := ℝ), isOpen_compl_iff.2 (finite_range P.centre).isClosed
            |>.mem_nhds hP.1] with y hy hyc
          have hh := (((hFsm y hyc).differentiableAt (by simp)).hasFDerivAt.sub_const A).mul_const
            (B - A)⁻¹
          rw [← hy]
          exact (by simpa only [div_eq_mul_inv] using hh : HasFDerivAt
            (fun z ↦ (F z - A) / (B - A)) ((B - A)⁻¹ • fderiv ℝ F y) y).fderiv
        refine hnd _ hP u fun v ↦ ?_
        have h2 : DifferentiableAt ℝ (fderiv ℝ P.toFun) (Ω.val x) :=
          ((P.contDiffAt _ hP.1).fderiv_right (m := 1)
              (WithTop.coe_le_coe.2 le_top)).differentiableAt
            (by simp)
        have := hu v
        rw [hev2.fderiv_eq, fderiv_fun_const_smul h2] at this
        simpa [show B - A ≠ 0 by linarith] using this
    · ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases h : Ω.val x ∈ D.interiorSet
        · have := hextr x (.inr fun y _ ↦ by rw [mem_ofPred_eq, hx]; exact (hrange y).1) h
          rw [mem_preimage, mem_singleton_iff] at hx
          exact absurd this.1 (by linarith)
        · rcases hbd x h with ⟨i, u, rfl⟩ | ⟨j, u, rfl⟩
          · exact ⟨_, rfl⟩
          · exact absurd ((hvout j u).symm.trans hx) one_ne_zero
      · rintro ⟨y, rfl⟩
        obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl y
        exact hvin i u
    · ext x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases h : Ω.val x ∈ D.interiorSet
        · have := hextr x (.inl fun y _ ↦ by rw [mem_ofPred_eq, hx]; exact (hrange y).2) h
          rw [mem_preimage, mem_singleton_iff] at hx
          exact absurd this.2 (by linarith)
        · rcases hbd x h with ⟨i, u, rfl⟩ | ⟨j, u, rfl⟩
          · exact absurd ((hvin i u).symm.trans hx) zero_ne_one
          · exact ⟨_, rfl⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨i, u, rfl⟩ := exists_circlePowerIncl y
        exact hvout i u
    · exact (hfin.preimage Ω.val_injective.injOn).subset fun x hx ↦ (hiff x).1 hx
    · intro x hx y hy hxy
      have hPx := (hiff x).1 hx
      have hPy := (hiff y).1 hy
      have h1 := ((hcrit _ (Ω.val_mem x)).2.2 hPx).eq_of_nhds
      have h2 := ((hcrit _ (Ω.val_mem y)).2.2 hPy).eq_of_nhds
      refine Ω.val_injective (hinj hPx hPy ?_)
      rw [← h1, ← h2]
      have := (div_left_inj' (show B - A ≠ 0 by linarith)).1 hxy
      linarith
  · show (F (Ω.val x) - A) / (B - A) = _
    rw [hFcore _ (fun i ↦ by linarith [h1 i]) (by nlinarith [norm_nonneg (Ω.val x)])]
    ring
  · by_cases hnear : ∃ i, ‖Ω.val x - P.centre i‖ ≤ 2 * ρ₀
    · obtain ⟨i, hiz⟩ := hnear
      refine .inr ⟨some i, show ‖Ω.val x - P.centre i‖ < ε by linarith, ?_⟩
      rcases (hzone_near i _ hiz fun h ↦ (hcrit _ (Ω.val_mem x)).1 ⟨i, h.symm⟩).2 with h | h
      · exact .inl ⟨h.1, (hlt h.2).trans_eq (by ring)⟩
      · exact .inr ⟨h.1, (show (hi - A) / (B - A) < _ from hlt h.2).trans_eq' (by ring)⟩
    by_cases hfar' : 1 ≤ 2 * ρ₀ * ‖Ω.val x‖
    · refine .inr ⟨none, show 1 < ε * ‖Ω.val x‖ by nlinarith [norm_nonneg (Ω.val x)], ?_⟩
      rcases (hzone_far _ hfar').2 with h | h
      · exact .inl ⟨h.1, (hlt h.2).trans_eq (by ring)⟩
      · exact .inr ⟨h.1, (show (hi - A) / (B - A) < _ from hlt h.2).trans_eq' (by ring)⟩
    push Not at hnear hfar'
    left
    show (F (Ω.val x) - A) / (B - A) = _
    rw [hFcore _ (fun i ↦ (hnear i).le) hfar'.le]
    ring

end Potential

end Canon.Manifold
