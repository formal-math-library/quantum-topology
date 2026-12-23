/-
A disc in a non-orientable 4-manifold which crosses itself once.
-/
import Canon.Models.MobiusBandSeam
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A self-crossing disc in a non-orientable 4-manifold

The product of the open Möbius band and the plane is a 4-manifold that is not orientable.  The disc
of this file runs once around the band and crosses itself in one point.  The loop from the double
point to itself reverses the orientation, so the thickenings of the two sheets induce opposite
orientations there.

## Main definitions and results

* `Published3.FourManifold.moebiusTube`: the disc with its normal planes.
* `Published3.FourManifold.moebiusTube_eq_iff`: the disc has one double point.
* `Published3.FourManifold.bijective_mfderiv_moebiusTube`: the thickened disc is immersed.
* `Published3.FourManifold.exists_moebiusTube_add`: the two sheets are transverse.
-/

open Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published3.FourManifold

open Canon.Models.MobiusBand

/-- The covering of the Möbius band by the plane is smooth. -/
theorem contMDiff_bandCover : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ mk := fun p => by
  obtain ⟨k, -, hev⟩ := eventually_chart_mk (Quotient.out (mk p)).1 (p := p)
    (mem_chart_source (ℝ × ℝ) (mk p))
  refine contMDiffAt_iff.2 ⟨continuous_mk.continuousAt, ?_⟩
  simp only [mfld_simps, contDiffWithinAt_univ]
  exact (contDiff_deck k).contDiffAt.congr_of_eventuallyEq hev

/-- The differential of the covering keeps or reverses the second coordinate, as the preferred chart
does. -/
theorem exists_hasMFDerivAt_bandCover (p : ℝ × ℝ) :
    ∃ k : ℤ, chartAt (ℝ × ℝ) (mk p) (mk p) = deck k p ∧
      HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) mk p (lin k) := by
  obtain ⟨k, hk, hd⟩ := hasFDerivAt_chartAt_mk p
  exact ⟨k, hk, continuous_mk.continuousAt, hd.hasFDerivWithinAt⟩

/-- The thickened disc in the covering of the 4-manifold by `ℝ⁴`. -/
def moebiusLift (p : ℂ × ℂ) : (ℝ × ℝ) × ℝ × ℝ :=
  ((3 / 4 * p.1.re, p.1.im * (p.1.re + 2 / 3) - p.2.re * (2 / 3 - p.1.re)),
    (p.1.re * p.1.re + p.2.im, p.1.im * (2 / 3 - p.1.re) + p.2.re * (p.1.re + 2 / 3)))

/-- The disc that runs once around the Möbius band, with its normal planes. -/
def moebiusTube (p : ℂ × ℂ) : Band × ℝ × ℝ := (mk (moebiusLift p).1, (moebiusLift p).2)

/-- The two points of the disc `2 / 3` and `-2 / 3` go to the same point, and no other two. -/
theorem moebiusTube_eq_iff {x y : ℂ} (hx : ‖x‖ ≤ 1) (hne : x ≠ y) :
    moebiusTube (x, 0) = moebiusTube (y, 0) ↔
      x = (2 / 3 : ℝ) ∧ y = (-2 / 3 : ℝ) ∨ x = (-2 / 3 : ℝ) ∧ y = (2 / 3 : ℝ) := by
  simp only [moebiusTube, moebiusLift, Prod.mk.injEq, mk_eq_mk, deck, Complex.zero_re,
    Complex.zero_im, zero_mul, sub_zero, add_zero, Complex.ext_iff, Complex.ofReal_re,
    Complex.ofReal_im]
  constructor
  · rintro ⟨⟨n, h1, h2⟩, h3, h4⟩
    have hxr := abs_le.1 ((Complex.abs_re_le_norm x).trans hx)
    rcases mul_self_eq_mul_self_iff.1 h3 with h | h
    · refine absurd (Complex.ext h ?_) hne
      have hn : (n : ℝ) = 0 := by linarith
      rw [Int.cast_eq_zero.1 hn, zpow_zero, one_mul, ← h] at h2
      rw [← h] at h4
      linarith
    · have hn : (n : ℝ) = -(3 / 2) * x.re := by linarith
      have hn1 : (-2 : ℝ) < n := by linarith [hxr.2]
      have hn2 : (n : ℝ) < 2 := by linarith [hxr.1]
      have hn1' : -2 < n := by exact_mod_cast hn1
      have hn2' : n < 2 := by exact_mod_cast hn2
      obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      · left
        norm_num at hn h2
        have hx' : x.re = 2 / 3 := by linarith
        have hy' : y.re = -2 / 3 := by linarith
        rw [hx', hy'] at h2 h4
        refine ⟨⟨hx', ?_⟩, hy', ?_⟩ <;> linarith
      · refine absurd (Complex.ext ?_ ?_) hne
        · norm_num at hn
          linarith
        · norm_num at hn h2
          have hy' : y.re = 0 := by linarith
          rw [hn, hy'] at h2
          linarith
      · right
        norm_num at hn h2
        have hx' : x.re = -2 / 3 := by linarith
        have hy' : y.re = 2 / 3 := by linarith
        rw [hx', hy'] at h2 h4
        refine ⟨⟨hx', ?_⟩, hy', ?_⟩ <;> linarith
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact ⟨⟨-1, by rw [h1, h3]; norm_num, by rw [h2, h4]; norm_num⟩, by rw [h1, h3]; norm_num,
        by rw [h2, h4]; norm_num⟩
    · exact ⟨⟨1, by rw [h1, h3]; norm_num, by rw [h2, h4]; norm_num⟩, by rw [h1, h3]; norm_num,
        by rw [h2, h4]; norm_num⟩

/-- The lift of the thickened disc is smooth. -/
theorem contDiff_moebiusLift : ContDiff ℝ ∞ moebiusLift := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((contDiff_const.mul h1).prodMk ((h2.mul (h1.add contDiff_const)).sub
    (h3.mul (contDiff_const.sub h1)))).prodMk (((h1.mul h1).add h4).prodMk
      ((h2.mul (contDiff_const.sub h1)).add (h3.mul (h1.add contDiff_const))))

/-- The differential of the lift. -/
theorem fderiv_moebiusLift (p v : ℂ × ℂ) : fderiv ℝ moebiusLift p v =
    ((3 / 4 * v.1.re, (p.1.im + p.2.re) * v.1.re + (p.1.re + 2 / 3) * v.1.im -
        (2 / 3 - p.1.re) * v.2.re),
      (2 * p.1.re * v.1.re + v.2.im, (p.2.re - p.1.im) * v.1.re + (2 / 3 - p.1.re) * v.1.im +
        (p.1.re + 2 / 3) * v.2.re)) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => p.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℂ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : ℂ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h : HasFDerivAt moebiusLift _ p :=
    ((h1.const_mul (3 / 4)).prodMk ((h2.mul (h1.add_const (2 / 3))).sub
      (h3.mul (h1.const_sub (2 / 3))))).prodMk (((h1.mul h1).add h4).prodMk
        ((h2.mul (h1.const_sub (2 / 3))).add (h3.mul (h1.add_const (2 / 3)))))
  rw [h.fderiv]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The thickened disc is smooth. -/
theorem contMDiff_moebiusTube : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞
    moebiusTube :=
  (contMDiff_bandCover.comp (contDiff_fst.comp contDiff_moebiusLift).contMDiff).prodMk
    (contDiff_snd.comp contDiff_moebiusLift).contMDiff

/-- The differential of the thickened disc is that of the lift, up to a reflection. -/
theorem exists_mfderiv_moebiusTube (p : ℂ × ℂ) : ∃ k : ℤ,
    chartAt (ℝ × ℝ) (mk (moebiusLift p).1) (mk (moebiusLift p).1) = deck k (moebiusLift p).1 ∧
      ∀ v, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube p v =
        (lin k (fderiv ℝ moebiusLift p v).1, (fderiv ℝ moebiusLift p v).2) := by
  obtain ⟨k, hk, hd⟩ := exists_hasMFDerivAt_bandCover (moebiusLift p).1
  have h := (contDiff_moebiusLift.differentiable (by simp) p).hasFDerivAt
  have h1 := hd.comp p h.fst.hasMFDerivAt
  have h2 := h1.prodMk h.snd.hasMFDerivAt
  exact ⟨k, hk, fun v => congrArg (fun L => L v) h2.mfderiv⟩

/-- The thickened disc is immersed. -/
theorem bijective_mfderiv_moebiusTube (p : ℂ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube p) := by
  obtain ⟨k, -, hk⟩ := exists_mfderiv_moebiusTube p
  let L : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ) × ℝ × ℝ :=
    (show ℂ × ℂ →L[ℝ] (ℝ × ℝ) × ℝ × ℝ from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube p).toLinearMap
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have h0 : (lin k (fderiv ℝ moebiusLift p v).1, (fderiv ℝ moebiusLift p v).2) = 0 :=
      (hk v).symm.trans hv
    rw [fderiv_moebiusLift, lin_apply] at h0
    simp only [Prod.mk_eq_zero] at h0
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h0
    have h2' := (mul_eq_zero.1 h2).resolve_left (zpow_ne_zero k (by norm_num))
    have hr : v.1.re = 0 := by linarith
    rw [hr] at h2' h3 h4
    have hpos : 0 < (p.1.re + 2 / 3) ^ 2 + (2 / 3 - p.1.re) ^ 2 := by nlinarith [sq_nonneg p.1.re]
    have hi : v.1.im = 0 := by
      refine (mul_eq_zero.1 (?_ :
        ((p.1.re + 2 / 3) ^ 2 + (2 / 3 - p.1.re) ^ 2) * v.1.im = 0)).resolve_left hpos.ne'
      linear_combination (p.1.re + 2 / 3) * h2' + (2 / 3 - p.1.re) * h4
    have hr' : v.2.re = 0 := by
      refine (mul_eq_zero.1 (?_ :
        ((p.1.re + 2 / 3) ^ 2 + (2 / 3 - p.1.re) ^ 2) * v.2.re = 0)).resolve_left hpos.ne'
      linear_combination -(2 / 3 - p.1.re) * h2' + (p.1.re + 2 / 3) * h4
    exact Prod.ext (Complex.ext hr hi) (Complex.ext hr' (by simpa using h3))
  have hrank : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ ((ℝ × ℝ) × ℝ × ℝ) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- The two sheets at the double point are transverse. -/
theorem exists_moebiusTube_add {x y : ℂ}
    (h : x = (2 / 3 : ℝ) ∧ y = (-2 / 3 : ℝ) ∨ x = (-2 / 3 : ℝ) ∧ y = (2 / 3 : ℝ))
    (w : (ℝ × ℝ) × ℝ × ℝ) : ∃ u v : ℂ,
    (show (ℝ × ℝ) × ℝ × ℝ from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube (x, 0) (u, 0)) +
    (show (ℝ × ℝ) × ℝ × ℝ from
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube (y, 0) (v, 0)) = w := by
  have key : ∀ w : (ℝ × ℝ) × ℝ × ℝ, ∃ u v : ℂ,
      (show (ℝ × ℝ) × ℝ × ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube
        (((2 / 3 : ℝ) : ℂ), 0) (u, 0)) +
      (show (ℝ × ℝ) × ℝ × ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) moebiusTube
        (((-2 / 3 : ℝ) : ℂ), 0) (v, 0)) = w := fun w => by
    obtain ⟨k, -, hk⟩ := exists_mfderiv_moebiusTube (((2 / 3 : ℝ) : ℂ), 0)
    obtain ⟨l, -, hl⟩ := exists_mfderiv_moebiusTube (((-2 / 3 : ℝ) : ℂ), 0)
    refine ⟨⟨2 / 3 * w.1.1 + 3 / 8 * w.2.1, (-1) ^ k * (3 / 4 * w.1.2)⟩,
      ⟨2 / 3 * w.1.1 - 3 / 8 * w.2.1, 3 / 4 * w.2.2⟩, ?_⟩
    have hk2 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    refine (congrArg₂ (fun a b : (ℝ × ℝ) × ℝ × ℝ => a + b) (hk _) (hl _)).trans ?_
    rw [fderiv_moebiusLift, fderiv_moebiusLift, lin_apply, lin_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
        Complex.zero_im]
    · ring
    · linear_combination w.1.2 * hk2
    · ring
    · ring
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact key w
  · obtain ⟨u, v, huv⟩ := key w
    exact ⟨v, u, (add_comm _ _).trans huv⟩

/-- The thickenings of the two sheets induce opposite orientations at the double point. -/
theorem det_neg_of_moebiusTube {L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ}
    (hL : ∀ v, (show (ℝ × ℝ) × ℝ × ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        moebiusTube (((-2 / 3 : ℝ) : ℂ), 0) v) =
      (show (ℝ × ℝ) × ℝ × ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ))
        moebiusTube (((2 / 3 : ℝ) : ℂ), 0) (L v))) : LinearMap.det L < 0 := by
  obtain ⟨k, hk, hk'⟩ := exists_mfderiv_moebiusTube (((2 / 3 : ℝ) : ℂ), 0)
  obtain ⟨l, hl, hl'⟩ := exists_mfderiv_moebiusTube (((-2 / 3 : ℝ) : ℂ), 0)
  -- the two lifts differ by the glide reflection
  have hdeck : (moebiusLift (((-2 / 3 : ℝ) : ℂ), 0)).1 =
      deck (-1) (moebiusLift (((2 / 3 : ℝ) : ℂ), 0)).1 := by
    simp only [moebiusLift, deck, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
    norm_num
  have hkl : -1 + l = k := by
    refine deck_inj (p := (moebiusLift (((2 / 3 : ℝ) : ℂ), 0)).1) ?_
    rw [← deck_deck, ← hdeck, ← hk, ← hl, hdeck, ← mk_eq_mk.2 ⟨-1, rfl⟩]
  have hsign : (-1 : ℝ) ^ l = -(-1) ^ k := by
    rw [← hkl, zpow_add₀ (by norm_num)]
    norm_num
  have hne : (-1 : ℝ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  -- so the comparison map exchanges two coordinates, up to a shear
  have hL' : ∀ v, (L v).1.re = v.1.re ∧ (L v).1.im = v.2.re ∧ (L v).2.re = v.1.im ∧
      (L v).2.im = v.2.im - 8 / 3 * v.1.re := fun v => by
    have h : (lin l (fderiv ℝ moebiusLift (((-2 / 3 : ℝ) : ℂ), 0) v).1,
        (fderiv ℝ moebiusLift (((-2 / 3 : ℝ) : ℂ), 0) v).2) =
        (lin k (fderiv ℝ moebiusLift (((2 / 3 : ℝ) : ℂ), 0) (L v)).1,
          (fderiv ℝ moebiusLift (((2 / 3 : ℝ) : ℂ), 0) (L v)).2) :=
      (hl' v).symm.trans ((hL v).trans (hk' (L v)))
    rw [fderiv_moebiusLift, fderiv_moebiusLift, lin_apply, lin_apply, hsign] at h
    simp only [Prod.mk.injEq, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have h2' := mul_left_cancel₀ hne ((neg_mul_comm _ _).symm.trans h2)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let e : (ℂ × ℂ) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ × ℝ :=
    { toFun := fun v => ((v.1.re, v.2.im), (v.1.im, v.2.re))
      map_add' := fun v w => rfl
      map_smul' := fun a v => by simp
      invFun := fun w => (⟨w.1.1, w.2.1⟩, ⟨w.2.2, w.1.2⟩)
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have he : (e : ℂ × ℂ →ₗ[ℝ] (ℝ × ℝ) × ℝ × ℝ) ∘ₗ L ∘ₗ (e.symm : (ℝ × ℝ) × ℝ × ℝ →ₗ[ℝ] ℂ × ℂ) =
      LinearMap.prodMap
        (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1, 0; -(8 / 3), 1])
        (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![0, 1; 1, 0]) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hL' (e.symm w)
    rw [Matrix.toLin_finTwoProd, Matrix.toLin_finTwoProd]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact h1.trans (by simp [e])
    · exact h4.trans (by simp [e]; ring)
    · exact h2.trans (by simp [e])
    · exact h3.trans (by simp [e])
  rw [← LinearMap.det_conj L e, he, LinearMap.det_prodMap, LinearMap.det_toLin, LinearMap.det_toLin,
    Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  norm_num

end Published3.FourManifold
