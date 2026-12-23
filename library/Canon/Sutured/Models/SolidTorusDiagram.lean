/-
The sutured solid torus has a diagram without circles.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Admissible
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.Models.SolidTorusSpinc

/-!
# A diagram without circles of the sutured solid torus

The meridian discs of the solid torus are vertical sections of the ball, so the height of the ball,
read on them, increases along the field with the standard coordinates and has no critical point.
The solid torus with two longitudinal sutures is thus a product, with a diagram without circles.

## Main results

* `Sutured.SolidTorusExample.exists_balancedDiagram_size_zero`: such a diagram exists.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.SolidTorusExample

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane of a vertical section, as a linear map. -/
def sectionMap : E2 →L[ℝ] E3 :=
  (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

/-- The point of the section under coordinates of a disc. -/
theorem sectionMap_apply (w : E2) : sectionMap w = !₂[w 0, 0, w 1] := by
  ext i
  fin_cases i <;> simp [sectionMap]

/-- The section keeps norms. -/
theorem norm_sectionMap (w : E2) : ‖sectionMap w‖ = ‖w‖ := by
  rw [sectionMap_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

/-- The point of the ball under a point of the solid torus. -/
def sectionBall (p : Manifold3.SolidTorus) : ClosedBall 3 :=
  ClosedBall.mk (sectionMap (Manifold3.SolidTorus.disc p).val)
    ((norm_sectionMap _).trans_le (Manifold3.SolidTorus.disc p).norm_val_le)

/-- The underlying point. -/
theorem val_sectionBall (p : Manifold3.SolidTorus) :
    (sectionBall p).val = sectionMap (Manifold3.SolidTorus.disc p).val := rfl

/-- The section is smooth. -/
theorem contMDiff_sectionBall : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ sectionBall :=
  ClosedBall.contMDiff_mk (sectionMap.contDiff.comp_contMDiff contMDiff_discVal) _

/-- The height of the solid torus. -/
def height (p : Manifold3.SolidTorus) : ℝ := Test.ballHeight (sectionBall p)

/-- The smooth field with the standard coordinates. -/
def flow : ∀ p : Manifold3.SolidTorus, TangentSpace (𝓡∂ 3) p := fieldOf upward

/-- The standard coordinates are smooth. -/
theorem contDiff_upward : ContDiff ℝ ∞ upward := by
  have h : ∀ i, ContDiff ℝ ∞ fun w : E2 => w i := fun i =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff
  have hw : ContDiff ℝ ∞ weight :=
    contDiff_const.sub (expNegInvGlue.contDiff.comp (((h 1).pow 2).sub contDiff_const))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [upward] using ((hw.mul (h 1)).mul (h 0)).neg
  · simpa [upward] using contDiff_const (c := (0 : ℝ))
  · simpa [upward] using contDiff_const.sub (hw.mul ((h 1).pow 2))

/-- The field is smooth. -/
theorem contMDiff_flow :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, flow p⟩ : TangentBundle (𝓡∂ 3) Manifold3.SolidTorus)) := by
  have h2 : ContDiff ℝ ∞ fun q : ℂ × E3 => turned q.1 q.2 := by
    have hre : ContDiff ℝ ∞ fun q : ℂ × E3 => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun q : ℂ × E3 => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have hc : ∀ i, ContDiff ℝ ∞ fun q : ℂ × E3 => q.2 i := fun i =>
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [turned] using (hre.mul (hc 0)).sub (him.mul (hc 1))
    · simpa [turned] using (him.mul (hc 0)).add (hre.mul (hc 1))
    · simpa [turned] using hc 2
  exact Manifold.contMDiff_totalSpaceMk_symm_mvfderiv contMDiff_immersion derivEquiv
    (fun _ _ => rfl) (h2.comp_contMDiff (contMDiff_angleCoe.prodMk_space
      (contDiff_upward.comp_contMDiff contMDiff_discVal)))

/-- The field has no zero. -/
theorem flow_ne_zero (p : Manifold3.SolidTorus) : flow p ≠ 0 :=
  fieldOf_ne_zero (fun w hw h => (upward_apply_two_pos hw).ne' (by rw [h]; rfl)) p

/-- The section carries the field to the field of the ball. -/
theorem mfderiv_sectionBall_flow (p : Manifold3.SolidTorus) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) sectionBall p (flow p) = Test.ballFlow (sectionBall p) := by
  set w := (Manifold3.SolidTorus.disc p).val with hw
  set z := (Manifold3.SolidTorus.angle p : ℂ) with hz
  set C := upward w with hC
  set u := immersion p with hu
  have hzz : z.re ^ 2 + z.im ^ 2 = 1 := re_sq_add_im_sq (Manifold3.SolidTorus.angle p)
  have hpos := two_add_pos p
  have hu3 : u = !₂[(2 + w 0) * z.re, (2 + w 0) * z.im, w 1] := rfl
  apply (ClosedBall.bijective_mvfderiv_val (sectionBall p)).1
  rw [Test.mvfderiv_val_ballFlow]
  have hs := (contMDiff_sectionBall p).mdifferentiableAt (by simp)
  have hv := (ClosedBall.contMDiff_val (n := 3) (sectionBall p)).mdifferentiableAt (by simp)
  refine (congrArg (fun L => L (flow p)) (mvfderiv_comp_mfderiv (x := p) hv hs)).symm.trans ?_
  have e : (ClosedBall.val : ClosedBall 3 → E3) ∘ sectionBall = (sectionMap ∘ discBack) ∘ immersion := by
    funext q
    exact congrArg sectionMap (discBack_immersion q).symm
  have hd : DifferentiableAt ℝ (sectionMap ∘ discBack) u :=
    sectionMap.differentiableAt.comp u (differentiableAt_back p).2
  show mvfderiv (𝓡∂ 3) (ClosedBall.val ∘ sectionBall) p (flow p) = _
  rw [e]
  simp only [mvfderiv]
  rw [mfderiv_comp p hd.mdifferentiableAt ((contMDiff_immersion p).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  show fderiv ℝ (sectionMap ∘ discBack) u (derivEquiv p (fieldOf upward p)) = _
  rw [show derivEquiv p (fieldOf upward p) = turned z C from (derivEquiv p).apply_symm_apply _,
    ← hd.lineDeriv_eq_fderiv]
  refine (HasLineDerivAt.lineDeriv (v := turned z C) (f' := sectionMap !₂[C 0, C 2]) ?_).trans ?_
  · have hev : (fun t : ℝ => (sectionMap ∘ discBack) (u + t • turned z C)) =ᶠ[𝓝 0]
        fun t : ℝ => sectionMap w + t • sectionMap !₂[C 0, C 2] := by
      have hc1 : C 1 = 0 := by simp [hC, upward]
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < 2 + w 0 + t * C 0 :=
        continuousAt_const.eventually_lt (g := fun t : ℝ => 2 + w 0 + t * C 0)
          (by fun_prop) (by simpa using hpos)
      filter_upwards [hnear] with t ht
      have hr : radius (u + t • turned z C) = 2 + w 0 + t * C 0 := by
        rw [radius, show (u + t • turned z C) 0 ^ 2 + (u + t • turned z C) 1 ^ 2 =
            (2 + w 0 + t * C 0) ^ 2 by
          simp [hu3, turned, hc1]
          linear_combination (2 + w 0 + t * C 0) ^ 2 * hzz, Real.sqrt_sq ht.le]
      have hd' : discBack (u + t • turned z C) = w + t • !₂[C 0, C 2] := by
        ext i
        fin_cases i
        · simp [discBack, hr]; ring
        · simp [discBack, hu3, turned]
      show sectionMap (discBack _) = _
      rw [hd', map_add, map_smul]
    have h1 : HasDerivAt (fun t : ℝ => sectionMap w + t • sectionMap !₂[C 0, C 2])
        (sectionMap !₂[C 0, C 2]) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (sectionMap !₂[C 0, C 2])).const_add (sectionMap w)
    exact h1.congr_of_eventuallyEq hev
  · rw [val_sectionBall, sectionMap_apply, sectionMap_apply]
    ext i
    fin_cases i <;> simp [hC, hw, upward, Test.ambientFlow, Test.radialWeight, weight] <;> ring

/-- The height increases along the field except over the edges of the annuli. -/
theorem isGradientLike_flow :
    IsGradientLike sutured (d := 0) flow height Fin.elim0 Fin.elim0 := by
  have hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height :=
    Test.contMDiff_ballHeight.comp contMDiff_sectionBall
  have hball := Test.isGradientLike_ball.2.2.2.2.2.2.1
  have hcap : ∀ p : Manifold3.SolidTorus,
      (p ∈ sutured.rPlus → sectionBall p ∈ Test.ballSutured.rPlus) ∧
        (p ∈ sutured.rMinus → sectionBall p ∈ Test.ballSutured.rMinus) := by
    intro p
    refine ⟨fun hp => ⟨(norm_sectionMap _).trans hp.1, ?_⟩,
      fun hp => ⟨(norm_sectionMap _).trans hp.1, ?_⟩⟩ <;>
    · have := hp.2
      simpa [val_sectionBall, sectionMap_apply] using this
  refine ⟨contMDiff_flow, hsmooth, ⟨fun i => i.elim0, fun i => i.elim0, by simp [Set.range_eq_empty]⟩,
    fun p => by simp [flow_ne_zero p], fun i => i.elim0, fun i => i.elim0,
    ⟨fun p => hball.1 _, fun p hp => hball.2.1 _ ((hcap p).2 hp),
      fun p hp => hball.2.2.1 _ ((hcap p).1 hp), fun i z => ?_⟩, fun p hp _ => ?_, fun p => ?_⟩
  · rw [height, Test.ballHeight_eq_zero_iff, val_sectionBall, sectionMap_apply]
    simp [SuturedManifold.suture, sutured, band, sidePoint]
  · have h1 := mfderiv_comp p ((Test.contMDiff_ballHeight _).mdifferentiableAt (by simp))
      ((contMDiff_sectionBall p).mdifferentiableAt (by simp))
    refine lt_of_lt_of_eq ?_ (congrArg (fun L => L (flow p)) h1).symm
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) Test.ballHeight (sectionBall p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) sectionBall p (flow p)))
    rw [mfderiv_sectionBall_flow]
    refine Test.mfderiv_ballHeight_ballFlow_pos _ fun hn h2 => hp ?_
    rw [val_sectionBall, norm_sectionMap] at hn
    rw [val_sectionBall, sectionMap_apply] at h2
    simp at h2
    obtain ⟨i, ⟨c, t⟩, ht, rfl⟩ := exists_band_eq hn (abs_le_of_sq_le_sq (by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; linarith) (by positivity))
    have hw1 : (Manifold3.SolidTorus.disc (band i (c, t))).val 1 = t * scale t := by
      simp [disc_band, sidePoint]
    rw [hw1, mul_pow] at h2
    have hs := scale_sq t
    have h3 : t ^ 2 = 1 := by
      have : scale t ^ 2 = 1 / 2 := by linarith
      rw [this] at h2
      linarith
    rcases sq_eq_one_iff.1 h3 with rfl | rfl
    exacts [⟨i, c, Or.inr rfl⟩, ⟨i, c, Or.inl rfl⟩]
  · exact fieldOf_boundary_values (fun w _ => rfl) p

/-- The solid torus with two longitudinal sutures has a diagram without circles, with a surface. -/
theorem exists_balancedDiagram_size_zero :
    ∃ D : BalancedDiagram sutured, D.size = 0 ∧ Nonempty D.Surface := by
  obtain ⟨D, hD, -⟩ := isGradientLike_flow.exists_admissibleDiagram rfl isBalanced_sutured.2.2
    (α := -1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (fun i => i.elim0) (fun j => j.elim0)
  exact ⟨D, hD, Test.nonempty_surface_of_suture (by norm_num [sutured]) D⟩

end Sutured.SolidTorusExample
