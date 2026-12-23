/-
The band inside an embedded annulus, with the twist of the annulus as its twist.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Lemmas.Manifold.CircleExp

/-!
# The band of an embedded annulus

In the coordinates `(u, v) ↦ (exp 2πiu, σ v)`, with `σ` increasing from the line into `(0, 1)`
and `σ v = 1/2 + v/3` for `|v| ≤ 1/2`, the inside of an embedded annulus is a band, and the twist
of the annulus is the twist along it.

## Main results

* `StableMappingClass.exists_annulusBand`: the band and the twist.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace StableMappingClass

open Surface (diffeoGroup)

variable {σ : ℝ → ℝ}

/-- The differential of the coordinates of the open annulus is injective. -/
private theorem injective_mfderiv_coords (hσ : ContDiff ℝ ∞ σ) (hσd : ∀ v, 0 < deriv σ v)
    (hσI : ∀ v, σ v ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) (fun q : ℝ × ℝ =>
      (Circle.exp (2 * Real.pi * q.1), projIcc 0 1 zero_le_one (σ q.2))) q) := by
  let A : Circle × Icc (0 : ℝ) 1 → Circle × ℝ := Prod.map id Subtype.val
  let c : ℝ × ℝ → Circle × Icc (0 : ℝ) 1 := fun q =>
    (Circle.exp (2 * Real.pi * q.1), projIcc 0 1 zero_le_one (σ q.2))
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ c :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
      ((contMDiffOn_projIcc (n := ∞)).comp_contMDiff (hσ.comp contDiff_snd).contMDiff
        fun q => Ioo_subset_Icc_self (hσI q.2))
  have hA : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ A :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  let f : ℝ → Circle := fun u => Circle.exp (2 * Real.pi * u)
  have hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ f :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hcomp : A ∘ c = Prod.map f σ := funext fun r =>
    Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hσI r.2))))
  have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (A ∘ c) q) := by
    rw [hcomp, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      mfderiv_prodMap (hf.mdifferentiableAt (by simp))
        (hσ.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    refine Injective.prodMap ((Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞)
      Real.two_pi_pos.ne' q.1).bijective_mfderiv (by simp)).1 ?_
    rw [mfderiv_eq_fderiv]
    exact fun (v w : ℝ) hvw => by
      have h : v • deriv σ q.2 = w • deriv σ q.2 := by
        rw [← fderiv_apply_one_eq_deriv, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul,
          mul_one, mul_one]
        exact hvw
      exact mul_right_cancel₀ (hσd q.2).ne' h
  rw [mfderiv_comp q (hA.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))] at hi
  exact fun v w hvw => hi (congrArg (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) A (c q)) hvw)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The band of an embedded annulus.**  An embedded annulus off the boundary contains a band,
with the same middle circle, along which the twist of the annulus is the twist. -/
theorem exists_annulusBand (o : Manifold.Orientation (𝓡∂ 2) S)
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p)) :
    ∃ (σ : ℝ → ℝ) (β : ℝ × ℝ → S) (f : diffeoGroup o (∅ : Set S)),
      Continuous σ ∧ StrictMono σ ∧ (∀ v, σ v ∈ Ioo (0 : ℝ) 1) ∧
      (∀ v ∈ Icc (-(1 / 2) : ℝ) (1 / 2), σ v = 1 / 2 + v / 3) ∧
      (∀ q, β q = e (Circle.exp (2 * Real.pi * q.1), projIcc 0 1 zero_le_one (σ q.2))) ∧
      Canon.IsAnnularBand (𝓡∂ 2) β ∧
      (∀ z, (f : S ≃ₜ S) z = Canon.Band.twist β 1 z) ∧
      (∀ p, (f : S ≃ₜ S) (e p) = e (Surface.AnnulusTwist.twist 1 p)) ∧
      ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x := by
  obtain ⟨σ, hσ, hσd, hσI, hσm⟩ := Surface.exists_height
  obtain ⟨f, hfe, hfo⟩ :=
    Surface.AnnulusExtension.exists_twist o he hsm hbij (P := ∅) (disjoint_empty _)
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσd
  let c : ℝ × ℝ → Circle × Icc (0 : ℝ) 1 := fun q =>
    (Circle.exp (2 * Real.pi * q.1), projIcc 0 1 zero_le_one (σ q.2))
  have hval : ∀ q, ((c q).2 : ℝ) = σ q.2 := fun q =>
    congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hσI q.2)))
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ c :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
      ((contMDiffOn_projIcc (n := ∞)).comp_contMDiff (hσ.comp contDiff_snd).contMDiff
        fun q => Ioo_subset_Icc_self (hσI q.2))
  have hb : Canon.IsAnnularBand (𝓡∂ 2) (e ∘ c) := by
    refine ⟨hsm.comp hc, fun x s => congrArg e (Prod.ext ?_ rfl), fun p q h => ?_, fun q => ?_⟩
    · show Circle.exp (2 * Real.pi * (x + 1)) = Circle.exp (2 * Real.pi * x)
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · refine ⟨hmono.injective ((hval p).symm.trans
        ((congrArg (fun z => ((z.2 : Icc (0 : ℝ) 1) : ℝ)) (he h)).trans (hval q))), ?_⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (he h))
      refine ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
      push_cast
      linear_combination -hm
    · have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (e ∘ c) q) := by
        rw [mfderiv_comp q (hsm.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
        exact (hbij _).1.comp (injective_mfderiv_coords hσ hσd hσI q)
      refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_
        (f := ((show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (e ∘ c) q) : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 hi⟩
      simp
  have hstep : ∀ v, Surface.AnnulusTwist.profile (σ v) = Canon.Band.step v := fun v => by
    rcases lt_or_ge v (-(1 / 2)) with h | h
    · have := hmono h
      rw [hσm _ ⟨le_rfl, by norm_num⟩] at this
      rw [Surface.AnnulusTwist.profile_of_le (by linarith), Canon.Band.step,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
    rcases lt_or_ge (1 / 2) v with h' | h'
    · have := hmono h'
      rw [hσm _ ⟨by norm_num, le_rfl⟩] at this
      rw [Surface.AnnulusTwist.profile_of_ge (by linarith), Canon.Band.step,
        Real.smoothTransition.one_of_one_le (by linarith)]
    · rw [hσm v ⟨h, h'⟩, Surface.AnnulusTwist.profile, Canon.Band.step]
      ring_nf
  refine ⟨σ, e ∘ c, f, hσ.continuous, hmono, hσI, hσm, fun _ => rfl, hb, fun z => ?_, hfe, hfo⟩
  by_cases hz : z ∈ range (e ∘ c)
  · obtain ⟨q, rfl⟩ := hz
    rw [Canon.Band.twist_apply hb, comp_apply, hfe, Surface.AnnulusTwist.twist_apply, hval, hstep]
    refine congrArg e (Prod.ext ?_ rfl)
    show Circle.exp (2 * Real.pi * q.1) * Circle.exp (2 * Real.pi * 1 * Canon.Band.step q.2) =
      Circle.exp (2 * Real.pi * (q.1 + ((1 : ℤ) : ℝ) * Canon.Band.step q.2))
    rw [← Circle.exp_add]
    congr 1
    push_cast
    ring
  · rw [Canon.Band.twist_of_notMem hz]
    by_cases hz' : z ∈ range e
    · obtain ⟨⟨w, t⟩, rfl⟩ := hz'
      have ht : (t : ℝ) < 1 / 3 ∨ 2 / 3 < (t : ℝ) := by
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨u, hu⟩ := Circle.exp_surjective w
        refine hz ⟨(u / (2 * Real.pi), 3 * ((t : ℝ) - 1 / 2)), congrArg e (Prod.ext ?_ ?_)⟩
        · show Circle.exp (2 * Real.pi * (u / (2 * Real.pi))) = w
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]
        · refine Subtype.ext ((hval _).trans ?_)
          rw [hσm _ ⟨by linarith, by linarith⟩]
          ring
      rw [hfe, Surface.AnnulusTwist.twist_apply]
      refine congrArg e (Prod.ext ?_ rfl)
      rcases ht with ht | ht
      · rw [Surface.AnnulusTwist.profile_of_le ht.le]; simp
      · rw [Surface.AnnulusTwist.profile_of_ge ht.le]; simp
    · exact hfo z hz'

end StableMappingClass
