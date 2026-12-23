/-
The skeins of the thickened Clifford torus in the skein module of the sphere.
-/
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Skein.MeridianOperator.TubeIndependence
import Canon.Lemmas.Skein.PeripheralAction.EmptyValue
import Canon.Lemmas.Skein.SurgeryFilling.Collar
import Canon.Lemmas.Skein.UnknotComplement.PositiveCollar
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.Gaussian

/-!
# The thickened Clifford torus

`ConjectureProofs.DAHA.cliffordMap` places the thickened torus around the Clifford torus of the
sphere, through the shell of a standard solid torus. The image of an element of the skein algebra
of the torus in the sphere is its value in the Laurent model of the solid torus.

## Main results

* `ConjectureProofs.DAHA.map_cliffordMap`.
-/

open Set Function Metric Skein Skein.QuantumTorus Skein.LaurentModel Polynomial Knot.SphereTube
open scoped Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The conjugate of the standard tube of the great circle; its collar serves the orientation of
the sphere. -/
def unknotTube : Knot.Tube greatCircle := (tube 0).conj

/-- The collar of the conjugate standard tube is an end collar for the orientation of the sphere. -/
theorem isCollarOfEnd_unknotTube :
    IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement)
      (tubeCollar unknotTube) :=
  (tube 0).isCollarOfEnd_tubeCollar_conj
    ((Knot.Tube.preservesOrientation_sphere_iff _).2 fun i x => frameDet_tube_pos 0 i x)

/-- The thickened torus around the Clifford torus, which is its level `0`: the first circle runs
along the great circle `w = 0` and the second one around it. -/
def cliffordMap (p : (Circle × Circle) × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  tubeFill unknotTube (Real.exp (-(-Real.log √2))) (Lens.shell p)

/-- The thickened Clifford torus is smooth. -/
theorem contMDiff_cliffordMap :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cliffordMap :=
  (contMDiff_tubeFill _ _).comp Lens.contMDiff_shell

/-- The thickened Clifford torus is injective. -/
theorem injective_cliffordMap : Injective cliffordMap :=
  (injective_tubeFill _ (Real.exp_pos _)).comp Lens.injective_shell

/-- The thickened Clifford torus preserves orientation. -/
theorem preserves_cliffordMap :
    (thickenedOrientation Surface.torusOrientation).Preserves (Manifold.sphereOrientation 3)
      cliffordMap := fun x =>
  (preserves_tubeFill _ isCollarOfEnd_unknotTube _ _).comp (Lens.preserves_shell x)
    ((contMDiff_tubeFill _ _).mdifferentiableAt (by simp))
    (Lens.contMDiff_shell.mdifferentiableAt (by simp))

/-- The filling maps of a tube depend smoothly on the logarithm of the radius. -/
theorem contMDiff_tubeFill_family {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun q : ℝ × ((Circle × ℝ) × ℝ) => tubeFill unknotTube (Real.exp (-r q.1)) q.2 := by
  rintro ⟨w₀, ⟨l₀, u₀⟩, v₀⟩
  have h : (fun q : ℝ × ((Circle × ℝ) × ℝ) => tubeFill unknotTube (Real.exp (-r q.1)) q.2) =
      unknotTube 0 ∘ fun q => (-Manifold.circleSection l₀ q.2.1.1,
        Real.exp (-r q.1) • discPoint 1 q.2.1.2 q.2.2) := by
    funext q
    conv_lhs => rw [show q.2 = ((Circle.exp (Manifold.circleSection l₀ q.2.1.1), q.2.1.2), q.2.2) by
      rw [Manifold.circleExp_circleSection]]
    rw [tubeFill_exp, discPoint, comp_apply, discPoint, smul_smul, one_mul]
  rw [h]
  have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.exp (-r q.1) • discPoint 1 q.2.1 q.2.2 :=
    ((hr.comp contDiff_fst).neg.exp).smul ((contDiff_discPoint 1).comp contDiff_snd)
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℂ)) (g := unknotTube 0) (x := (w₀, (l₀, u₀), v₀))
    ((unknotTube.contMDiff_self 0) _)
    ((ContMDiffAt.comp (x := (w₀, (l₀, u₀), v₀)) (Manifold.contMDiffAt_circleSection l₀)
      (contMDiffAt_fst.comp _ (contMDiffAt_fst.comp _ contMDiffAt_snd))).neg.prodMk_space
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (g := fun q : ℝ × ℝ × ℝ =>
          Real.exp (-r q.1) • discPoint 1 q.2.1 q.2.2)
        (f := fun q : ℝ × ((Circle × ℝ) × ℝ) => (q.1, q.2.1.2, q.2.2))
        (x := (w₀, (l₀, u₀), v₀)) (hp.contMDiff _)
        (contMDiffAt_fst.prodMk_space
          ((contMDiffAt_snd.comp _ (contMDiffAt_fst.comp _ contMDiffAt_snd)).prodMk_space
            (contMDiffAt_snd.comp _ contMDiffAt_snd)))))

/-- The longitude of the unknot acts on the empty skein as the value of a trivial loop. -/
theorem collarAction_unknot_longitude_empty (A : ℂˣ) (P : ℂ[X]) :
    collarAction isCollarOfEnd_unknotTube ℂ A (aeval (torusThreaded ℂ A (0, 1)) P)
        (KnotSkeinModule.empty greatCircle ℂ A) =
      P.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) • KnotSkeinModule.empty greatCircle ℂ A := by
  obtain ⟨T, hT, hc, hval⟩ := UnknotComplement.exists_positive_collar_values
  have hz : unknotTube.IsZeroFramed :=
    (Knot.Tube.isZeroFramed_conj_iff _).2 ((tube_isZeroFramed_iff 0).2 rfl)
  have e : collarAction hc ℂ A = collarAction isCollarOfEnd_unknotTube ℂ A :=
    collarAction_eq_of_isZeroFramed hT hz hc isCollarOfEnd_unknotTube ℂ A
  have h01 : collarAction isCollarOfEnd_unknotTube ℂ A (torusThreaded ℂ A (0, 1))
      (KnotSkeinModule.empty greatCircle ℂ A) =
      (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) • KnotSkeinModule.empty greatCircle ℂ A :=
    (LinearMap.congr_fun (AlgHom.congr_fun e (torusThreaded ℂ A (0, 1))) _).symm.trans
      ((hval ℂ A).1.trans (neg_smul _ _).symm)
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial k r =>
    have hk : (collarAction isCollarOfEnd_unknotTube ℂ A (torusThreaded ℂ A (0, 1)) ^ k)
        (KnotSkeinModule.empty greatCircle ℂ A) =
        (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ k • KnotSkeinModule.empty greatCircle ℂ A := by
      induction k with
      | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h01, smul_smul, ← pow_succ]
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, map_pow, LinearMap.smul_apply, hk,
      eval_monomial, smul_smul]

/-- The image in the sphere of a polynomial in the core of a standard solid torus. -/
theorem map_tubeFill_unknot_aeval (A : ℂˣ) (P : ℂ[X]) (ℓ : ℝ) :
    SkeinModule.map (thickenedOrientation annulusOrientation) (Manifold.sphereOrientation 3) ℂ A
        (tubeFill unknotTube (Real.exp (-ℓ)))
        (solidTorusPush ℂ A (aeval (torusThreaded ℂ A (1, 0)) P)) =
      P.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) ℂ A ∅ := by
  -- the radius does not matter
  have hrad : SkeinModule.map (thickenedOrientation annulusOrientation)
        (Manifold.sphereOrientation 3) ℂ A (tubeFill unknotTube (Real.exp (-ℓ))) =
      SkeinModule.map (thickenedOrientation annulusOrientation) (Manifold.sphereOrientation 3) ℂ A
        (tubeFill unknotTube (Real.exp (-1))) := by
    let G : ℝ → (Circle × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
      tubeFill unknotTube (Real.exp (-((1 - u) * ℓ + u * 1)))
    have hG : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
        fun q : ℝ × ((Circle × ℝ) × ℝ) => G q.1 q.2 :=
      contMDiff_tubeFill_family (r := fun u => (1 - u) * ℓ + u * 1) (by fun_prop)
    have e := SkeinModule.map_eq_of_family (R := ℂ) (A := A) (G := G)
      (o := thickenedOrientation annulusOrientation) (o' := Manifold.sphereOrientation 3) hG
      (fun u _ => injective_tubeFill _ (Real.exp_pos _))
      (fun u _ => preserves_tubeFill _ isCollarOfEnd_unknotTube _)
    simp only [G, sub_zero, sub_self, zero_mul, one_mul, add_zero, zero_add] at e
    exact e
  rw [hrad, ← map_gluing_aeval_longitude,
    ← inclusion_collarAction_mk_empty isCollarOfEnd_unknotTube ℂ A le_rfl,
    collarAction_unknot_longitude_empty, map_smul]
  congr 1
  exact SkeinModule.map_mk (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    ((Manifold.sphereOrientation 3).restrictOpens_preserves _) ∅ |>.trans
      (congrArg _ (FramedLink.map_empty _))

/-- The value of `S_c` at the value of a trivial loop. -/
theorem sphereValue_anti (A : ℂˣ) (hA : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0) (c : ℕ) :
    sphereValue A (anti ((c : ℤ) + 1)) =
      (Chebyshev.S ℂ (c : ℤ)).eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  have hv : ∀ k : ℤ, sphereValue A (anti k) =
      (-1) ^ (k - 1) * (((A ^ (2 * k) : ℂˣ) : ℂ) - ((A ^ (-(2 * k)) : ℂˣ) : ℂ)) /
        ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := fun k => by
    have h : (-1 : ℂ) ^ (-k - 1) = (-1) ^ (k - 1) := by
      rw [show -k - 1 = -(k + 1) by ring, zpow_neg, ← inv_zpow, inv_neg, inv_one,
        show k + 1 = k - 1 + 2 by ring, zpow_add₀ (by norm_num)]
      norm_num
    simp only [anti, map_sub, sphereValue, Finsupp.linearCombination_single, one_smul,
      Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, h, mul_neg]
    ring
  induction c using Nat.twoStepInduction with
  | zero =>
    rw [hv, Nat.cast_zero, Chebyshev.S_zero, eval_one, div_eq_one_iff_eq hA]
    simp [zpow_ofNat]
  | one =>
    rw [hv, Nat.cast_one, Chebyshev.S_one, eval_X, div_eq_iff hA]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
    norm_num [zpow_ofNat]
    ring
  | more c ih₀ ih₁ =>
    rw [show ((c + 2 : ℕ) : ℤ) = (c : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, eval_sub,
      eval_mul, eval_X, show ((c : ℤ) + 1) = ((c + 1 : ℕ) : ℤ) by push_cast; ring, ← ih₁, ← ih₀,
      hv, hv, hv]
    push_cast
    simp only [mul_add, neg_add,
      zpow_add₀ A.ne_zero, add_sub_cancel_right, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
    norm_num [zpow_ofNat]
    field_simp
    ring

/-- **The skeins of the thickened Clifford torus in the sphere** have their values in the Laurent
model. -/
theorem map_cliffordMap (A : ℂˣ) (hA : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0)
    (x : SkeinAlgebra Surface.torusOrientation ℂ A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) (Manifold.sphereOrientation 3)
        ℂ A cliffordMap x =
      sphereValue A (toLaurent A (torusIdentification ℂ A x)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) ℂ A ∅ := by
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein ℂ A (torusIdentification ℂ A)
    (torusIdentification_torusThreaded ℂ A)
  set f := (SkeinModule.map (thickenedOrientation annulusOrientation)
    (Manifold.sphereOrientation 3) ℂ A
      (tubeFill unknotTube (Real.exp (-(-Real.log √2))))).comp Φ.toLinearMap
  set g := ((sphereValue A).comp (solidTorusToLaurent ℂ A)).smulRight
    (SkeinModule.mk (Manifold.sphereOrientation 3) ℂ A ∅)
  have hfg : f = g := LinearMap.ext_on_range
    (span_solidTorusClass_aeval_chebyshevS ℂ A) fun c => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← torusIdentification_torusThreaded ℂ A 1 0,
      ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom]
    refine (congrArg _ (hΦ _)).trans ?_
    refine (map_tubeFill_unknot_aeval A _ _).trans ?_
    rw [LinearMap.smulRight_apply, LinearMap.comp_apply, solidTorusToLaurent_class,
      ← AlgEquiv.coe_toAlgHom, ← Polynomial.aeval_algHom_apply, AlgEquiv.coe_toAlgHom,
      torusIdentification_torusThreaded, toLaurent_aeval_chebyshevS, sphereValue_anti A hA]
  have h := LinearMap.congr_fun hfg (SolidTorusSkein.mk ℂ A (torusIdentification ℂ A x))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hΦ, ← LinearMap.comp_apply,
    ← SkeinModule.map_comp (contMDiff_tubeFill _ _) (injective_tubeFill _ (Real.exp_pos _))
      (preserves_tubeFill _ isCollarOfEnd_unknotTube _) Lens.contMDiff_shell Lens.injective_shell
      Lens.preserves_shell] at h
  exact h

end ConjectureProofs.DAHA

end
