/-
Tests of the linear maps of the punctured solid torus.
-/
import Canon.Published3.Manifold3.PuncturedSolidTorus
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Manifold3.TorusBundle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests of the linear maps of the punctured solid torus

* The formula in polar coordinates; the radius is kept.
* The identity matrix and products of matrices; a matrix of determinant `1` or `-1` gives a
  homeomorphism, which on each torus of constant radius is the automorphism
  `Manifold3.torusAutomorphism`.
* Examples: the exchange of the two factors, the twist, and a map that is not injective.
* The map extends continuously over the core exactly if the meridian goes to a multiple of itself.
* In a Dehn surgery the new meridian is glued to the image of the meridian, a curve of the slope
  given by the second column of the matrix.
-/

namespace Published3.PuncturedSolidTorus

/-- The point `(u, r v)` of the punctured solid torus. -/
noncomputable def polar (u v : Circle) (r : ℝ) (hr : 0 < r) : PuncturedSolidTorus :=
  ⟨(u, r * v), mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') v.coe_ne_zero⟩

/-- Every point of the punctured solid torus has polar coordinates. -/
theorem exists_eq_polar (x : PuncturedSolidTorus) : ∃ u v r, ∃ hr : 0 < r, x = polar u v r hr := by
  refine ⟨x.1.1, Circle.exp x.1.2.arg, ‖x.1.2‖, norm_pos_iff.2 x.2, Subtype.ext (Prod.ext rfl ?_)⟩
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- **The formula in polar coordinates.** -/
theorem linearMap_polar (A : Matrix (Fin 2) (Fin 2) ℤ) (u v : Circle) (r : ℝ) (hr : 0 < r) :
    linearMap A (polar u v r hr) =
      polar (u ^ A 0 0 * v ^ A 0 1) (u ^ A 1 0 * v ^ A 1 1) r hr := by
  have h1 : Circle.exp ((r : ℂ) * v).arg = v := by
    rw [Complex.arg_real_mul _ hr, Circle.exp_arg]
  have h2 : ‖(r : ℂ) * v‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  refine Subtype.ext ?_
  show ((Torus.linMap _ _ _ _ (u, Circle.exp ((r : ℂ) * v).arg)).1,
    (‖(r : ℂ) * v‖ : ℂ) * (Torus.linMap _ _ _ _ (u, Circle.exp ((r : ℂ) * v).arg)).2) = _
  rw [h1, h2]
  rfl

/-- The radius is kept. -/
theorem norm_linearMap (A : Matrix (Fin 2) (Fin 2) ℤ) (x : PuncturedSolidTorus) :
    ‖(linearMap A x).1.2‖ = ‖x.1.2‖ := by
  show ‖(‖x.1.2‖ : ℂ) * _‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

/-- The identity matrix gives the identity. -/
theorem linearMap_one (x : PuncturedSolidTorus) : linearMap 1 x = x := by
  obtain ⟨u, v, r, hr, rfl⟩ := exists_eq_polar x
  rw [linearMap_polar]
  simp

/-- **A product of matrices gives the composite of the maps.** -/
theorem linearMap_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (x : PuncturedSolidTorus) :
    linearMap (A * B) x = linearMap A (linearMap B x) := by
  obtain ⟨u, v, r, hr, rfl⟩ := exists_eq_polar x
  have h := Torus.linMap_comp (A 0 0) (A 0 1) (A 1 0) (A 1 1) (B 0 0) (B 0 1) (B 1 0) (B 1 1) (u, v)
  simp only [linearMap_polar, Matrix.mul_apply, Fin.sum_univ_two]
  exact congrArg (fun y : Circle × Circle => polar y.1 y.2 r hr) h.symm

theorem continuous_linearMap (A : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (linearMap A) := by
  have h0 : Continuous fun x : PuncturedSolidTorus => x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have h1 : Continuous fun x : PuncturedSolidTorus => Circle.exp x.1.2.arg := by
    refine (⟨rfl⟩ : Topology.IsInducing ((↑) : Circle → ℂ)).continuous_iff.2 ?_
    refine (h0.div (Complex.continuous_ofReal.comp h0.norm) fun x =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)).congr fun x => ?_
    have h2 := Complex.norm_mul_exp_arg_mul_I x.1.2
    exact (div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2))).2
      ((mul_comm _ _).trans h2).symm
  have h2 := (Torus.contMDiff_linMap (A 0 0) (A 0 1) (A 1 0) (A 1 1)).continuous.comp
    ((continuous_fst.comp continuous_subtype_val).prodMk h1)
  exact ((continuous_fst.comp h2).prodMk ((Complex.continuous_ofReal.comp h0.norm).mul
    ((⟨rfl⟩ : Topology.IsInducing ((↑) : Circle → ℂ)).continuous.comp
      (continuous_snd.comp h2)))).subtype_mk _

/-- **A matrix with determinant `1` or `-1` gives a homeomorphism.** -/
theorem exists_homeomorph_eq_linearMap {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsUnit A.det) :
    ∃ h : PuncturedSolidTorus ≃ₜ PuncturedSolidTorus, ⇑h = linearMap A :=
  ⟨{ toFun := linearMap A
     invFun := linearMap A⁻¹
     left_inv x := by rw [← linearMap_mul, Matrix.nonsing_inv_mul A hA, linearMap_one]
     right_inv x := by rw [← linearMap_mul, Matrix.mul_nonsing_inv A hA, linearMap_one]
     continuous_toFun := continuous_linearMap A
     continuous_invFun := continuous_linearMap A⁻¹ }, rfl⟩

/-- On each torus of constant radius the map of a matrix of determinant `1` is the automorphism of
the torus given by the matrix. -/
theorem linearMap_eq_torusAutomorphism (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u v : Circle)
    (r : ℝ) (hr : 0 < r) :
    linearMap A (polar u v r hr) = polar (Manifold3.torusAutomorphism A (u, v)).1
      (Manifold3.torusAutomorphism A (u, v)).2 r hr :=
  linearMap_polar A u v r hr

/-- Values: the **exchange** of the two factors, and the **twist** `(u, z) ↦ (u, u ^ k * z)`. -/
theorem linearMap_exchange_twist (u v : Circle) (r : ℝ) (hr : 0 < r) (k : ℤ) :
    linearMap !![0, 1; 1, 0] (polar u v r hr) = polar v u r hr ∧
      (linearMap !![1, 0; k, 1] (polar u v r hr)).1 = (u, (u : ℂ) ^ k * (polar u v r hr).1.2) := by
  constructor
  · rw [linearMap_polar]
    simp
  · rw [linearMap_polar]
    refine Prod.ext (by simp [polar]) ?_
    simp [polar]
    ring

/-- A matrix of another determinant need not give an injective map. -/
theorem not_injective_linearMap_two : ¬ Function.Injective (linearMap !![2, 0; 0, 1]) := by
  intro h
  have h1 := @h (polar (-1) 1 1 one_pos) (polar 1 1 1 one_pos) (by
    rw [linearMap_polar, linearMap_polar]
    simp)
  have h2 : (-1 : Circle) = 1 := congrArg (fun x : PuncturedSolidTorus => x.1.1) h1
  exact Circle.neg_ne_self 1 h2

/-- **The map extends continuously over the core exactly if the meridian `v ↦ (1, v)` goes to a
multiple of itself**, that is, if the upper right entry of the matrix is zero. -/
theorem exists_continuous_extension_iff (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (∃ F : Circle × ℂ → Circle × ℂ, Continuous F ∧ ∀ x : PuncturedSolidTorus,
      F x.1 = (linearMap A x).1) ↔ A 0 1 = 0 := by
  constructor
  · rintro ⟨F, hF, h⟩
    by_contra hb
    have key : ∀ v : Circle, (F (1, 0)).1 = v ^ A 0 1 := fun v => by
      have h1 : Filter.Tendsto (fun r : ℝ => (F (1, r * v)).1) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (F (1, 0)).1) := by
        have h2 : Continuous fun r : ℝ => (F (1, r * v)).1 := by fun_prop
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h3 := h (polar 1 v r (Set.mem_Ioi.1 hr))
      rw [linearMap_polar] at h3
      have h4 := congrArg Prod.fst h3
      simpa [polar] using h4.symm
    have h1 := (key 1).symm.trans (key (Circle.exp (Real.pi / A 0 1)))
    rw [one_zpow, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hb)] at h1
    exact Circle.exp_pi_ne_one h1.symm
  · intro hb
    have hi : Topology.IsInducing fun z : Circle => (z : ℂ) := ⟨rfl⟩
    refine ⟨fun p => (p.1 ^ A 0 0, ‖p.2‖ * (p.1 ^ A 1 0 * Circle.exp p.2.arg ^ A 1 1 : Circle)),
      (continuous_fst.zpow _).prodMk (continuous_iff_continuousAt.2 fun p => ?_), fun x => ?_⟩
    · by_cases hp : p.2 = 0
      · have h1 : Filter.Tendsto (fun q : Circle × ℂ => ‖q.2‖) (nhds p) (nhds 0) := by
          simpa [hp] using (continuous_snd (X := Circle) (Y := ℂ)).norm.tendsto p
        refine (squeeze_zero_norm (fun q => ?_) h1).trans_eq (congrArg nhds ?_)
        · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
        · simp [hp]
      · have h1 : ContinuousAt (fun q : Circle × ℂ => Circle.exp q.2.arg) p := by
          refine hi.continuousAt_iff.2 (ContinuousAt.congr (f := fun q : Circle × ℂ => q.2 / ‖q.2‖)
            (continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp
              continuousAt_snd.norm)
              (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp))) ?_)
          filter_upwards [continuousAt_snd.eventually_ne hp] with q hq
          exact (div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq))).2
            ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I q.2)).symm
        exact (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm).mul
          (hi.continuous.continuousAt.comp
            (((continuousAt_fst (X := Circle) (Y := ℂ)).zpow (A 1 0)).mul (h1.zpow (A 1 1))))
    · show _ = ((Torus.linMap _ _ _ _ _).1, (‖x.1.2‖ : ℂ) * (Torus.linMap _ _ _ _ _).2)
      simp only [Torus.linMap, hb, zpow_zero, mul_one]

/-- **The slope of a Dehn surgery**: the map carries the meridian `v ↦ (1, v)` of the boundary torus
to the curve of slope `(d, b)` for the second column `(b, d)` of the matrix. -/
theorem linearMap_meridian (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Circle) :
    (linearMap A (polar 1 v 1 one_pos)).1 =
      ((Manifold3.IsDehnSurgeryAlong.slope (A 1 1) (A 0 1) v).1,
        ((Manifold3.IsDehnSurgeryAlong.slope (A 1 1) (A 0 1) v).2 : ℂ)) := by
  rw [linearMap_polar]
  simp [polar, Manifold3.IsDehnSurgeryAlong.slope]

end Published3.PuncturedSolidTorus
