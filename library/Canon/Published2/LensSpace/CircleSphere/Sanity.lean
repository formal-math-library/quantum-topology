/-
Tests for the gluing of two solid tori to the product of a circle and a 2-sphere.
-/
import Canon.Published2.LensSpace.CircleSphere
import Canon.Skein.LensSpace.Gluing.Sanity

/-!
# Tests for `Published2.LensSpace.circleSphereGluing`

* The gluing map keeps the longitude and reverses the meridian.
* The space glued by the matrix is `S¹ × S²`, by a homeomorphism that keeps the coordinate along
  the cores of the two solid tori.
-/

namespace Published2.LensSpace.CircleSphereSanity

open Set Function Skein Skein.Lens FurtherNotions Metric

/-- The point `(l, m)` of the first boundary torus is glued to `(l, m⁻¹)`. -/
theorem gluingMap_apply (l m : Circle) : circleSphereGluing.gluingMap (l, m) = (l, m⁻¹) := by
  simp [GluingMatrix.gluingMap, circleSphereGluing]

/-- The determinant of the matrix, written with its entries. -/
theorem entries_eq : circleSphereGluing.toMatrix 0 0 * circleSphereGluing.toMatrix 1 1 -
    circleSphereGluing.toMatrix 1 0 * circleSphereGluing.toMatrix 0 1 = -1 := by
  rw [← circleSphereGluing.det_toMatrix, Matrix.det_fin_two,
    mul_comm (circleSphereGluing.toMatrix 1 0)]

/-- Inverse stereographic projection of the plane, with the sign `ε = ±1` in the last two
coordinates: a parametrisation of the sphere without one pole. -/
noncomputable def place (ε : ℝ) (hε : ε ^ 2 = 1) (x : ℝ × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[2 * x.1 / (x.1 ^ 2 + x.2 ^ 2 + 1), ε * (2 * x.2) / (x.1 ^ 2 + x.2 ^ 2 + 1),
    ε * (x.1 ^ 2 + x.2 ^ 2 - 1) / (x.1 ^ 2 + x.2 ^ 2 + 1)], by
    have h : x.1 ^ 2 + x.2 ^ 2 + 1 ≠ 0 := by positivity
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    field_simp
    linear_combination (4 * x.2 ^ 2 + (x.1 ^ 2 + x.2 ^ 2 - 1) ^ 2) * hε⟩

theorem continuous_place (ε : ℝ) (hε : ε ^ 2 = 1) : Continuous (place ε hε) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 + 1 ≠ 0 := fun x => by positivity
  fin_cases i
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ => 2 * x.1).div (by fun_prop) h
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ => ε * (2 * x.2)).div (by fun_prop) h
  · exact (by fun_prop : Continuous fun x : ℝ × ℝ => ε * (x.1 ^ 2 + x.2 ^ 2 - 1)).div
      (by fun_prop) h

theorem injective_place (ε : ℝ) (hε : ε ^ 2 = 1) : Injective (place ε hε) := by
  intro x y h
  have hx : x.1 ^ 2 + x.2 ^ 2 + 1 ≠ 0 := by positivity
  have hy : y.1 ^ 2 + y.2 ^ 2 + 1 ≠ 0 := by positivity
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  have h' : (place ε hε x : EuclideanSpace ℝ (Fin 3)) = place ε hε y := congrArg Subtype.val h
  have h0 : 2 * x.1 / (x.1 ^ 2 + x.2 ^ 2 + 1) = 2 * y.1 / (y.1 ^ 2 + y.2 ^ 2 + 1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
  have h1 : ε * (2 * x.2) / (x.1 ^ 2 + x.2 ^ 2 + 1) = ε * (2 * y.2) / (y.1 ^ 2 + y.2 ^ 2 + 1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have h2 : ε * (x.1 ^ 2 + x.2 ^ 2 - 1) / (x.1 ^ 2 + x.2 ^ 2 + 1) =
      ε * (y.1 ^ 2 + y.2 ^ 2 - 1) / (y.1 ^ 2 + y.2 ^ 2 + 1) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  rw [div_eq_div_iff hx hy] at h0 h1 h2
  have hr : x.1 ^ 2 + x.2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
    have : ε * (2 * (x.1 ^ 2 + x.2 ^ 2 - (y.1 ^ 2 + y.2 ^ 2))) = 0 := by linear_combination h2
    have := (mul_eq_zero.1 this).resolve_left hε0
    linarith
  rw [hr] at h0 h1
  have e0 := mul_right_cancel₀ hy h0
  have e1 := mul_left_cancel₀ hε0 (mul_right_cancel₀ hy h1)
  exact Prod.ext (by linarith) (by linarith)

/-- Every point of the sphere is in one of the two parametrised parts. -/
theorem exists_place (s : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ x, place 1 (by norm_num) x = s) ∨ ∃ x, place (-1) (by norm_num) x = s := by
  obtain ⟨v, hv⟩ := s
  have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
    simpa [Fin.sum_univ_three] using hv
  have key : ∀ (ε : ℝ) (hε : ε ^ 2 = 1), 1 - ε * v 2 ≠ 0 →
      ∃ x, place ε hε x = ⟨v, hv⟩ := fun ε hε h => by
    refine ⟨(v 0 / (1 - ε * v 2), ε * v 1 / (1 - ε * v 2)), Subtype.ext ?_⟩
    have hq : (v 0 / (1 - ε * v 2)) ^ 2 + (ε * v 1 / (1 - ε * v 2)) ^ 2 + 1 =
        2 / (1 - ε * v 2) := by
      field_simp
      linear_combination hs + (v 1 ^ 2 + v 2 ^ 2) * hε
    have hq' : (v 0 / (1 - ε * v 2)) ^ 2 + (ε * v 1 / (1 - ε * v 2)) ^ 2 - 1 =
        2 * (ε * v 2) / (1 - ε * v 2) := by
      rw [← sub_eq_zero, ← sub_eq_zero.2 hq]
      field_simp
      ring
    ext i
    fin_cases i
    · show 2 * (v 0 / (1 - ε * v 2)) / _ = v 0
      rw [hq]
      field_simp
    · show ε * (2 * (ε * v 1 / (1 - ε * v 2))) / _ = v 1
      rw [hq]
      field_simp
      linear_combination v 1 * hε
    · show ε * _ / _ = v 2
      rw [hq, hq']
      field_simp
      linear_combination v 2 * hε
  by_cases h : 1 - 1 * v 2 = 0
  · exact Or.inr (key (-1) (by norm_num) (by linarith))
  · exact Or.inl (key 1 (by norm_num) h)

/-- The map of the two solid tori to the product of the circle and the sphere. -/
noncomputable def toProduct : (Circle × ℝ) × ℝ ⊕ (Circle × ℝ) × ℝ →
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Sum.elim (fun x => (x.1.1, place 1 (by norm_num) (x.1.2, x.2)))
    fun x => (x.1.1, place (-1) (by norm_num) (x.1.2, x.2))

/-- Points of the solid tori that are glued have the same image. -/
theorem toProduct_shell (w : (Circle × Circle) × ℝ) :
    toProduct (Sum.inl (shell w)) =
      toProduct (Sum.inr (shell (torusFlip (circleSphereGluing.toMatrix 0 0)
        (circleSphereGluing.toMatrix 0 1) (circleSphereGluing.toMatrix 1 0)
        (circleSphereGluing.toMatrix 1 1) w))) := by
  obtain ⟨⟨l, m⟩, t⟩ := w
  have hm : (m : ℂ).re ^ 2 + (m : ℂ).im ^ 2 = 1 := by
    have := m.normSq_coe
    rw [Complex.normSq_apply] at this
    linear_combination this
  have e1 : torusFlip (circleSphereGluing.toMatrix 0 0) (circleSphereGluing.toMatrix 0 1)
      (circleSphereGluing.toMatrix 1 0) (circleSphereGluing.toMatrix 1 1) ((l, m), t) =
      ((l, m⁻¹), -t) := by
    simp [torusFlip, Torus.linMap, circleSphereGluing]
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos t
  have hpos' := Real.exp_pos (-t)
  rw [e1]
  refine Prod.ext rfl (Subtype.ext ?_)
  have hi : ((m⁻¹ : Circle) : ℂ) = starRingEnd ℂ m := Circle.coe_inv_eq_conj m
  set r := Real.exp t
  set r' := Real.exp (-t)
  have h1 : (r * (m : ℂ).re) ^ 2 + (-(r * (m : ℂ).im)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * hm
  have h2 : (r' * (m : ℂ).re) ^ 2 + (r' * (m : ℂ).im) ^ 2 = r' ^ 2 := by
    linear_combination r' ^ 2 * hm
  have h3 : r ^ 2 + 1 ≠ 0 := by positivity
  have h4 : r' ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i
  · show 2 * (r * (m : ℂ).re) / ((r * (m : ℂ).re) ^ 2 + (-(r * (m : ℂ).im)) ^ 2 + 1) =
      2 * (r' * ((m⁻¹ : Circle) : ℂ).re) / ((r' * ((m⁻¹ : Circle) : ℂ).re) ^ 2 +
        (-(r' * ((m⁻¹ : Circle) : ℂ).im)) ^ 2 + 1)
    rw [hi, Complex.conj_re, Complex.conj_im, mul_neg r', neg_neg, h1, h2, div_eq_div_iff h3 h4]
    linear_combination (2 * (m : ℂ).re * (r' - r)) * he
  · show 1 * (2 * -(r * (m : ℂ).im)) / ((r * (m : ℂ).re) ^ 2 + (-(r * (m : ℂ).im)) ^ 2 + 1) =
      -1 * (2 * -(r' * ((m⁻¹ : Circle) : ℂ).im)) / ((r' * ((m⁻¹ : Circle) : ℂ).re) ^ 2 +
        (-(r' * ((m⁻¹ : Circle) : ℂ).im)) ^ 2 + 1)
    rw [hi, Complex.conj_re, Complex.conj_im, mul_neg r', neg_neg, h1, h2, div_eq_div_iff h3 h4]
    linear_combination (-2 * (m : ℂ).im * (r' - r)) * he
  · show 1 * ((r * (m : ℂ).re) ^ 2 + (-(r * (m : ℂ).im)) ^ 2 - 1) /
        ((r * (m : ℂ).re) ^ 2 + (-(r * (m : ℂ).im)) ^ 2 + 1) =
      -1 * ((r' * ((m⁻¹ : Circle) : ℂ).re) ^ 2 + (-(r' * ((m⁻¹ : Circle) : ℂ).im)) ^ 2 - 1) /
        ((r' * ((m⁻¹ : Circle) : ℂ).re) ^ 2 + (-(r' * ((m⁻¹ : Circle) : ℂ).im)) ^ 2 + 1)
    rw [hi, Complex.conj_re, Complex.conj_im, mul_neg r', neg_neg, h1, h2, div_eq_div_iff h3 h4]
    linear_combination (2 * (r' * r + 1)) * he

/-- **The glued space is `S¹ × S²`**: there is a homeomorphism that sends a point of either solid
torus with the coordinate `l` along the core to a point over `l`. -/
theorem exists_homeomorph :
    ∃ Φ : GluedLensSpace entries_eq ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (∀ x, (Φ (GluedLensSpace.first entries_eq x)).1 = x.1.1) ∧
        ∀ x, (Φ (GluedLensSpace.second entries_eq x)).1 = x.1.1 := by
  have hT := GluedLensSpace.isTorusGluing entries_eq
  let F : GluedLensSpace entries_eq → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Quot.lift toProduct fun x y => by
      rintro ⟨w, rfl, rfl⟩
      exact toProduct_shell w
  have hF : Continuous F := continuous_quot_lift _ <|
    ((continuous_fst.fst).prodMk ((continuous_place _ _).comp
      ((continuous_fst.snd).prodMk continuous_snd))).sumElim
      ((continuous_fst.fst).prodMk ((continuous_place _ _).comp
        ((continuous_fst.snd).prodMk continuous_snd)))
  have i1 : ∀ x y, toProduct (Sum.inl x) = toProduct (Sum.inl y) → x = y := fun x y h => by
    have := injective_place 1 (by norm_num) (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext (congrArg Prod.fst h :) (Prod.mk.inj this).1) (Prod.mk.inj this).2
  have i2 : ∀ x y, toProduct (Sum.inr x) = toProduct (Sum.inr y) → x = y := fun x y h => by
    have := injective_place (-1) (by norm_num) (congrArg Prod.snd h)
    exact Prod.ext (Prod.ext (congrArg Prod.fst h :) (Prod.mk.inj this).1) (Prod.mk.inj this).2
  have i12 : ∀ x y, toProduct (Sum.inl x) = toProduct (Sum.inr y) →
      GluedLensSpace.first entries_eq x = GluedLensSpace.second entries_eq y := fun x y h => by
    have hx : x ∈ range shell := by
      rw [range_shell]
      intro h0
      have hz := congrArg (fun v => (v.2 : EuclideanSpace ℝ (Fin 3)) 2) h
      change 1 * (x.1.2 ^ 2 + x.2 ^ 2 - 1) / (x.1.2 ^ 2 + x.2 ^ 2 + 1) =
        -1 * (y.1.2 ^ 2 + y.2 ^ 2 - 1) / (y.1.2 ^ 2 + y.2 ^ 2 + 1) at hz
      rw [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at hz
      have hy : y.1.2 ^ 2 + y.2 ^ 2 + 1 ≠ 0 := by positivity
      field_simp at hz
      nlinarith
    obtain ⟨w, rfl⟩ := hx
    rw [toProduct_shell] at h
    rw [← i2 _ _ h]
    exact hT.glue w
  have hbij : Bijective F := by
    constructor
    · intro u v huv
      obtain ⟨x | x, rfl⟩ := GluedLensSpace.surjective_proj entries_eq u <;>
        obtain ⟨y | y, rfl⟩ := GluedLensSpace.surjective_proj entries_eq v
      · exact congrArg _ (congrArg Sum.inl (i1 _ _ huv))
      · exact i12 _ _ huv
      · exact (i12 _ _ huv.symm).symm
      · exact congrArg _ (congrArg Sum.inr (i2 _ _ huv))
    · rintro ⟨l, s⟩
      rcases exists_place s with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨GluedLensSpace.first entries_eq ((l, x.1), x.2), rfl⟩
      · exact ⟨GluedLensSpace.second entries_eq ((l, x.1), x.2), rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hF,
    fun _ => rfl, fun _ => rfl⟩

end Published2.LensSpace.CircleSphereSanity
