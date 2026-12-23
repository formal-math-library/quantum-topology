import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Manifold3.LensSpace
import Canon.Published2.ThreeSphere.CircleAction

/-!
# Tests for the circle actions on the three-sphere

* The formula, the continuity of the action, and its values at the two poles.
* The torus knot `z₁ ^ n = z₂ ^ m` is invariant under the action with weights `m` and `n`; for
  coprime positive weights it is one orbit.
* Fixed points: a point with two non-zero coordinates is fixed by `1` alone when the weights are
  coprime, a point with `z₂ = 0` by the `m`-th roots of unity, one with `z₁ = 0` by the `n`-th.
* For coprime non-zero weights the orbits are the fibres of a Seifert fibration
  (`Manifold3.SeifertFibration`) of the sphere; for `m = n = 1` they are the intersections of the
  sphere with the complex lines, the fibres of the Hopf fibration.
* The lens space `Manifold3.LensSpace p q` is the quotient by the `p`-th roots of unity in the
  circle that acts with weights `1` and `q`.
-/

namespace Published2.ThreeSphere.CircleActionSanity

open Metric

/-- The formula for the action. -/
theorem circleAction_apply (m n : ℤ) (ζ : Circle) (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (circleAction m n ζ z).1 0 = (ζ : ℂ) ^ m * z.1 0 ∧
      (circleAction m n ζ z).1 1 = (ζ : ℂ) ^ n * z.1 1 := by
  rw [← Circle.coe_zpow, ← Circle.coe_zpow]
  exact ⟨rfl, rfl⟩

/-- Two points of the sphere with the same complex coordinates agree. -/
theorem ext_coordinates {z w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (h₀ : z.1 0 = w.1 0)
    (h₁ : z.1 1 = w.1 1) : z = w :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)

/-- The action is continuous in the unit complex number and the point together. -/
theorem continuous_circleAction (m n : ℤ) :
    Continuous fun p : Circle × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      circleAction m n p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have h (k : ℤ) : Continuous fun p : Circle × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
      ((p.1 ^ k : Circle) : ℂ) := by
    have hk : Continuous fun p : Circle × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => p.1 ^ k :=
      continuous_fst.zpow k
    exact continuous_subtype_val.comp hk
  have h₀ := h m
  have h₁ := h n
  fun_prop

/-- The torus knot `z₁ ^ n = z₂ ^ m` is invariant under the action with weights `m` and `n`. -/
theorem circleAction_mem_torusKnot (m n : ℕ) (ζ : Circle)
    (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (circleAction m n ζ z).1 0 ^ n = (circleAction m n ζ z).1 1 ^ m ↔
      z.1 0 ^ n = z.1 1 ^ m := by
  rw [(circleAction_apply m n ζ z).1, (circleAction_apply m n ζ z).2, mul_pow, mul_pow,
    zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, mul_comm n m]
  exact mul_right_inj' (pow_ne_zero _ (Circle.coe_ne_zero ζ))

/-- Two points of the torus knot `z₁ ^ n = z₂ ^ m` have first coordinates of the same norm. -/
theorem norm_fst_le_of_mem_torusKnot {m n : ℕ} (hn : n ≠ 0)
    {z w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hz : z.1 0 ^ n = z.1 1 ^ m)
    (hw : w.1 0 ^ n = w.1 1 ^ m) : ‖z.1 0‖ ≤ ‖w.1 0‖ := by
  by_contra! h
  have h₁ : ‖w.1 1‖ ^ m < ‖z.1 1‖ ^ m := by
    rw [← norm_pow, ← norm_pow, ← hz, ← hw, norm_pow, norm_pow]
    exact pow_lt_pow_left₀ h (norm_nonneg _) hn
  have h₂ : ‖w.1 1‖ < ‖z.1 1‖ := lt_of_pow_lt_pow_left₀ m (norm_nonneg _) h₁
  have ez := z.2
  have ew := w.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sqrt_eq_one] at ez ew
  have := norm_nonneg (w.1 0)
  have := norm_nonneg (w.1 1)
  nlinarith

/-- For coprime positive weights `m` and `n` the torus knot `z₁ ^ n = z₂ ^ m` is one orbit: it is
the orbit of any of its points. -/
theorem exists_circleAction_eq_iff_mem_torusKnot {m n : ℕ} (h : m.Coprime n) (hm : m ≠ 0)
    (hn : n ≠ 0) {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (hz : z.1 0 ^ n = z.1 1 ^ m)
    (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (∃ ζ : Circle, circleAction m n ζ z = w) ↔ w.1 0 ^ n = w.1 1 ^ m := by
  refine ⟨fun ⟨ζ, hζ⟩ => hζ ▸ (circleAction_mem_torusKnot m n ζ z).2 hz, fun hw => ?_⟩
  have n₀ : ‖w.1 0‖ = ‖z.1 0‖ := (norm_fst_le_of_mem_torusKnot hn hw hz).antisymm
    (norm_fst_le_of_mem_torusKnot hn hz hw)
  have ez := z.2
  have ew := w.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sqrt_eq_one] at ez ew
  have n₁ : ‖w.1 1‖ = ‖z.1 1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    rw [n₀] at ew
    linarith
  have z₀ : z.1 0 ≠ 0 := fun h₀ => by
    rw [h₀, zero_pow hn, eq_comm, pow_eq_zero_iff hm] at hz
    rw [h₀, hz] at ez
    simp at ez
  have z₁ : z.1 1 ≠ 0 := fun h₁ => by
    rw [h₁, zero_pow hm, pow_eq_zero_iff hn] at hz
    exact z₀ hz
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = w.1 0 / z.1 0 := ⟨⟨w.1 0 / z.1 0,
    mem_sphere_zero_iff_norm.2 (by rw [norm_div, n₀, div_self (norm_ne_zero_iff.2 z₀)])⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = w.1 1 / z.1 1 := ⟨⟨w.1 1 / z.1 1,
    mem_sphere_zero_iff_norm.2 (by rw [norm_div, n₁, div_self (norm_ne_zero_iff.2 z₁)])⟩, rfl⟩
  have huv : u ^ (n : ℤ) = v ^ (m : ℤ) := Circle.ext <| by
    rw [zpow_natCast, zpow_natCast, Circle.coe_pow, Circle.coe_pow, hu, hv, div_pow, div_pow, hz,
      hw]
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have eu : (u ^ a * v ^ b) ^ (m : ℤ) = u := by
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b, zpow_mul v, ← huv, ← zpow_mul, ← zpow_add,
      mul_comm (n : ℤ), hab, zpow_one]
  have ev : (u ^ a * v ^ b) ^ (n : ℤ) = v := by
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, zpow_mul u, huv, ← zpow_mul, ← zpow_add,
      mul_comm (m : ℤ), hab, zpow_one]
  refine ⟨u ^ a * v ^ b, ext_coordinates ?_ ?_⟩
  · rw [(circleAction_apply m n _ z).1, ← Circle.coe_zpow, eu, hu, div_mul_cancel₀ _ z₀]
  · rw [(circleAction_apply m n _ z).2, ← Circle.coe_zpow, ev, hv, div_mul_cancel₀ _ z₁]

/-- A point with two non-zero coordinates is fixed by `1` alone, for coprime weights. -/
theorem circleAction_eq_self_iff {m n : ℤ} (h : IsCoprime m n) (ζ : Circle)
    {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (h₀ : z.1 0 ≠ 0) (h₁ : z.1 1 ≠ 0) :
    circleAction m n ζ z = z ↔ ζ = 1 := by
  refine ⟨fun hz => ?_, fun hζ => by rw [hζ, map_one]; rfl⟩
  have e₀ : ζ ^ m = 1 := Circle.ext <| mul_right_cancel₀ h₀ <| by
    rw [Circle.coe_one, one_mul]
    exact congrArg (fun w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => w.1 0) hz
  have e₁ : ζ ^ n = 1 := Circle.ext <| mul_right_cancel₀ h₁ <| by
    rw [Circle.coe_one, one_mul]
    exact congrArg (fun w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => w.1 1) hz
  obtain ⟨a, b, hab⟩ := h
  rw [← zpow_one ζ, ← hab, zpow_add, mul_comm a, mul_comm b, zpow_mul, zpow_mul, e₀, e₁,
    one_zpow, one_zpow, one_mul]

/-- A point with `z₂ = 0` is fixed by the `m`-th roots of unity. -/
theorem circleAction_eq_self_iff_of_snd (m n : ℤ) (ζ : Circle)
    {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (h₁ : z.1 1 = 0) :
    circleAction m n ζ z = z ↔ ζ ^ m = 1 := by
  have h₀ : z.1 0 ≠ 0 := fun h₀ => by
    have h := z.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, h₀, h₁] at h
    simp at h
  constructor
  · intro hz
    refine Circle.ext <| mul_right_cancel₀ h₀ ?_
    rw [Circle.coe_one, one_mul]
    exact congrArg (fun w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => w.1 0) hz
  · intro hζ
    refine ext_coordinates ?_ ?_
    · rw [(circleAction_apply m n ζ z).1, ← Circle.coe_zpow, hζ, Circle.coe_one, one_mul]
    · rw [(circleAction_apply m n ζ z).2, h₁, mul_zero]

/-- A point with `z₁ = 0` is fixed by the `n`-th roots of unity. -/
theorem circleAction_eq_self_iff_of_fst (m n : ℤ) (ζ : Circle)
    {z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} (h₀ : z.1 0 = 0) :
    circleAction m n ζ z = z ↔ ζ ^ n = 1 := by
  have h₁ : z.1 1 ≠ 0 := fun h₁ => by
    have h := z.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, h₀, h₁] at h
    simp at h
  constructor
  · intro hz
    refine Circle.ext <| mul_right_cancel₀ h₁ ?_
    rw [Circle.coe_one, one_mul]
    exact congrArg (fun w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => w.1 1) hz
  · intro hζ
    refine ext_coordinates ?_ ?_
    · rw [(circleAction_apply m n ζ z).1, h₀, mul_zero]
    · rw [(circleAction_apply m n ζ z).2, ← Circle.coe_zpow, hζ, Circle.coe_one, one_mul]

/-- With weights `2` and `2`, which are not coprime, `-1` fixes every point. -/
theorem circleAction_two_two (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    circleAction 2 2 (-1) z = z := by
  refine ext_coordinates ?_ ?_
  · rw [(circleAction_apply 2 2 (-1) z).1]
    norm_num
  · rw [(circleAction_apply 2 2 (-1) z).2]
    norm_num

/-- The homeomorphism from the unit sphere of `EuclideanSpace ℂ (Fin 2)` to that of `ℂ × ℂ`. -/
noncomputable def toComplexUnitSphere :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ Manifold3.complexUnitSphere where
  toFun z := ⟨(z.1 0, z.1 1), by
    have h := z.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at h
    exact h⟩
  invFun p := ⟨!₂[p.1.1, p.1.2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
    exact p.2⟩
  left_inv z := ext_coordinates rfl rfl
  right_inv p := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- For coprime non-zero weights the orbits are the fibres of a Seifert fibration of the
three-sphere. -/
theorem exists_seifertFibration_circleAction {m n : ℤ} (h : IsCoprime m n) (hm : m ≠ 0)
    (hn : n ≠ 0) :
    ∃ S : Manifold3.SeifertFibration (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      ∀ z w, S.fibres.r z w ↔ ∃ ζ : Circle, circleAction m n ζ z = w := by
  refine ⟨(Manifold3.sphereSeifert m n h hm hn).map toComplexUnitSphere.symm, fun z w => ?_⟩
  constructor
  · rintro ⟨ζ, h₀, h₁⟩
    exact ⟨ζ, ext_coordinates h₀.symm h₁.symm⟩
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ, rfl, rfl⟩

/-- The action with weights `1` and `1`: two points lie on one orbit exactly when they lie on one
complex line through the origin. The orbits are the fibres of the Hopf fibration. -/
theorem exists_circleAction_one_one_iff (z w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (∃ ζ : Circle, circleAction 1 1 ζ z = w) ↔ ∃ c : ℂ, w.1 = c • z.1 := by
  constructor
  · rintro ⟨ζ, rfl⟩
    refine ⟨ζ, PiLp.ext fun i => ?_⟩
    fin_cases i
    · simpa using (circleAction_apply 1 1 ζ z).1
    · simpa using (circleAction_apply 1 1 ζ z).2
  · rintro ⟨c, hc⟩
    have hz := mem_sphere_zero_iff_norm.1 z.2
    have hw := mem_sphere_zero_iff_norm.1 w.2
    rw [hc, norm_smul, hz, mul_one] at hw
    obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ) = c := ⟨⟨c, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
    refine ⟨ζ, ext_coordinates ?_ ?_⟩
    · rw [(circleAction_apply 1 1 ζ z).1, hc, zpow_one]
      rfl
    · rw [(circleAction_apply 1 1 ζ z).2, hc, zpow_one]
      rfl

/-- Two points of the sphere have the same image in the lens space `L(p, q)` exactly when a power
of `exp (2πi/p)` in the circle that acts with weights `1` and `q` carries one to the other. -/
theorem lensSpace_mk_eq_iff (p : ℕ) (q : ℤ) (z w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold3.LensSpace.mk p q z = Manifold3.LensSpace.mk p q w ↔
      ∃ k : ℤ, circleAction 1 q (Circle.exp (2 * Real.pi / p) ^ k) z = w := by
  refine Quotient.eq.trans ?_
  constructor
  · rintro ⟨k, h₀, h₁⟩
    refine ⟨k, ext_coordinates ?_ ?_⟩
    · rw [(circleAction_apply 1 q _ z).1, zpow_one, h₀]
    · rw [(circleAction_apply 1 q _ z).2, h₁, ← Circle.coe_zpow, ← zpow_mul, mul_comm k q]
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, ?_⟩
    · rw [(circleAction_apply 1 q _ z).1, zpow_one]
    · rw [(circleAction_apply 1 q _ z).2, ← Circle.coe_zpow, ← zpow_mul, mul_comm k q]

end Published2.ThreeSphere.CircleActionSanity
