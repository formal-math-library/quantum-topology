import Canon.Algebra.QuadraticForm.GaussSum
import Canon.Published.MetricGroup.SmallGroups
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Tests for the hyperbolic plane and the semion

* The hyperbolic plane: the values of the form and of its polar form, a Lagrangian subgroup, the
  Gauss sum `n`. For `n = 2` the form is `-1` at `(1, 1)` and `1` at the other three elements.
* The semion: the values of the form, the Gauss sum `1 + i`. It has no isotropic subgroup apart from
  the trivial one, the semions of `i` and of `-i` are not isometric, and every metric group with two
  elements is a semion.
* The orthogonal sum of the hyperbolic plane and the semion, with complex values.
-/

namespace Published.MetricGroup

namespace SmallGroupsSanity

variable {R : Type*} [CommRing R] [IsDomain R]

/-! ### The hyperbolic plane -/

/-- The value of the form at `(x, y)` is `ζ ^ (x * y)`, for representatives of `x` and `y`. -/
theorem hyperbolicPlane_form_apply (n : ℕ) [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n)
    (x y : ℕ) :
    (hyperbolicPlane n hζ).form ((x : ZMod n), (y : ZMod n)) = Additive.ofMul (ζ ^ (x * y)) := by
  refine congrArg Additive.ofMul ?_
  rw [← AddChar.zmodChar_apply' hζ.pow_eq_one (x * y), Nat.cast_mul]

/-- The polar form sends `(x, y)` and `(x', y')` to `ζ ^ (x * y' + y * x')`. -/
theorem hyperbolicPlane_polarBilin (n : ℕ) [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n)
    (x y x' y' : ℕ) :
    (hyperbolicPlane n hζ).form.polarBilin ((x : ZMod n), (y : ZMod n))
      ((x' : ZMod n), (y' : ZMod n)) = Additive.ofMul (ζ ^ (x * y' + y * x')) := by
  have h := hyperbolicPlane_form_apply n hζ (x + x') (y + y')
  rw [Nat.cast_add, Nat.cast_add] at h
  refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) h (hyperbolicPlane_form_apply n hζ x y))
    (hyperbolicPlane_form_apply n hζ x' y')).trans ?_
  rw [sub_sub, sub_eq_iff_eq_add, ← ofMul_mul, ← ofMul_mul, ← pow_add, ← pow_add]
  congr 2
  ring

/-- The subgroup of the elements `(x, 0)` is Lagrangian, so the hyperbolic plane is hyperbolic. -/
theorem hyperbolicPlane_isHyperbolic (n : ℕ) [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n) :
    (hyperbolicPlane n hζ).form.IsHyperbolic := by
  refine ⟨LinearMap.ker (LinearMap.snd ℤ (ZMod n) (ZMod n)), fun v hv => ?_, ?_⟩
  · have h := hyperbolicPlane_form_apply n hζ v.1.val 0
    rw [ZMod.natCast_zmod_val, Nat.cast_zero, mul_zero, pow_zero] at h
    rw [← ofMul_one, ← h]
    exact congrArg _ (Prod.ext rfl hv)
  · ext v
    obtain ⟨x, y⟩ := v
    obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨y, rfl⟩ := ZMod.natCast_zmod_surjective y
    constructor
    · intro hv
      have h := (hyperbolicPlane_polarBilin n hζ 1 0 x y).symm.trans
        (hv ((1 : ℕ), (0 : ℕ)) Nat.cast_zero)
      rw [one_mul, zero_mul, add_zero, ofMul_eq_zero, hζ.pow_eq_one_iff_dvd] at h
      exact (ZMod.natCast_eq_zero_iff y n).2 h
    · rintro hv ⟨z, w⟩ hw
      obtain ⟨z, rfl⟩ := ZMod.natCast_zmod_surjective z
      obtain ⟨w, rfl⟩ := ZMod.natCast_zmod_surjective w
      refine (hyperbolicPlane_polarBilin n hζ z w x y).trans ?_
      rw [ofMul_eq_zero, hζ.pow_eq_one_iff_dvd]
      exact dvd_add (((ZMod.natCast_eq_zero_iff y n).1 hv).mul_left z)
        (((ZMod.natCast_eq_zero_iff w n).1 hw).mul_right x)

/-- The Gauss sum of the hyperbolic plane is `n`. -/
theorem gaussSum_hyperbolicPlane (n : ℕ) [NeZero n] {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ n) :
    (hyperbolicPlane n hζ).gaussSum 1 = n := by
  have hζ' : IsPrimitiveRoot (ζ : R) n := IsPrimitiveRoot.coe_units_iff.2 hζ
  have h (v : ZMod n × ZMod n) :
      ((Additive.toMul ((hyperbolicPlane n hζ).form v) ^ ((1 : ℤˣ) : ℤ) : Rˣ) : R) =
        AddChar.zmodChar n hζ'.pow_eq_one (v.2 * v.1) := by
    rw [Units.val_one, zpow_one, mul_comm v.2]
    exact Units.val_pow_eq_pow_val _ _
  refine (finsum_congr h).trans ?_
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [AddChar.sum_mulShift _ (AddChar.zmodChar_primitive_of_primitive_root n hζ')]
  simp

/-- For `n = 2` the form is `-1` at `(1, 1)` and `1` at the other three elements. -/
theorem hyperbolicPlane_two_form_apply (h : IsPrimitiveRoot (-1 : Rˣ) 2) (v : ZMod 2 × ZMod 2) :
    (hyperbolicPlane 2 h).form v = Additive.ofMul (if v = (1, 1) then -1 else 1) := by
  obtain ⟨x, y⟩ := v
  refine congrArg Additive.ofMul ?_
  fin_cases x <;> fin_cases y
  · exact pow_zero _
  · exact pow_zero _
  · exact pow_zero _
  · exact pow_one _

/-! ### The semion -/

/-- The form of the semion is `1` at `0` and `i` at `1`. -/
theorem semion_form_apply [NeZero (2 : R)] {i : Rˣ} (hi : i ^ 2 = -1) :
    (semion hi).form (0 : ZMod 2) = 0 ∧ (semion hi).form (1 : ZMod 2) = Additive.ofMul i :=
  ⟨(semion hi).form.map_zero, congrArg Additive.ofMul (pow_one i)⟩

/-- The Gauss sum of the semion is `1 + i`. -/
theorem gaussSum_semion [NeZero (2 : R)] {i : Rˣ} (hi : i ^ 2 = -1) :
    (semion hi).gaussSum 1 = 1 + i :=
  (finsum_eq_sum_of_fintype (α := ZMod 2) _).trans ((Fin.sum_univ_two _).trans
    (congrArg₂ _ (congrArg Units.val ((zpow_one _).trans (pow_zero i)))
      (congrArg Units.val ((zpow_one _).trans (pow_one i)))))

/-- There is no other metric group of order two: each is isometric to the semion of a square root
of `-1`. -/
theorem exists_isometryEquiv_semion [NeZero (2 : R)] (G : MetricGroup Rˣ)
    (hG : Nat.card G.carrier = 2) :
    ∃ (i : Rˣ) (hi : i ^ 2 = -1), Nonempty (G.form.IsometryEquiv (semion hi).form) := by
  have he : Nonempty (ZMod (Nat.card G.carrier) ≃+ G.carrier) :=
    ⟨zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card hG)⟩
  rw [hG] at he
  obtain ⟨e⟩ := he
  have h01 (x : G.carrier) : x = 0 ∨ x = e 1 := by
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [← map_zero e, e.injective.eq_iff, e.injective.eq_iff]
    revert a
    decide
  have h10 : e 1 ≠ 0 := (map_ne_zero_iff e e.injective).2 (by decide)
  have h2 : e 1 + e 1 = 0 := by rw [← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]
  have hp : G.form.polarBilin (e 1) (e 1) = -(2 • G.form (e 1)) := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, h2, QuadraticMap.map_zero]
    abel
  have h4 : 2 • G.form.polarBilin (e 1) (e 1) = 0 := by
    rw [← map_nsmul, two_nsmul, h2, map_zero]
  have hne : G.form.polarBilin (e 1) (e 1) ≠ 0 := fun h => by
    refine h10 (G.polarNondegenerate.1 (LinearMap.ext fun x => ?_))
    obtain rfl | rfl := h01 x
    · rw [map_zero, map_zero]
    · rw [h, map_zero, LinearMap.zero_apply]
  have hi : (G.form (e 1)).toMul ^ 2 = -1 := by
    rw [hp, neg_nsmul, neg_eq_zero, ← toMul_eq_one, toMul_nsmul, toMul_nsmul] at h4
    rw [hp, neg_ne_zero, Ne, ← toMul_eq_one, toMul_nsmul] at hne
    refine Units.ext ((mul_self_eq_one_iff.1 ?_).resolve_left fun h => hne (Units.ext h))
    rw [← Units.val_mul, ← sq, h4, Units.val_one]
  refine ⟨_, hi, ⟨{ e.symm.toIntLinearEquiv with map_app' := fun x => ?_ }⟩⟩
  obtain rfl | rfl := h01 x
  · exact ((congrArg _ (map_zero e.symm)).trans (QuadraticMap.map_zero _)).trans
      G.form.map_zero.symm
  · exact (congrArg _ (e.symm_apply_apply 1)).trans (semion_form_apply hi).2

/-- The semion is anisotropic: its form is `1` only at `0`. -/
theorem semion_form_eq_zero_iff [NeZero (2 : R)] {i : Rˣ} (hi : i ^ 2 = -1) (a : ZMod 2) :
    (semion hi).form a = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ (semion_form_apply hi).1⟩
  by_contra ha
  rw [(show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) a ha, (semion_form_apply hi).2,
    ofMul_eq_zero] at h
  rw [h, one_pow] at hi
  have h2 := congrArg Units.val hi
  rw [Units.val_neg, Units.val_one, eq_neg_iff_add_eq_zero, one_add_one_eq_two] at h2
  exact NeZero.ne _ h2

/-- The semions of two different square roots of `-1` are not isometric. -/
theorem eq_of_isometryEquiv_semion [NeZero (2 : R)] {i j : Rˣ} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1)
    (e : (semion hi).form.IsometryEquiv (semion hj).form) : i = j := by
  have h : (semion hj).form (e (1 : ZMod 2)) = Additive.ofMul i :=
    (e.map_app (1 : ZMod 2)).trans (semion_form_apply hi).2
  have h1 : e (1 : ZMod 2) = (1 : ZMod 2) := by
    refine (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ fun h0 => ?_
    have h' := (semion_form_eq_zero_iff hj (e (1 : ZMod 2))).2 h0
    exact absurd ((semion_form_eq_zero_iff hi 1).1 ((e.map_app _).symm.trans h')) (by decide)
  rw [h1, (semion_form_apply hj).2] at h
  exact (Additive.ofMul.injective h).symm

/-! ### Complex values -/

/-- In the complex numbers `-1` is a primitive square root of unity. -/
theorem isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂˣ) 2 := by
  refine IsPrimitiveRoot.coe_units_iff.1 ?_
  rw [Units.val_neg, Units.val_one]
  exact IsPrimitiveRoot.neg_one 0 two_ne_zero.symm

/-- The complex unit `i` squares to `-1`. -/
theorem mk0_I_sq : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 2 = -1 := by
  ext
  simp

/-- The orthogonal sum of the hyperbolic plane for `n = 2` and the semion has the complex form
`((x, y), z) ↦ (-1) ^ (x * y) * i ^ z²`. -/
theorem prod_form_apply (x y z : ZMod 2) :
    ((Additive.toMul (((hyperbolicPlane 2 isPrimitiveRoot_neg_one).prod (semion mk0_I_sq)).form
      ((x, y), z)) : ℂˣ) : ℂ) = (-1) ^ (x.val * y.val) * Complex.I ^ z.val ^ 2 := by
  have h := hyperbolicPlane_form_apply 2 isPrimitiveRoot_neg_one x.val y.val
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
  refine (Units.val_mul _ _).trans (congrArg₂ _ ?_ (Units.val_pow_eq_pow_val _ _))
  exact (congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) h).trans (by simp)

end SmallGroupsSanity

end Published.MetricGroup
