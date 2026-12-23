import Canon.Published3.Manifold3.SolidTorusLinear

/-!
# Tests for the linear diffeomorphisms of the solid torus

* The images of the core, of the meridian discs and of the standard curves on the boundary torus.
* Composition: the twists form an infinite cyclic group, and the conjugation by a reflection
  reverses them.
* Values of the two full twists, and the fixed points of the map that reverses both the core and
  the meridians.
-/

namespace Published3.SolidTorusLinearSanity

open scoped Manifold ContDiff ComplexConjugate

/-! ### Images of the standard subsets -/

/-- The core circle is mapped to itself, in its direction or against it. -/
theorem apply_core (a : ℤˣ) (b : ℤ) (σ : ℂ ≃ₐ[ℝ] ℂ) (z : Circle) :
    solidTorusLinear a b σ (z, 0) = (z ^ (a : ℤ), 0) :=
  Prod.ext rfl (by change _ * σ 0 = 0; simp)

/-- The distance from the core is kept, so every closed solid torus around the core and its
boundary are mapped to themselves. -/
theorem norm_snd (a : ℤˣ) (b : ℤ) (σ : ℂ ≃ₐ[ℝ] ℂ) (p : Circle × ℂ) :
    ‖(solidTorusLinear a b σ p).2‖ = ‖p.2‖ := by
  change ‖((p.1 ^ b : Circle) : ℂ) * σ p.2‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul]
  rcases Complex.real_algHom_eq_id_or_conj (σ : ℂ →ₐ[ℝ] ℂ) with h | h
  · exact congrArg norm (DFunLike.congr_fun h p.2)
  · exact (congrArg norm (DFunLike.congr_fun h p.2)).trans (Complex.norm_conj p.2)

/-- The meridian `u ↦ (1, u)` of the boundary torus is kept by the twists, and reversed when the
meridian discs are reflected. -/
theorem apply_meridian (a : ℤˣ) (b : ℤ) (u : Circle) :
    solidTorusLinear a b AlgEquiv.refl (1, u) = (1, (u : ℂ)) ∧
      solidTorusLinear a b Complex.conjAe (1, u) = (1, ((u⁻¹ : Circle) : ℂ)) := by
  constructor
  · refine Prod.ext (one_zpow _) ?_
    change ((1 ^ b : Circle) : ℂ) * u = u
    simp
  · refine Prod.ext (one_zpow _) ?_
    change ((1 ^ b : Circle) : ℂ) * conj (u : ℂ) = _
    rw [one_zpow, Circle.coe_one, one_mul, Circle.coe_inv_eq_conj]

/-- The longitude `u ↦ (u, 1)` of the boundary torus goes to the curve `u ↦ (u ^ a, u ^ b)`, which
runs `a` times along the core and `b` times around it. -/
theorem apply_longitude (a : ℤˣ) (b : ℤ) (σ : ℂ ≃ₐ[ℝ] ℂ) (u : Circle) :
    solidTorusLinear a b σ (u, 1) = (u ^ (a : ℤ), ((u ^ b : Circle) : ℂ)) :=
  Prod.ext rfl (by change _ * σ 1 = _; simp)

/-! ### Composition -/

/-- The twists add up: a full twist `b` times and then `c` times is a full twist `b + c` times. -/
theorem twist_twist (b c : ℤ) (p : Circle × ℂ) :
    solidTorusLinear 1 b AlgEquiv.refl (solidTorusLinear 1 c AlgEquiv.refl p) =
      solidTorusLinear 1 (b + c) AlgEquiv.refl p := by
  refine Prod.ext (by change (p.1 ^ (1 : ℤ)) ^ (1 : ℤ) = p.1 ^ (1 : ℤ); simp) ?_
  change (((p.1 ^ (1 : ℤ)) ^ b : Circle) : ℂ) * (((p.1 ^ c : Circle) : ℂ) * p.2) =
    ((p.1 ^ (b + c) : Circle) : ℂ) * p.2
  rw [zpow_one, zpow_add, Circle.coe_mul, mul_assoc]

/-- Reflecting the meridian discs before and after a twist reverses the twist. -/
theorem conj_twist_conj (b : ℤ) (p : Circle × ℂ) :
    solidTorusLinear 1 0 Complex.conjAe (solidTorusLinear 1 b AlgEquiv.refl
      (solidTorusLinear 1 0 Complex.conjAe p)) = solidTorusLinear 1 (-b) AlgEquiv.refl p := by
  obtain ⟨z, w⟩ := p
  have h1 : solidTorusLinear 1 0 Complex.conjAe (z, w) = (z, conj w) :=
    Prod.ext (zpow_one z) (by change ((z ^ (0 : ℤ) : Circle) : ℂ) * conj w = _; simp)
  have h2 : solidTorusLinear 1 b AlgEquiv.refl (z, conj w) = (z, (z ^ b : Circle) * conj w) :=
    Prod.ext (zpow_one z) rfl
  rw [h1, h2]
  refine Prod.ext rfl ?_
  change ((z ^ (0 : ℤ) : Circle) : ℂ) * conj (((z ^ b : Circle) : ℂ) * conj w) =
    ((z ^ (-b) : Circle) : ℂ) * w
  rw [map_mul, Complex.conj_conj, zpow_neg, Circle.coe_inv_eq_conj]
  simp

/-- The diffeomorphism with the parameters `1`, `0` and the identity is the identity. -/
theorem apply_trivial (p : Circle × ℂ) : solidTorusLinear 1 0 AlgEquiv.refl p = p :=
  Prod.ext (zpow_one p.1) (by change ((p.1 ^ (0 : ℤ) : Circle) : ℂ) * p.2 = p.2; simp)

/-! ### Computed values and fixed points -/

/-- A full twist moves the point `2` of the meridian disc over `i` to `2 i`, and a full twist the
other way moves it to `-2 i`. -/
theorem apply_twist {z : Circle} (hz : (z : ℂ) = Complex.I) :
    solidTorusLinear 1 1 AlgEquiv.refl (z, 2) = (z, 2 * Complex.I) ∧
      solidTorusLinear 1 (-1) AlgEquiv.refl (z, 2) = (z, -2 * Complex.I) := by
  constructor
  · refine Prod.ext (zpow_one z) ?_
    change ((z ^ (1 : ℤ) : Circle) : ℂ) * 2 = 2 * Complex.I
    rw [zpow_one, hz, mul_comm]
  · refine Prod.ext (zpow_one z) ?_
    change ((z ^ (-1 : ℤ) : Circle) : ℂ) * 2 = -2 * Complex.I
    rw [zpow_neg_one, Circle.coe_inv_eq_conj, hz, Complex.conj_I]
    ring

/-- The diffeomorphism that reverses both the core and the meridians is an involution of the
boundary torus with the four fixed points `(±1, ±1)`. -/
theorem fixed_iff (z u : Circle) :
    solidTorusLinear (-1) 0 Complex.conjAe (z, u) = (z, (u : ℂ)) ↔ z ^ 2 = 1 ∧ u ^ 2 = 1 := by
  have h (v : Circle) : v⁻¹ = v ↔ v ^ 2 = 1 := by rw [sq, inv_eq_iff_mul_eq_one]
  have hu : ((z ^ (0 : ℤ) : Circle) : ℂ) * conj (u : ℂ) = u ↔ u⁻¹ = u := by
    rw [zpow_zero, Circle.coe_one, one_mul, ← Circle.coe_inv_eq_conj, Circle.coe_inj]
  rw [Prod.ext_iff]
  change z ^ (-1 : ℤ) = z ∧ ((z ^ (0 : ℤ) : Circle) : ℂ) * conj (u : ℂ) = u ↔ _
  rw [hu, zpow_neg_one, h, h]

end Published3.SolidTorusLinearSanity
