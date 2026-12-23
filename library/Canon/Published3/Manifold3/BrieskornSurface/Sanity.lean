/-
Tests for the Brieskorn surface.
-/
import Canon.Manifold3.Brieskorn
import Canon.Published3.Manifold3.BrieskornSurface
import Canon.Published3.Manifold3.BrieskornWeight

/-!
# Tests for the Brieskorn surface

* The points of the surface on the unit sphere form the Brieskorn manifold.
* The origin is the only point of the surface at which all partial derivatives of its equation
  vanish, and they do if all exponents are at least `2`.
* The non-zero complex numbers `t` act on the surface by
  `t • z = (t ^ w₀ z₀, t ^ w₁ z₁, t ^ w₂ z₂)`, where the `wᵢ` are the weights, and every point but
  the origin can be moved to the unit sphere by exactly one positive real number: without the origin
  the surface is a cylinder over the Brieskorn manifold.
* For the exponents `2, 3, 5` the point `(1, -1, 0)` lies on the surface, and `(1, 1, 0)` does not;
  for the exponents `3, 2, 5` the point `(-1, 1, 0)` lies on it.
-/

namespace Published3.BrieskornSurfaceSanity

variable {p : Fin 3 → ℕ}

/-- **The link of the singular point.** -/
theorem brieskornSurface_inter_sphere :
    brieskornSurface p ∩ Metric.sphere 0 1 = Manifold3.brieskornLink p := by
  ext z
  exact ⟨fun h => ⟨by simpa using h.2, h.1⟩, fun h => ⟨h.2, by simpa using h.1⟩⟩

/-- The origin lies on the surface. -/
theorem zero_mem_brieskornSurface (hp : ∀ i, p i ≠ 0) : 0 ∈ brieskornSurface p :=
  Finset.sum_eq_zero fun i _ => zero_pow (hp i)

/-- **The origin is a singular point**: all partial derivatives `pᵢ zᵢ ^ (pᵢ - 1)` vanish there. -/
theorem derivative_zero (hp : ∀ i, 2 ≤ p i) (i : Fin 3) :
    (p i : ℂ) * (0 : EuclideanSpace ℂ (Fin 3)) i ^ (p i - 1) = 0 :=
  mul_eq_zero_of_right _ (zero_pow (by have := hp i; omega))

/-- **The surface is smooth outside the origin**: one of the partial derivatives is not zero. -/
theorem exists_derivative_ne_zero (hp : ∀ i, 1 ≤ p i) {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) :
    ∃ i, (p i : ℂ) * z i ^ (p i - 1) ≠ 0 := by
  by_contra! h
  refine hz (PiLp.ext fun i => ?_)
  rcases mul_eq_zero.1 (h i) with h1 | h1
  · exact absurd (Nat.cast_eq_zero.1 h1) (by have := hp i; omega)
  · exact eq_zero_of_pow_eq_zero h1

/-- The action of a complex number on the coordinates. -/
noncomputable def act (p : Fin 3 → ℕ) (t : ℂ) (z : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => t ^ brieskornWeight p i * z i

/-- **The action of the complex numbers.** -/
theorem act_mem_brieskornSurface (t : ℂ) {z : EuclideanSpace ℂ (Fin 3)}
    (hz : z ∈ brieskornSurface p) : act p t z ∈ brieskornSurface p := by
  have h1 : ∀ i, (t ^ brieskornWeight p i * z i) ^ p i = t ^ (∏ j, p j) * z i ^ p i := fun i => by
    rw [mul_pow, ← pow_mul, brieskornWeight, mul_comm (∏ j ∈ _, p j),
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  change ∑ i, (t ^ brieskornWeight p i * z i) ^ p i = 0
  simp only [h1]
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ hz

/-- **Without the origin the surface is a cylinder over the Brieskorn manifold**: exactly one
positive real number moves a given point to the unit sphere. -/
theorem existsUnique_act_mem_brieskornLink (hp : ∀ i, 1 ≤ p i) {z : EuclideanSpace ℂ (Fin 3)}
    (hz : z ∈ brieskornSurface p) (h0 : z ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ act p r z ∈ Manifold3.brieskornLink p := by
  have hw : ∀ i, 1 ≤ brieskornWeight p i := fun i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => Nat.one_le_iff_ne_zero.1 (hp j))
  obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact h0 (PiLp.ext h)
  let f : ℝ → ℝ := fun r => ∑ i, (r ^ brieskornWeight p i * ‖z i‖) ^ 2
  have hnorm : ∀ r : ℝ, 0 ≤ r → ‖act p r z‖ ^ 2 = f r := fun r hr => by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(r : ℂ) ^ brieskornWeight p i * z i‖ ^ 2 = _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
  have hmem : ∀ r : ℝ, 0 < r → (act p r z ∈ Manifold3.brieskornLink p ↔ f r = 1) := fun r hr => by
    rw [← hnorm r hr.le, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, act_mem_brieskornSurface _ hz⟩⟩
  have hmono : ∀ r r' : ℝ, 0 ≤ r → r < r' → f r < f r' := fun r r' hr hrr => by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · gcongr
    · have h1 : 0 < ‖z i₀‖ := norm_pos_iff.2 hi₀
      have h2 : r ^ brieskornWeight p i₀ < r' ^ brieskornWeight p i₀ :=
        pow_lt_pow_left₀ hrr hr (Nat.one_le_iff_ne_zero.1 (hw i₀))
      have h3 : 0 ≤ r ^ brieskornWeight p i₀ := pow_nonneg hr _
      gcongr
  have hcont : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := Finset.sum_eq_zero fun i _ => by
    rw [zero_pow (Nat.one_le_iff_ne_zero.1 (hw i)), zero_mul, zero_pow two_ne_zero]
  let R : ℝ := max 1 ‖z i₀‖⁻¹
  have hR : 1 ≤ f R := by
    have h1 : 0 < ‖z i₀‖ := norm_pos_iff.2 hi₀
    have h2 : 1 ≤ R ^ brieskornWeight p i₀ * ‖z i₀‖ := by
      calc (1 : ℝ) = ‖z i₀‖⁻¹ * ‖z i₀‖ := (inv_mul_cancel₀ h1.ne').symm
        _ ≤ R ^ brieskornWeight p i₀ * ‖z i₀‖ := by
          gcongr
          exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _)
            (Nat.one_le_iff_ne_zero.1 (hw i₀)))
    calc (1 : ℝ) ≤ (R ^ brieskornWeight p i₀ * ‖z i₀‖) ^ 2 := one_le_pow₀ h2
      _ ≤ f R := Finset.single_le_sum (f := fun i => (R ^ brieskornWeight p i * ‖z i‖) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_left _ _) : 0 ≤ R)
    hcont.continuousOn ⟨hf0.le.trans zero_le_one, hR⟩
  have hrpos : 0 < r := lt_of_le_of_ne hr0 fun h => by
    rw [← h, hf0] at hr
    exact zero_ne_one hr
  refine ⟨r, ⟨hrpos, (hmem r hrpos).2 hr⟩, fun r' ⟨hr', hr'm⟩ => ?_⟩
  have h1 := (hmem r' hr').1 hr'm
  rcases lt_trichotomy r' r with h | h | h
  · exact absurd (hmono r' r hr'.le h) (by rw [hr, h1]; exact lt_irrefl _)
  · exact h
  · exact absurd (hmono r r' hr0 h) (by rw [hr, h1]; exact lt_irrefl _)

/-- **Example.**  The point `(1, -1, 0)` for the exponents `2, 3, 5`. -/
theorem mem_brieskornSurface : WithLp.toLp 2 ![1, -1, 0] ∈ brieskornSurface ![2, 3, 5] := by
  simp [brieskornSurface, Fin.sum_univ_three]
  norm_num

/-- **Example.**  The point `(-1, 1, 0)` for the exponents `3, 2, 5`. -/
theorem mem_brieskornSurface_of_odd :
    WithLp.toLp 2 ![-1, 1, 0] ∈ brieskornSurface ![3, 2, 5] := by
  simp [brieskornSurface, Fin.sum_univ_three]
  norm_num

/-- **Non-example.**  The point `(1, 1, 0)` for the exponents `2, 3, 5`. -/
theorem notMem_brieskornSurface : WithLp.toLp 2 ![1, 1, 0] ∉ brieskornSurface ![2, 3, 5] := by
  simp [brieskornSurface, Fin.sum_univ_three]

end Published3.BrieskornSurfaceSanity
