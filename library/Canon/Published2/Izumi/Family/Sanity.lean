import Canon.Lemmas.Links2.CuntzAlgebra.Nontrivial
import Canon.Lemmas.Links2.Izumi.OrderThree
import Canon.Published2.Haagerup.Index
import Canon.Published2.Izumi.Family
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for Izumi's formulas

* The dimension is the positive solution of `d² = n d + 1`. It is the golden ratio for the trivial group,
  and for the group of order three it is one less than the index of the Haagerup subfactor.
* The automorphisms are an action of the group. For the group of order three they are translations, and for
  a group of exponent two the action is trivial.
* The endomorphism sends a Cuntz family to a Cuntz family when the structure constants solve Izumi's
  equations. For the trivial group, the case of the Fibonacci category, the only such constant is `-d⁻¹`.
* The matrix coefficients of the images of the generators, and the relation `α g ρ = ρ α (-g)`.
-/

namespace Published2.Izumi.FamilySanity

/-! ### The dimension -/

theorem eq_dim_iff (G : Type*) [Fintype G] (x : ℝ) :
    x = dim G ↔ 0 < x ∧ x ^ 2 = Fintype.card G * x + 1 := by
  refine ⟨fun h => h ▸ ⟨dim_pos G, dim_sq G⟩, fun ⟨h0, h⟩ => ?_⟩
  have h1 := dim_sq G
  have h2 := dim_pos G
  have h3 : (x - dim G) * (x * dim G + 1) = 0 := by linear_combination dim G * h - x * h1
  refine sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right ?_)
  positivity

theorem dim_unit : dim Unit = Real.goldenRatio := by
  norm_num [dim, Real.goldenRatio]

theorem dim_add_one : dim (ZMod 3) + 1 = Haagerup.index := by
  rw [Haagerup.dim_eq, Haagerup.index]
  ring

variable {G : Type*} [AddCommGroup G]

/-! ### The automorphisms -/

section Alpha

variable {𝔄 : Type*} (v : Option G → 𝔄)

theorem alphaFamily_zero_add (g h : G) :
    alphaFamily 0 v = v ∧ alphaFamily (g + h) v = alphaFamily g (alphaFamily h v) :=
  ⟨alphaFamily_zero v, alphaFamily_add g h v⟩

theorem alphaFamily_of_exponent_two (g : G) (hg : g + g = 0) : alphaFamily g v = v := by
  funext i
  cases i <;> simp [alphaFamily, hg]

theorem alphaFamily_order_three (v : Option (ZMod 3) → 𝔄) (g h : ZMod 3) :
    alphaFamily g v (some h) = v (some (h - g)) ∧ alphaFamily g v none = v none := by
  refine ⟨congrArg (fun x => v (some x)) ?_, rfl⟩
  revert g h
  decide

end Alpha

/-! ### The endomorphism -/

variable [Fintype G] {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- For solutions of Izumi's equations the images of a Cuntz family are a Cuntz family. -/
theorem isCuntzFamily_of_isSolution [DecidableEq G] {A : G → G → ℂ} (hA : IsSolution A) {v : Option G → 𝔄}
    (hv : IsCuntzFamily v) : IsCuntzFamily (rhoFamily A v) :=
  isCuntzFamily_rhoFamily hv hA

/-- For the trivial group the only structure constant is `-d⁻¹`. -/
theorem isCuntzFamily_rhoFamily_unit_iff [Nontrivial 𝔄] {v : Option Unit → 𝔄} (hv : IsCuntzFamily v)
    (c : ℂ) : IsCuntzFamily (rhoFamily (fun _ _ => c) v) ↔ c = -(dim Unit : ℂ)⁻¹ := by
  have h0 := dim_inv_eq Unit
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h0
  constructor
  · intro h
    have h1 : star (rhoFamily (fun _ _ => c) v none) * (rhoFamily (fun _ _ => c) v (some 0) * v (some 0)) =
        ((√(dim Unit) : ℂ)⁻¹ * ((dim Unit : ℂ)⁻¹ + c)) • 1 := by
      rw [rho_t_mul_t hv]
      simp [mul_add, ← mul_assoc, star_rho_s_mul_s hv, star_rho_s_mul_t hv, hv.star_mul_self, smul_smul,
        ← add_smul, mul_comm c]
    rw [← mul_assoc, h.star_mul_of_ne (by simp), zero_mul, eq_comm, smul_eq_zero, mul_eq_zero] at h1
    have h2 := (h1.resolve_right one_ne_zero).resolve_left (inv_ne_zero (coe_sqrt_dim_ne_zero Unit))
    linear_combination h2
  · rintro rfl
    refine isCuntzFamily_rhoFamily hv ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro h k m
      simp [Subsingleton.elim m 0, Subsingleton.elim h k]
      linear_combination h0
    · intro h x z
      simp [Subsingleton.elim x 0, Subsingleton.elim z 0]
      linear_combination ((dim Unit : ℂ)⁻¹ ^ 2 - (dim Unit : ℂ)⁻¹) * h0

/-- The matrix coefficients of the images of `s` and `t g`. The structure constants are the coefficients
of the image of `t g` between the members `t h`. -/
theorem coefficients [DecidableEq G] (A : G → G → ℂ) {v : Option G → 𝔄} (hv : IsCuntzFamily v) (g h k : G) :
    star (v none) * rhoFamily A v none = (dim G : ℂ)⁻¹ • 1 ∧
      star (v (some h)) * rhoFamily A v none = (√(dim G) : ℂ)⁻¹ • v (some h) ∧
      rhoFamily A v (some g) * v none = v (some (-g)) * v none ∧
      star (v none) * rhoFamily A v (some g) = (√(dim G) : ℂ)⁻¹ • star (v (some (-g))) ∧
      star (v (some h)) * (rhoFamily A v (some g) * v (some k)) = A (h + g) (k + g) • v (some (g + h + k)) :=
  ⟨s_mul_rho_s hv, t_mul_rho_s hv h, rho_t_mul_s hv g, s_mul_rho_t hv g, t_mul_rho_t_mul_t hv g h k⟩

/-- The relation `α g ρ = ρ α (-g)`, on the generators. -/
theorem rhoFamily_alphaFamily_eq (A : G → G → ℂ) (g : G) (v : Option G → 𝔄) :
    rhoFamily A (alphaFamily (-g) v) = alphaFamily g (rhoFamily A v) := by
  rw [rhoFamily_alphaFamily, neg_neg]

end Published2.Izumi.FamilySanity
