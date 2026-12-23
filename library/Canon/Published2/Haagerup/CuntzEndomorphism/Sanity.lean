import Canon.Lemmas.Links2.CuntzAlgebra.Nontrivial
import Canon.Published2.Haagerup.CuntzEndomorphism

/-!
# Tests for Izumi's endomorphism

* The automorphisms are an action of the group of order three by translations, and the action is faithful.
* The fusion rules of the Haagerup subfactor: `ρ ρ` is the direct sum of the identity and of the `α g ρ`, and
  `α g ρ = ρ α (-g)`.
* The endomorphism is injective and not surjective, and `s* ρ (s)` is the inverse of its dimension.
-/

namespace Published2.Haagerup.CuntzEndomorphismSanity

open CuntzAlgebra

/-! ### The action -/

/-- The action fixes `s` and translates the `t h`. -/
theorem alpha_gen (g h : ZMod 3) :
    alpha g (gen (some h)) = gen (some (h - g)) ∧ alpha g (gen none) = gen none := by
  have h1 : ∀ g h : ZMod 3, h + (g + g) = h - g := by decide
  refine ⟨(Izumi.action_gen g (some h)).trans ?_, Izumi.action_gen g none⟩
  rw [Izumi.alphaFamily, Option.map_some, h1]

/-- The automorphisms are an action of the group. -/
theorem alpha_add (g h : ZMod 3) (x : CuntzAlgebra (Option (ZMod 3))) :
    alpha 0 x = x ∧ alpha (g + h) x = alpha g (alpha h x) :=
  ⟨DFunLike.congr_fun Izumi.action_zero x, DFunLike.congr_fun (Izumi.action_add g h) x⟩

/-- Different generators are different elements. -/
theorem gen_injective {ι : Type*} [Fintype ι] : Function.Injective (gen : ι → CuntzAlgebra ι) :=
  fun i j h => by
    by_contra hij
    have : Nonempty ι := ⟨i⟩
    have h1 := isCuntzFamily_gen.star_mul_of_ne (v := gen) hij
    rw [← h, isCuntzFamily_gen.star_mul_self] at h1
    exact one_ne_zero h1

/-- The action is faithful. -/
theorem alpha_injective : Function.Injective alpha := fun g h hgh => by
  have h1 := DFunLike.congr_fun hgh (gen (some 0))
  rw [(alpha_gen g 0).1, (alpha_gen h 0).1, zero_sub, zero_sub] at h1
  exact neg_injective (Option.some_injective _ (gen_injective h1))

/-! ### The endomorphism -/

/-- The product `ρ ρ` is the direct sum of the identity and of the endomorphisms `α g ρ`. -/
theorem rho_rho (x : CuntzAlgebra (Option (ZMod 3))) : rho (rho x) = gen none * x * star (gen none) +
    ∑ g, gen (some g) * alpha g (rho x) * star (gen (some g)) := by
  have h := DFunLike.congr_fun (Izumi.endo_endo isSolution_structureConstant (by decide)) x
  rw [IsCuntzFamily.sumHom_apply, Fintype.sum_option] at h
  exact h

/-- The endomorphism inverts the action. -/
theorem alpha_rho (g : ZMod 3) (x : CuntzAlgebra (Option (ZMod 3))) :
    alpha g (rho x) = rho (alpha (-g) x) :=
  DFunLike.congr_fun (Izumi.action_endo isSolution_structureConstant g) x

/-- The inverse of the dimension `(3 + √13) / 2`. -/
theorem star_s_mul_rho_s : star (gen none) * rho (gen none) = ((√13 - 3) / 2 : ℂ) • 1 := by
  have h := Izumi.s_mul_rho_s (A := structureConstant) (isCuntzFamily_gen (ι := Option (ZMod 3)))
  rw [dim_inv, dim_eq] at h
  rw [show rho (gen none) = _ from lift_gen _ none, h]
  congr 1
  push_cast
  ring

/-- The images of the `t g` on the range of `s`. -/
theorem rho_t_mul_s (g : ZMod 3) : rho (gen (some g)) * gen none = gen (some (-g)) * gen none := by
  rw [show rho (gen (some g)) = _ from lift_gen _ (some g)]
  exact Izumi.rho_t_mul_s isCuntzFamily_gen g

/-- The identity is embedded in `ρ ρ` by `s`. -/
theorem rho_rho_mul_s (x : CuntzAlgebra (Option (ZMod 3))) : rho (rho x) * gen none = gen none * x := by
  have h := isCuntzFamily_gen (ι := Option (ZMod 3))
  rw [rho_rho, add_mul, Finset.sum_mul, Finset.sum_eq_zero, add_zero, mul_assoc, h.star_mul_self, mul_one]
  intro g _
  rw [mul_assoc, h.star_mul_of_ne (by simp), mul_zero]

/-- The endomorphism is injective. -/
theorem rho_injective : Function.Injective rho := fun x y h => by
  have h1 : ∀ x, star (gen none) * (rho (rho x) * gen none) = x := fun x => by
    rw [rho_rho_mul_s, ← mul_assoc, isCuntzFamily_gen.star_mul_self, one_mul]
  rw [← h1 x, ← h1 y, h]

/-- The endomorphism is no automorphism. -/
theorem not_surjective_rho : ¬ Function.Surjective rho := fun h => by
  have hv := isCuntzFamily_gen (ι := Option (ZMod 3))
  -- the isometry `t 0` is of the form `ρ (ρ x)`
  obtain ⟨y, hy⟩ := h (gen (some 0))
  obtain ⟨x, rfl⟩ := h y
  have h1 := congrArg (star (gen none) * ·) (rho_rho_mul_s x)
  simp only [hy, ← mul_assoc, hv.star_mul_self, one_mul, hv.star_mul_of_ne (i := none) (j := some 0) (by simp),
    zero_mul] at h1
  rw [← h1, map_zero, map_zero] at hy
  have h2 := hv.star_mul_self (some 0)
  rw [← hy, mul_zero] at h2
  exact zero_ne_one h2

end Published2.Haagerup.CuntzEndomorphismSanity
