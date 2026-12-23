import Canon.RingTheory.Frobenius.Form

universe u v

namespace FrobeniusForm

variable {B : Type u} {A : Type v} [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- `t̂(a₁ + a₂) = t̂(a₁) + t̂(a₂)`: the bijection `dualEquiv` of a Frobenius form is additive.
Catalogue: qt-def-frobenius-form. -/
theorem dualEquiv_add (t : FrobeniusForm B A) (a₁ a₂ : A) :
    t.dualEquiv (a₁ + a₂) = t.dualEquiv a₁ + t.dualEquiv a₂ :=
  LinearMap.ext fun a' => by
    rw [LinearMap.add_apply]
    change t.toLinearMap (a' * (a₁ + a₂)) = t.toLinearMap (a' * a₁) + t.toLinearMap (a' * a₂)
    rw [mul_add, map_add]

/-- `t̂(x a)(a') = t̂(a)(a' x)`: `dualEquiv` is left `A`-linear, `A` acting on `Hom_B(A, B)` by
`(x f)(a') = f(a' x)`.
Catalogue: qt-def-frobenius-form. -/
theorem dualEquiv_mul_apply (t : FrobeniusForm B A) (x a a' : A) :
    t.dualEquiv (x * a) a' = t.dualEquiv a (a' * x) := by
  change t.toLinearMap (a' * (x * a)) = t.toLinearMap (a' * x * a)
  rw [mul_assoc]

/-- `t̂(a (b • 1))(a') = t̂(a)(a') b`: `dualEquiv` is right `B`-linear, `B` acting on the right of
`A` by `a (b • 1)` and on the right of `Hom_B(A, B)` by `(f b)(a') = f(a') b`.
Catalogue: qt-def-frobenius-form. -/
theorem dualEquiv_mul_smul_one_apply (t : FrobeniusForm B A) (a : A) (b : B) (a' : A) :
    t.dualEquiv (a * (b • 1)) a' = t.dualEquiv a a' * b := by
  change t.toLinearMap (a' * (a * (b • 1))) = t.toLinearMap (a' * a) * b
  rw [← mul_assoc, t.map_mul_smul_one]

/-- The bijection `dualEquiv` of a Frobenius form is an additive equivalence
`A ≃+ Hom_B(A, B)` that is left `A`-linear and right `B`-linear: an isomorphism of
`(A, B)`-bimodules.
Catalogue: qt-def-frobenius-form. -/
theorem exists_addEquiv_dualEquiv (t : FrobeniusForm B A) :
    ∃ e : A ≃+ (A →ₗ[B] B), ⇑e = t.dualEquiv ∧
      (∀ x a a' : A, e (x * a) a' = e a (a' * x)) ∧
      (∀ (a : A) (b : B) (a' : A), e (a * (b • 1)) a' = e a a' * b) :=
  ⟨{ t.dualEquiv with map_add' := t.dualEquiv_add }, rfl, t.dualEquiv_mul_apply,
    t.dualEquiv_mul_smul_one_apply⟩

end FrobeniusForm
