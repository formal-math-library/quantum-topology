import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Evaluation of rational functions at a point

* `QuantumGroup.regularAt k a`: the rational functions in `v` that are regular at `a`.
* `QuantumGroup.evalAt k a`: their evaluation at `a`.
-/

noncomputable section
universe u

namespace QuantumGroup

variable (k : Type u) [Field k]

/-- The rational functions regular at `a`: those whose reduced denominator does not vanish at `a`,
the local ring of `k[v]` at `v - a` inside `k(v)`. It contains the Laurent polynomials when `a` is
invertible.

See more: kolb-quantum-symmetric-kac p.38
Convention: Kolb's ring `A` for `a = 1`; any point `a` is allowed. Where the entry has `k[v, v⁻¹]`, it is, at `a ≠ 0`, its localisation at the kernel of `v ↦ a`, which gives the same specialisation (`mem_regularAt_iff_laurent`, `nonempty_tensor_evalAt_equiv`); `a = 0` is outside the entry's domain. -/
def regularAt (a : k) : Subalgebra k (RatFunc k) where
  carrier := {f | Polynomial.eval₂ (RingHom.id k) a (RatFunc.denom f) ≠ 0}
  mul_mem' {x y} hx hy h := by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_mul_dvd x y) h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this
  add_mem' {x y} hx hy h := by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_add_dvd x y) h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this
  algebraMap_mem' c := by
    simp only [Polynomial.eval₂_id, ne_eq, RatFunc.algebraMap_eq_C, Set.mem_ofPred_eq,
      RatFunc.denom_C, Polynomial.eval_one, one_ne_zero, not_false_eq_true]

/-- Evaluation at `a` of a rational function regular at `a`: the algebra map that sends `v` to `a`.
It makes `k` a module over the local ring; on Laurent polynomials, for `a` invertible, it is the
substitution of `a` for `v`.

See more: ganev-jordan-safronov p.6
See more: ganev-jordan-safronov p.7
See more: kolb-quantum-symmetric-kac p.38
Convention: the entry's map on Laurent polynomials, for `a ≠ 0`, is taken on its largest domain, the local ring of rational functions regular at `a`, which is Kolb's ring for `a = 1`, the one extension, with the same specialisation; any point `a` is allowed, `a = 0` being outside the entry's domain. -/
def evalAt (a : k) : regularAt k a →ₐ[k] k where
  toFun f := RatFunc.eval (RingHom.id k) a f
  map_one' := RatFunc.eval_one _ _
  map_mul' x y := RatFunc.eval_mul _ _ x.2 y.2
  map_zero' := RatFunc.eval_zero _ _
  map_add' x y := RatFunc.eval_add _ _ x.2 y.2
  commutes' c := by
    change RatFunc.eval (RingHom.id k) a (algebraMap k (RatFunc k) c) = c
    simp only [RatFunc.algebraMap_eq_C, RatFunc.eval_C, RingHom.id_apply]

end QuantumGroup
