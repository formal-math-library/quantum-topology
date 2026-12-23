import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The conditional expectation implemented by an element

In the basic construction for an inclusion `A ⊆ B` of algebras, the algebra `B` is enlarged by an
idempotent `e` that commutes with `A` and compresses `B` to `A`: one has `e * b * e = E b * e` for a
linear map `E` of `B` onto `A`, the conditional expectation. This file recovers `E` from `e`.

## Main definitions

* `Published.Subfactor.ImplementsExpectation A B e`: the element `e` commutes with `A` and
  compresses `B` to `A`.
* `Published.Subfactor.implementedExpectation h`: the conditional expectation of `B` onto `A` that
  `e` implements.
-/

namespace Published.Subfactor

variable {R C : Type*} [CommSemiring R] [Semiring C] [Algebra R C] {A B : Subalgebra R C} {e : C}

/-- The element `e` of an algebra *implements a conditional expectation* of the subalgebra `B` onto
the subalgebra `A` of `B`: it commutes with `A`, the map `a ↦ a * e` is injective on `A`, and for
every `b` in `B` the product `e * b * e` is `a * e` for an element `a` of `A`.

See more: goodman-hauschild-affine-bmw p.13
See more: banica-principles-operator-algebras p.301
Convention: `e` need not be idempotent; the sources' Jones projections are, and the generators `E` of the Birman–Murakami–Wenzl algebras, with `E ^ 2 = δ • E`, are so up to the factor `δ`. -/
structure ImplementsExpectation (A B : Subalgebra R C) (e : C) : Prop where
  /-- The first subalgebra lies in the second. -/
  le : A ≤ B
  /-- The element commutes with the smaller subalgebra. -/
  commute : ∀ a ∈ A, Commute a e
  /-- An element `a` of the smaller subalgebra is determined by `a * e`. -/
  injOn : Set.InjOn (· * e) (A : Set C)
  /-- The element compresses the larger subalgebra to the smaller one. -/
  exists_mul_eq : ∀ b ∈ B, ∃ a ∈ A, a * e = e * b * e

/-- The *conditional expectation* `E` of `B` onto `A` that is implemented by an element `e`: the
linear map with `E b * e = e * b * e` for every `b` in `B`.

See more: goodman-hauschild-affine-bmw p.13
See more: banica-principles-operator-algebras p.301
Convention: it is unital if `e` is idempotent; if `e * e = δ • e`, it sends `1` to `δ`. -/
noncomputable def implementedExpectation (h : ImplementsExpectation A B e) : B →ₗ[R] A :=
  have hE (b : B) := (h.exists_mul_eq b b.2).choose_spec
  { toFun b := ⟨(h.exists_mul_eq b b.2).choose, (hE b).1⟩
    map_add' b c := Subtype.ext <| h.injOn (hE _).1 (add_mem (hE b).1 (hE c).1) <|
      (hE _).2.trans <| by simp [add_mul, mul_add, (hE b).2, (hE c).2]
    map_smul' r b := Subtype.ext <| h.injOn (hE _).1 (A.smul_mem (hE b).1 r) <|
      (hE _).2.trans <| by simp [(hE b).2] }

end Published.Subfactor
