/-
The ring structure of the summands of Khovanov's arc algebra.
-/
import Canon.Lemmas.Links3.Khovanov.ArcMerge
import Canon.Published3.ArcAlgebra.Summand

/-!
# The summands of the arc algebra as rings

The closed one-manifold `W(b) a` of two crossingless matchings is a family of circles, so the
summand `_b(Hⁿ)_a = F(W(b) a)` of the arc algebra is a tensor power of the commutative ring
`A = ℤ[X]/(X²)`, with one factor for every circle.  This makes it a commutative ring.

## Main definitions

* the instance `CommRing (Published3.ArcAlgebra.summand b a)`: the ring `_b(Hⁿ)_a`.
* `Published3.ArcAlgebra.summandEquiv b a`: the isomorphism of this ring with the tensor power of
  `A` over the circles of `W(b) a`.
-/

open KhovanovArc
open scoped TensorProduct DualNumber

noncomputable section

namespace Published3.ArcAlgebra

variable {n : ℕ}

/-- An element of `_b(Hⁿ)_a` as a tensor with one factor in `A` for every circle of `W(b) a`: a
labelling of the circles stands for the tensor product of its labels, where `true` is `X` and
`false` is `1`. -/
def toTensor (b a : Matching n) (x : summand b a) :
    ⨂[ℤ] _ : Circle (vertical n) (verticalState n) a b, ℤ[ε] :=
  ∑ ℓ : Circle (vertical n) (verticalState n) a b → Bool,
    (x : ArcAlgebra n) ⟨(a, b), ℓ⟩ • ⨂ₜ[ℤ] C, if ℓ C then ε else 1

/-- The group `_b(Hⁿ)_a` is the tensor power of `A` over the circles of `W(b) a`. -/
def tensorEquiv (b a : Matching n) :
    summand b a ≃+ ⨂[ℤ] _ : Circle (vertical n) (verticalState n) a b, ℤ[ε] :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (toTensor b a) fun x y => ArcMerge.tensor_add b a x y)
    ⟨fun x y h => Subtype.ext (ArcMerge.eq_of_tensor_eq x.2 y.2 (show toTensor b a x = _ from h)),
      fun t =>
        let ⟨x, hx, h⟩ := ArcMerge.exists_tensor_eq a b t
        ⟨⟨x, hx⟩, h⟩⟩

/-- The unit of the ring `_b(Hⁿ)_a`: the element `_b1_a = 1 ⊗ ⋯ ⊗ 1`. -/
instance (b a : Matching n) : One (summand b a) :=
  ⟨(tensorEquiv b a).symm 1⟩

/-- The product of the ring `_b(Hⁿ)_a`: that of the tensor power. -/
instance (b a : Matching n) : Mul (summand b a) :=
  ⟨fun x y => (tensorEquiv b a).symm (tensorEquiv b a x * tensorEquiv b a y)⟩

/-- The unit of `_b(Hⁿ)_a` is `1 ⊗ ⋯ ⊗ 1`. -/
theorem tensorEquiv_one (b a : Matching n) : tensorEquiv b a 1 = 1 :=
  (tensorEquiv b a).apply_symm_apply _

/-- The product of `_b(Hⁿ)_a` is that of the tensor power. -/
theorem tensorEquiv_mul (b a : Matching n) (x y : summand b a) :
    tensorEquiv b a (x * y) = tensorEquiv b a x * tensorEquiv b a y :=
  (tensorEquiv b a).apply_symm_apply _

/-- The commutative ring `_b(Hⁿ)_a`. -/
instance (b a : Matching n) : CommRing (summand b a) where
  __ := (inferInstance : AddCommGroup (summand b a))
  left_distrib _ _ _ := (tensorEquiv b a).injective (by
    simp only [tensorEquiv_mul, map_add, mul_add])
  right_distrib _ _ _ := (tensorEquiv b a).injective (by
    simp only [tensorEquiv_mul, map_add, add_mul])
  zero_mul _ := (tensorEquiv b a).injective (by simp only [tensorEquiv_mul, map_zero, zero_mul])
  mul_zero _ := (tensorEquiv b a).injective (by simp only [tensorEquiv_mul, map_zero, mul_zero])
  mul_assoc _ _ _ := (tensorEquiv b a).injective (by simp only [tensorEquiv_mul, mul_assoc])
  one_mul _ := (tensorEquiv b a).injective (by
    simp only [tensorEquiv_mul, tensorEquiv_one, one_mul])
  mul_one _ := (tensorEquiv b a).injective (by
    simp only [tensorEquiv_mul, tensorEquiv_one, mul_one])
  mul_comm _ _ := (tensorEquiv b a).injective (by simp only [tensorEquiv_mul, mul_comm])

/-- The natural isomorphism of the summand `_b(Hⁿ)_a = F(W(b) a)` of the arc algebra with the tensor
power `A^⊗I` of `A = ℤ[X]/(X²)`, where `I` is the set of circles of `W(b) a`: a labelling of the
circles by `1` and `X` goes to the tensor product of its labels.  It makes `_b(Hⁿ)_a` a commutative
ring, whose unit `_b1_a` is `1 ⊗ ⋯ ⊗ 1`, and is an isomorphism of rings.

See more: khovanov-crossingless-matchings-cohomology p.5
See more: khovanov-functor-valued-tangles p.14
Convention: `A` is the ring of dual numbers, with `X` its element `ε`. -/
def summandEquiv (b a : Matching n) :
    summand b a ≃+* ⨂[ℤ] _ : Circle (vertical n) (verticalState n) a b, ℤ[ε] where
  toEquiv := (tensorEquiv b a).toEquiv
  map_mul' := tensorEquiv_mul b a
  map_add' := (tensorEquiv b a).map_add

end Published3.ArcAlgebra
