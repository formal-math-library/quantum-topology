/-
Representations of the Hecke algebras on the tensor powers of an object.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.Links3.KazhdanWenzl.Adjacent

/-!
# Hecke algebras on the tensor powers of an object

An endomorphism `T` of `X ⊗ X` that satisfies the braid relation on `X ⊗ X ⊗ X` and a quadratic
relation acts on all neighbouring factors of `X^{⊗n}`, and these operators represent the Hecke
algebra on `n` strands.  Kazhdan and Wenzl start from an idempotent `a` of `X ⊗ X` and take
`T = q - (1 + q) a`.

* `heckeRep T`: the representation of the Hecke algebra given by `T`.
* `idempotentRep q γ a`: the representation of the Hecke algebra given by an idempotent `a`.
-/

namespace Published3.KazhdanWenzl

open CategoryTheory MonoidalCategory BraidRep

universe w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

/-- The **representation of the Hecke algebra on a tensor power** given by an endomorphism `T` of
`X ⊗ X` with `T² = a T + b` that satisfies the braid relation on `X ⊗ X ⊗ X`: the algebra
homomorphism from the Hecke algebra on `n` strands to the endomorphisms of `X^{⊗n}` that sends the
generator with index `i` to `ι^{⊗i} ⊗ T ⊗ ι^{⊗(n-i-2)}`.

Convention: wider than the source, which takes `T² = (q - 1) T + q` and a vector space `X`; products of endomorphisms are composites, the right factor first.

See more: jordans-sl-n-type p.11 -/
def heckeRep {a b : k} (T : X ⊗ X ⟶ X ⊗ X) (hT : T ≫ T = a • T + b • 𝟙 (X ⊗ X))
    (hbraid : onFirst T X ≫ X ◁ T ≫ onFirst T X = X ◁ T ≫ onFirst T X ≫ X ◁ T) (n : ℕ) :
    HeckeAlgebraB k a b n →ₐ[k] End (tensorPow X n) :=
  HeckeAlgebraB.lift a b (adjacent T n) (adjacent_quadratic hT n) (adjacent_braid T hbraid n)
    (adjacent_comm T n)

/-- The **representation of the Hecke algebra given by an idempotent** `a` of `X ⊗ X` that
satisfies the relation of Kazhdan and Wenzl with `γ = q / (1 + q)²`: the algebra homomorphism from
the Hecke algebra with parameter `q` on `n` strands to the endomorphisms of `X^{⊗n}` that sends
the idempotent generator `e_i = (q - g_i) / (1 + q)` to `ι^{⊗i} ⊗ a ⊗ ι^{⊗(n-i-2)}`, that is the
generator `g_i` to `q - (1 + q) a` on these factors.

Convention: any linear monoidal category over a commutative ring and any idempotent, without a star; the relation of `γ` and `q` makes `1 + q` invertible.

See more: jordans-sl-n-type p.17 -/
def idempotentRep (q γ : k) (hγ : γ * (1 + q) ^ 2 = q) (a : X ⊗ X ⟶ X ⊗ X) (ha : a ≫ a = a)
    (hrel : BraidRelation γ a) (n : ℕ) : HeckeAlgebraB k (q - 1) q n →ₐ[k] End (tensorPow X n) :=
  heckeRep (q • 𝟙 (X ⊗ X) - (1 + q) • a) (generator_quadratic q ha)
    (generator_braid hγ ha hrel) n

end Published3.KazhdanWenzl
