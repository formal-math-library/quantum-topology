import Canon.Lemmas.Links2.FrobeniusExtension.Element

/-!
# The coevaluation of a Frobenius extension

Let `(E, x, y)` be a Frobenius system of the ring extension `A/S`. The element `∑ x i ⊗ y i` of
`A ⊗_S A` does not depend on the dual bases, and it commutes with `S`, so it is the value at `1` of
a map `S → A ⊗_S A` of bimodules.

## Main definition

* `Published2.FrobeniusSystem.coevaluation`: this map.
-/

open CategoryTheory TensorProduct ModuleCat.Algebra Subfactor

universe w u

namespace Published2.FrobeniusSystem

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  {f : S →ₐ[k] A}

/-- The **coevaluation** `S → A ⊗_S A`, `s ↦ ∑ s x i ⊗ y i`, of a Frobenius system `(E, x, y)` of
the ring extension `A/S`. It is a map of `S`-`S`-bimodules.

See more: standard notion (Kadison, Szlachányi, Dual bialgebroids for depth two ring extensions,
arXiv:math/0108067, Section 6) -/
noncomputable def coevaluation (F : FrobeniusSystem f) :
    regularBimod k S ⟶ bimodTensor (algBimod f f) (algBimod f f) :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun s => ∑ i, bimodTensor.tmul
        (algBimod.equiv f f (f ((regularBimod.equiv k S).symm s) * F.x i))
        (algBimod.equiv f f (F.y i)))
      (fun s t => by
        simp only [map_add, add_mul, bimodTensor.add_tmul, Finset.sum_add_distrib]))
    (fun s t r => by
      simp only [AddMonoidHom.mk'_apply, regularBimod.equiv_symm_smul, map_mul]
      rw [F.sum_mul_tmul]
      simp only [Finset.smul_sum, bimodTensor.smul_tmul, algBimod.smul_equiv, map_one, one_mul,
        mul_one, MulOpposite.unop_one, mul_assoc])

end Published2.FrobeniusSystem
