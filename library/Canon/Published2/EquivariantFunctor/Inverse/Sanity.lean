/-
Tests for the inverse of an equivariant equivalence.
-/
import Canon.Published2.EquivariantFunctor.Examples
import Canon.Published2.EquivariantFunctor.Inverse

/-!
# Tests for `Published2.EquivariantFunctor.inverse`

The inverse of the equivariant functor of a permutation is that of the inverse permutation; the
inverse of the equivariant functor of a character is that of the inverse character.
-/

namespace Published2.EquivariantFunctorSanity

open CategoryTheory TensorCat EquivariantFunctor

universe w u

variable {G : Type w} [Group G]

/-- The inverse of the equivariant functor of a permutation that commutes with the action is given
by the inverse permutation. -/
theorem inverse_ofMap_obj {X : Type u} [MulAction G X] (π : Equiv.Perm X)
    (hπ : ∀ (g : G) (x : X), π (g • x) = g • π x) (x : X) :
    (EquivariantFunctor.inverse (Discrete.equivalence π) (ofMap π hπ).iso
      (ofMap π hπ).isEquivariant).functor.obj ⟨x⟩ = ⟨π.symm x⟩ :=
  rfl

/-- The inverse of the equivariant functor of a character has the isomorphisms of the inverse
character. -/
theorem inverse_ofHom_iso {A : Type u} [CommGroup A] (c : G →* A) (g : G) :
    ((EquivariantFunctor.inverse CategoryTheory.Equivalence.refl (ofHom c).iso
      (ofHom c).isEquivariant).iso g).hom.app (SingleObj.star A) =
        ((ofHom c⁻¹).iso g).hom.app (SingleObj.star A) := by
  change 1 * ((c g)⁻¹ * (1 : A)) = (c g)⁻¹
  rw [mul_one, one_mul]

end Published2.EquivariantFunctorSanity
