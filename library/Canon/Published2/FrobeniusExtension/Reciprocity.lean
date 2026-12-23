import Canon.Lemmas.Links2.FrobeniusExtension.Reciprocity
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Frobenius reciprocity for a Frobenius extension

Along a ring extension `A/S` a bimodule with a right action of `A` restricts to one with a right
action of `S`, and a bimodule `W` with a right action of `S` induces the bimodule `W ⊗_S A`. For
every extension induction is left adjoint to restriction; for a Frobenius extension it is right
adjoint as well.

## Main definition

* `Published2.FrobeniusSystem.reciprocity`: the bijection of the second adjunction.
-/

open CategoryTheory TensorProduct ModuleCat.Algebra Subfactor

universe w u

namespace Published2.FrobeniusSystem

variable {k : Type w} [CommRing k] {S A D : Type u} [Ring S] [Ring A] [Ring D] [Algebra k S]
  [Algebra k A] [Algebra k D] {f : S →ₐ[k] A}

/-- **Frobenius reciprocity** for a Frobenius extension `A/S`, given by `f : S → A` with a
Frobenius system `(E, x, y)`. Let `V` be a `D`-`A`-bimodule and `W` a `D`-`S`-bimodule. The maps of
`D`-`S`-bimodules from the restriction of `V` to `W` correspond, linearly over the ground ring `k`,
to the maps of `D`-`A`-bimodules from `V` to the induced bimodule `W ⊗_S A`: restriction is left
adjoint to induction. A map `g` corresponds to `v ↦ ∑ g (v x i) ⊗ y i`, and a map `h` to
`h` followed by `w ⊗ a ↦ w E a`.

See more: khovanov-link-homology-frobenius p.1
Convention: for right modules, with an algebra `D` acting on the left throughout; the source has left modules over commutative rings. -/
noncomputable def reciprocity (F : FrobeniusSystem f) (V : ModuleCat.{u} (D ⊗[k] Aᵐᵒᵖ))
    (W : ModuleCat.{u} (D ⊗[k] Sᵐᵒᵖ)) :
    ((restrictBimod (AlgHom.id k D) f).obj V ⟶ W) ≃ₗ[k]
      (V ⟶ bimodTensor W (algBimod f (AlgHom.id k A))) where
  toFun g := F.toInduced g
  invFun h := (restrictBimod (AlgHom.id k D) f).map h ≫ F.ofInduced W
  map_add' g g' := F.toInduced_add g g'
  map_smul' c g := F.toInduced_smul c g
  left_inv g := F.map_toInduced_comp g
  right_inv h := F.toInduced_map_comp h

end Published2.FrobeniusSystem
