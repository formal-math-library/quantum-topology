/-
The monoidal equivalence of the comodules over a commutative Hopf algebra and the representations of
the affine group scheme.
-/
import Canon.Lemmas.Links2.GroupFunctor.SameAction
import Canon.Published2.GroupFunctor.Comodule
import Canon.Published2.GroupFunctor.Monoidal

/-!
# The equivalence of comodules and representations

For a commutative Hopf algebra `H` over a field the right comodules over `H` and the representations
of the affine group scheme `Spec H` form equivalent monoidal categories.

## Main definitions

* `Published2.GroupFunctor.Rep.comodEquivalence`: the equivalence of the two categories.
* `Published2.GroupFunctor.Rep.monoidalOfComod`: it carries tensor products to tensor products.
-/

universe u

open CategoryTheory TensorProduct MonoidalCategory

noncomputable section

namespace Published2.GroupFunctor.Rep

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The **equivalence of comodules and representations**: the right comodules over a commutative
Hopf algebra `H` and the representations of the affine group scheme `Spec H` are equivalent, with
the same vector spaces and the same linear maps.

Original citation: Waterhouse, Introduction to Affine Group Schemes.
See more: Ciappara and Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791, Proposition 2.4 and Remark 2.5; Baumann and Riche, Notes on the
geometric Satake equivalence, arXiv:1703.07288; Riche, Lectures on modular representation theory of
reductive algebraic groups -/
def comodEquivalence : Comod.{u, u, u} k H ≌ Rep (AffineGroup.points k H) where
  functor := ofComod k H
  inverse := toComod k H
  unitIso := NatIso.ofComponents fun M => Comod.isoOfLinearEquiv (LinearEquiv.refl k M) <|
    LinearMap.ext fun v => (comm_comodHom_universalPoint M v).trans
      (LinearMap.congr_fun (LinearMap.rTensor_id H M) (M.coact v)).symm
  counitIso := NatIso.ofComponents fun V => isoOfAct (V := V) _ _ fun R g =>
    hom_ext_one_tmul fun v => (comodHom_apply ((toComod k H).obj V) g v).trans
      (comm_lTensor_universalCoact V g v)

/-- The representation of the unit comodule is trivial. -/
private def unitIso : trivial (AffineGroup.points k H) k ≅ (ofComod k H).obj (Comod.unitObj k H) :=
  isoOfAct (V := k) _ _ fun _ g => (comodHom_unitObj g).symm

/-- The representation of a tensor product of comodules is the tensor product. -/
private def tensorIso (M N : Comod.{u, u, u} k H) :
    tensorObj ((ofComod k H).obj M) ((ofComod k H).obj N) ≅
      (ofComod k H).obj (Comod.tensorObj M N) :=
  isoOfAct (V := M ⊗[k] N) _ _ fun _ g => (comodHom_tensorObj M N g).symm

/-- The functor from comodules to representations is **monoidal**: the representation of the tensor
product of two comodules is the tensor product of their representations, and that of the unit
comodule is the trivial representation on `k`; both isomorphisms are identities of vector spaces.

Original citation: Waterhouse, Introduction to Affine Group Schemes.
See more: Ciappara and Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791, Proposition 2.4 and Remark 2.5; Baumann and Riche, Notes on the
geometric Satake equivalence, arXiv:1703.07288; Riche, Lectures on modular representation theory of
reductive algebraic groups -/
instance monoidalOfComod : (ofComod k H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso k H
      μIso := tensorIso k H
      μIso_hom_natural_left := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl) }

end Published2.GroupFunctor.Rep
