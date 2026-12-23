/-
Proof of Müger's factorization theorem for modular categories.
-/
import Canon.TensorCat.ModularFactorization.Statements
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.TwistCentralize

/-!
# A modular category is the product of a modular subcategory and its centralizer: proof

The four parts of the theorem are lemmas of the library:

* the centralizer of a modular subcategory of a modular category is modular
  (`TensorCat.IsModularSubcategory.centralizer`), a consequence of the double centralizer
  theorem for the classes of simple objects;
* the tensor product functor exhibits the category as the Deligne product of a modular
  subcategory and its centralizer (`TensorCat.isDeligneProduct_tensor_centralizer`);
* this functor is braided for the product braiding, because the two subcategories centralize
  each other (`TensorCat.isProdBraided_tensor_centralizer`);
* the twist is multiplicative on two objects that centralize each other
  (`TensorCat.IsTwist.app_tensor_of_centralize`).
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Müger's factorization theorem for modular categories.** The centralizer of a modular
subcategory `D` of a modular category `C` with split simple objects is a modular subcategory,
and the tensor product functor on the product of `D` and its centralizer exhibits `C` as their
Deligne product, is braided, and carries the inherited twists to the twist of `C`.

Route: Lemma 3.5 of the source, the modularity of the centralizer, is
`TensorCat.IsModularSubcategory.centralizer`; it rests on Theorem 3.2, the double centralizer
theorem, in the form `Pivotal.centralizer_centralizer_eq` for the classes of simple objects, and on
Lemma 2.13, `Pivotal.sum_trace_mul_trace_monodromy`. Proposition 4.1, quoted there from Corollary
7.8 of Müger's second paper on subfactors and categories, is
`TensorCat.isDeligneProduct_tensor_centralizer` for the morphism spaces and
`TensorCat.isProdBraided_tensor_centralizer` for the braiding; the ribbon part is
`TensorCat.IsTwist.app_tensor_of_centralize`. Departure: that the subcategory and its centralizer
generate the category is not deduced from Theorem 3.2 and Lemma 2.8 by the chain of centralizers of
the source, but from Lemma 2.13 and the invertibility of the S-matrix of the subcategory, in
`Pivotal.exists_iso_tensor_of_isUnit_det`, by which each simple object is the tensor product of a
simple object of the subcategory and one of its centralizer. -/
theorem isModularSubcategory_centralizer_and_isDeligneProduct_proved
    {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [D.IsMonoidal] (hD : IsModularSubcategory k θ D) :
    IsModularSubcategory k θ (centralizer D) ∧
      IsDeligneProduct k ((D.ι.prod (centralizer D).ι) ⋙ tensor C) ∧
      IsProdBraided ((D.ι.prod (centralizer D).ι) ⋙ tensor C) ∧
      ∀ (Y : D.FullSubcategory) (X : (centralizer D).FullSubcategory),
        θ.hom.app (((D.ι.prod (centralizer D).ι) ⋙ tensor C).obj (Y, X)) =
          ((D.ι.prod (centralizer D).ι) ⋙ tensor C).map
            (Prod.mkHom ((restrictTwist D θ).hom.app Y)
              ((restrictTwist (centralizer D) θ).hom.app X)) := by
  classical
  obtain ⟨hfus, hdual, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  obtain ⟨hfin, -⟩ := hC.2
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine ⟨IsModularSubcategory.centralizer k θ hC hsplit D hD, ?_,
    isProdBraided_tensor_centralizer D, fun Y X => ?_⟩
  · exact isDeligneProduct_tensor_centralizer k θ hC.1 hsplit D
      (Finset.univ.filter fun a => D a.out) (fun a => by simp)
      ((isModularSubcategory_iff_isUnit_det k θ D hdual hC.1 _ (fun a => by simp)).mp hD)
  · exact hC.1.2.1.app_tensor_of_centralize (X.property Y.obj Y.property).symm

end TensorCat
