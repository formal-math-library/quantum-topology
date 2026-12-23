/-
Tests for extensions of balanced functors to the relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.Links3.PrTensor.UnitProduct
import Canon.Lemmas.PrTensor.FamilyTensor
import Canon.Published3.PrTensor.BalancedExtension

/-!
# Tests for `Canon.Published3.PrTensor.BalancedExtension`

* A balanced functor to a locally presentable category has an extension exactly when it is
  cocontinuous and linear in each variable (`nonempty_iff`).
* Extensions are functorial: a transformation of balanced functors induces exactly one
  transformation of their extensions (`existsUnique_natTrans`).  In particular an extension is
  unique up to one isomorphism (`existsUnique_iso`).
* The inverse of the composition with `(m, n) ↦ m ⊠ n`, which is an equivalence by the universal
  property, gives extensions (`exists_functor_eq_inv`).
* On `A ⊠_A N = N` the extension of `F` is `F (𝟙, -)` (`exists_unitProduct_functor_eq`), and the
  extension of `(m, n) ↦ m ⊠ n` is the identity (`exists_functor_eq_id`).
* On vector spaces the zero functor is no extension of the tensor product
  (`vectProduct_functor_ne_zero`).
-/

namespace Published3

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BalancedExtension

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : RelativeDeligneKellyProduct k A M N} {E : Type (u + 1)} [Category.{u} E] [Preadditive E]
  [Linear k E] {F F' : BalancedFunctor k A M N E}

/-- A balanced functor that has an extension is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear (S : BalancedExtension P F) : IsCocontinuousBilinear k F.functor :=
  PrTensorLemmas.isCocontinuousBilinear_of_iso k (BalancedFunctor.functorIso S.iso)
    ⟨fun m => (P.isUniversal.isCocontinuousBilinear.1 m).comp k S.isCocontinuousLinear,
      fun n => (P.isUniversal.isCocontinuousBilinear.2 n).comp k S.isCocontinuousLinear⟩

/-- A balanced functor to a locally presentable category has an extension exactly when it is
cocontinuous and linear in each variable. -/
theorem nonempty_iff [IsLocallyPresentable.{u} E] :
    Nonempty (BalancedExtension P F) ↔ IsCocontinuousBilinear k F.functor := by
  refine ⟨fun ⟨S⟩ => S.isCocontinuousBilinear, fun hF => ?_⟩
  obtain ⟨G, hG, ⟨e⟩⟩ := P.isUniversal.exists_factorization F hF
  exact ⟨⟨G, hG, e⟩⟩

/-- The comparison `G (m ⊠ n) ≅ F (m, n)` of an extension `G` of `F`. -/
def comparison (S : BalancedExtension P F) (m : M) (n : N) :
    S.functor.obj ((P.functor.functor.obj m).obj n) ≅ (F.functor.obj m).obj n :=
  ((BalancedFunctor.functorIso S.iso).app m).app n

/-- The comparison of an extension takes the balancing of `(m, n) ↦ m ⊠ n` to that of `F`. -/
theorem balancing_comp_comparison (S : BalancedExtension P F) (m : M) (a : A) (n : N) :
    S.functor.map (P.functor.balancing m a n).hom ≫ (S.comparison m (a ⊙ₗ n)).hom =
      (S.comparison (m ⊙ᵣ a) n).hom ≫ (F.balancing m a n).hom :=
  S.iso.hom.comm m a n

/-- A transformation `β : F ⟶ F'` of balanced functors induces exactly one transformation `θ` of
their extensions that is `β` on the objects `m ⊠ n`. -/
theorem existsUnique_natTrans [IsLocallyPresentable.{u} E] (S : BalancedExtension P F)
    (S' : BalancedExtension P F') (β : F ⟶ F') :
    ∃! θ : S.functor ⟶ S'.functor, ∀ (m : M) (n : N),
      θ.app ((P.functor.functor.obj m).obj n) ≫ (S'.comparison m n).hom =
        (S.comparison m n).hom ≫ (β.natTrans.app m).app n := by
  obtain ⟨θ, hθ, hu⟩ := P.isUniversal.existsUnique_natTrans S.isCocontinuousLinear
    S'.isCocontinuousLinear (S.iso.hom ≫ β ≫ S'.iso.inv)
  have e : ∀ (m : M) (n : N), θ.app ((P.functor.functor.obj m).obj n) =
      (S.comparison m n).hom ≫ (β.natTrans.app m).app n ≫ (S'.comparison m n).inv := hθ
  refine ⟨θ, fun m n => ?_, fun θ' hθ' => hu θ' fun m n => ?_⟩
  · rw [e, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact ((Iso.eq_comp_inv _).2 (hθ' m n)).trans (Category.assoc _ _ _)

/-- Two extensions of one balanced functor are isomorphic. -/
theorem nonempty_iso [IsLocallyPresentable.{u} E] (S S' : BalancedExtension P F) :
    Nonempty (S.functor ≅ S'.functor) :=
  P.isUniversal.factorization_unique S.isCocontinuousLinear S'.isCocontinuousLinear
    (S.iso ≪≫ S'.iso.symm)

/-- Between two extensions of one balanced functor there is exactly one isomorphism that is
compatible with the comparisons on the objects `m ⊠ n`. -/
theorem existsUnique_iso [IsLocallyPresentable.{u} E] (S S' : BalancedExtension P F) :
    ∃! θ : S.functor ≅ S'.functor, ∀ (m : M) (n : N),
      θ.hom.app ((P.functor.functor.obj m).obj n) ≫ (S'.comparison m n).hom =
        (S.comparison m n).hom := by
  have key : ∀ S S' : BalancedExtension P F, ∃! θ : S.functor ⟶ S'.functor, ∀ (m : M) (n : N),
      θ.app ((P.functor.functor.obj m).obj n) ≫ (S'.comparison m n).hom =
        (S.comparison m n).hom := fun S S' => by
    obtain ⟨θ, hθ, hu⟩ := existsUnique_natTrans S S' (𝟙 F)
    exact ⟨θ, fun m n => (hθ m n).trans (Category.comp_id _),
      fun θ' h => hu θ' fun m n => (h m n).trans (Category.comp_id _).symm⟩
  obtain ⟨θ, hθ, hu⟩ := key S S'
  obtain ⟨η, hη, -⟩ := key S' S
  have h₁ : θ ≫ η = 𝟙 _ := (key S S).unique
    (fun m n => by rw [NatTrans.comp_app, Category.assoc, hη, hθ]) (fun m n => Category.id_comp _)
  have h₂ : η ≫ θ = 𝟙 _ := (key S' S').unique
    (fun m n => by rw [NatTrans.comp_app, Category.assoc, hθ, hη]) (fun m n => Category.id_comp _)
  exact ⟨⟨θ, η, h₁, h₂⟩, hθ, fun θ' h => Iso.ext (hu θ'.hom h)⟩

/-- The universal property makes composition with `(m, n) ↦ m ⊠ n` an equivalence, from cocontinuous
linear functors on `M ⊠_A N` to cocontinuous balanced functors on `M × N`.  Its inverse sends every
`F` to the functor of an extension of `F`. -/
theorem exists_functor_eq_inv [IsLocallyPresentable.{u} E]
    (F : (cocontinuousBalanced k A M N E).FullSubcategory) :
    have := P.isUniversal.isEquivalence E
    ∃ S : BalancedExtension P F.obj,
      S.functor = ((postcompBalanced k E P.functor
        P.isUniversal.isCocontinuousBilinear).inv.obj F).obj := by
  have := P.isUniversal.isEquivalence E
  let Φ := postcompBalanced k E P.functor P.isUniversal.isCocontinuousBilinear
  exact ⟨⟨(Φ.inv.obj F).obj, (Φ.inv.obj F).property,
    (cocontinuousBalanced k A M N E).ι.mapIso (Φ.asEquivalence.counitIso.app F)⟩, rfl⟩

/-- The extension of the universal balanced functor `(m, n) ↦ m ⊠ n` is the identity functor. -/
theorem exists_functor_eq_id : ∃ S : BalancedExtension P P.functor, S.functor = 𝟭 P.carrier :=
  ⟨⟨𝟭 _, PrTensor.isCocontinuousLinear_id k, postcompIdIso P.functor⟩, rfl⟩

/-- On the relative tensor product `A ⊠_A N = N`, whose universal functor is the action, the
extension of a balanced functor `F : A × N → E` is the functor `n ↦ F (𝟙, n)`. -/
theorem exists_unitProduct_functor_eq [Preadditive A] [Linear k A] (hN : IsLocallyPresentable.{u} N)
    (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A N))
    (F : BalancedFunctor k A A N E) (hF : IsCocontinuousBilinear k F.functor) :
    ∃ S : BalancedExtension (unitProduct A N hN h) F, S.functor = F.functor.obj (𝟙_ A) :=
  ⟨⟨F.functor.obj (𝟙_ A), hF.1 (𝟙_ A),
    BalancedFunctor.ofLeftActionPostcompIso h.isRightExactBilinear F⟩, rfl⟩

/-- On vector spaces the constant functor at the zero space is no extension of the tensor
product. -/
theorem vectProduct_functor_ne_zero (k : Type u) [Field k]
    (S : BalancedExtension (vectProduct k) (vectProduct k).functor) :
    S.functor ≠ (Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k PUnit.{u + 1}) := by
  intro h
  have := (vectProduct k).isUniversal.isLocallyPresentable
  obtain ⟨S', h'⟩ := exists_functor_eq_id (P := vectProduct k)
  obtain ⟨e⟩ := nonempty_iso S S'
  exact (isEmpty_const_iso_id k).false (eqToIso h.symm ≪≫ e ≪≫ eqToIso h')

end BalancedExtension

end Published3
