/-
Tests for the canonical algebra of a braided fusion category.
-/
import Canon.Lemmas.Links.TensorCategory.CanonicalAlgebraUnitEnd
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Published.TensorCategory.CanonicalAlgebra

/-!
# Tests for the canonical algebra

* A canonical algebra is unique, and it exists in every Deligne product `A ⊠ A`: it is the direct
  sum of the objects `X* ⊠ X` over the simple objects `X`.
* The unit object has only one morphism to it, up to a factor, so the zero object is not a canonical
  algebra.
* It is commutative, if the first factor of `A ⊠ A` carries the reverse braiding.
* It is the algebra of internal endomorphisms of the unit object of `A`, for the action of `A ⊠ A`
  on `A` by the tensor product, and the tensor product takes it to the coend algebra of `A`.
-/

namespace Published.TensorCategory

namespace CanonicalAlgebraSanity

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat Checks.InternalEnd
open scoped MonObj

universe v

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] [IsFusion k A]

section General

variable {P : Type*} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {T : A × A ⥤ P} [T.Monoidal]

/-- A canonical algebra is unique up to a unique isomorphism of algebras that respects the
canonical maps. -/
theorem existsUnique_iso (F F' : CanonicalAlgebra k T) :
    ∃! e : F.toMon ≅ F'.toMon, ∀ (V : A) [HasRightDual V], F.ι V ≫ e.hom.hom = F'.ι V :=
  F.existsUnique_iso F'

/-- The direct sum of the objects `X* ⊠ X`, one for each isomorphism class of simple objects `X`, is
a canonical algebra, and its canonical maps at the simple objects are the inclusions. -/
theorem exists_iso_biproduct [RightRigidCategory A] [HasFiniteBiproducts P] [Finite (SimpleClass A)]
    (hT : IsDeligneProduct k T) :
    ∃ F : CanonicalAlgebra k T, ∃ e : F.X ≅ ⨁ fun s : SimpleClass A => T.obj (s.outᘁ, s.out),
      ∀ s : SimpleClass A, F.ι s.out ≫ e.hom =
        biproduct.ι (fun s : SimpleClass A => T.obj (s.outᘁ, s.out)) s :=
  CanonicalAlgebra.exists_iso_biproduct hT

variable (F : CanonicalAlgebra k T)

/-- Up to a factor, the unit is the only morphism from the unit object to a canonical algebra. -/
theorem finrank_hom_unit : Module.finrank k (𝟙_ P ⟶ F.X) = 1 :=
  F.finrank_hom_unit

/-- A zero object is not a canonical algebra. -/
theorem not_isZero : ¬ IsZero F.X := fun h => by
  have := finrank_hom_unit F
  have hs : Subsingleton (𝟙_ P ⟶ F.X) := ⟨fun f g => h.eq_of_tgt f g⟩
  rw [Module.finrank_zero_of_subsingleton] at this
  exact zero_ne_one this

/-- A canonical algebra is commutative, if `A ⊠ A` is braided by the reverse braiding of the first
factor and the braiding of the second one. -/
theorem isCommMonObj [BraidedCategory P]
    (hT : @IsProdBraided A _ _ (reverseBraiding A) A _ _ _ P _ _ _ T _) : IsCommMonObj F.X :=
  F.isCommMonObj hT

variable {Φ : P ⥤ A} [Φ.Monoidal] [Φ.Additive] (e : T ⋙ Φ ≅ tensor A) [NatTrans.IsMonoidal e.hom]

/-- Let `A ⊠ A` act on `A` by the functor `Φ` that extends the tensor product. The canonical algebra
is the algebra of internal endomorphisms of the unit object, and `ι_V` corresponds to the evaluation
`V* ⊗ V ⟶ 𝟙`. -/
theorem exists_isUnitEnd : ∃ ev : Φ.obj F.X ⟶ 𝟙_ A, IsUnitEnd Φ F.X ev ∧
    ∀ (V : A) [HasRightDual V], Φ.map (F.ι V) ≫ ev = e.hom.app (Vᘁ, V) ≫ ε_ V (Vᘁ : A) :=
  F.exists_isUnitEnd e

include e in
/-- The canonical algebra is isomorphic to the algebra of internal endomorphisms of the unit
object. -/
theorem nonempty_iso_unitEnd [Φ.IsLeftAdjoint] : Nonempty (F.toMon ≅ unitEnd Φ) :=
  F.nonempty_iso_unitEnd e

/-- The tensor product takes the canonical algebra to the coend algebra `∫ V* ⊗ V` of `A`. -/
theorem existsUnique_iso_coendAlgebra (B : CoendAlgebra A) :
    ∃! i : B.toMon ≅ Φ.mapMon.obj F.toMon, ∀ (V : A) [HasRightDual V],
      B.ι V ≫ i.hom.hom = e.inv.app (Vᘁ, V) ≫ Φ.map (F.ι V) :=
  F.existsUnique_iso_coendAlgebra B e

end General

section Constructed

attribute [local instance] matCompletionLinear

variable (k A) [MonoidalPreadditive A] [MonoidalLinear k A]

instance : MonoidalLinear k (DeligneProduct k A A) :=
  (DeligneProduct.isDeligneProduct_box k A A).monoidalLinear

/-- The Deligne product of `A` with itself, constructed as the category of finite families of pairs
of objects, has a canonical algebra. -/
theorem nonempty_box : Nonempty (CanonicalAlgebra k (DeligneProduct.box k A A)) := by
  have := SimpleClass.finite_of_isFiniteAbelian k A
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := A)
  obtain ⟨F, -⟩ := exists_iso_biproduct (DeligneProduct.isDeligneProduct_box k A A)
  exact ⟨F⟩

end Constructed

end CanonicalAlgebraSanity

end Published.TensorCategory
