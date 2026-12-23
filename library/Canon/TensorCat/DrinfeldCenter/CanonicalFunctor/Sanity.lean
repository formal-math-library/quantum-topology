import Canon.TensorCat.DrinfeldCenter.CanonicalFunctor
import Canon.Lemmas.DeligneProduct.PureTensorIso
import Canon.Lemmas.DrinfeldCenter.EmbeddingPair
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.CategoryTheory.Simple

/-!
# Tests for the canonical functor from `C ⊠ C^op` to the Drinfeld centre

Throughout, `C` is a braided fusion category over an algebraically closed field, with
braiding `c`, and `F₊`, `F₋` are the embeddings `X ↦ (X, c_{X,–})` and `Y ↦ (Y, c_{–,Y}⁻¹)` of
`C` into its Drinfeld centre.

* Values: a canonical functor sends `X ⊠ Y` to an object over `X ⊗ Y`, it sends `X ⊠ 𝟙` to
  `F₊ X` and `𝟙 ⊠ Y` to `F₋ Y`, and two canonical functors agree on the objects `X ⊠ Y`.
* The braiding of the source: double braidings in it are those of `C` in the first factor and
  their inverses in the second.
* The criterion of the source, that the canonical functor is an equivalence exactly for a
  non-degenerate `C`: for a modular category the centre itself is `C ⊠ C^op` and the identity
  functor is canonical; and if a canonical functor is full then every transparent simple
  object of `C` is isomorphic to the unit object.
* Examples: graded vector spaces of a finite abelian group with a non-degenerate braiding, in
  particular the semion category.
* Non-examples: for super vector spaces, and whenever a non-zero transparent object has no
  non-zero morphisms to the unit object, the functor `(X, Y) ↦ F₊ X ⊗ F₋ Y` does not exhibit
  the centre as `C ⊠ C^op`, and no functor is canonical for it; and no canonical functor of
  super vector spaces is full.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace DrinfeldCenter

namespace CanonicalFunctorSanity

open CategoryTheory MonoidalCategory

universe w v u u'

section Values

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [IsFusion k C] {P : Type u'} [Category.{v} P] [Preadditive P]
  [Linear k P] [MonoidalCategory P] [BraidedCategory P] {T : C × C ⥤ P} [T.Monoidal]
  {G : P ⥤ DrinfeldCenter C} [G.Braided] [G.Additive] [G.Linear k] [G.Faithful]

/-- Value. The canonical functor sends `X ⊠ Y` to an object of the centre lying over the
tensor product `X ⊗ Y` of `C`. -/
theorem nonempty_forget_obj_iso (hG : IsCanonicalFunctor k T G) (X Y : C) :
    Nonempty ((forget C).obj (G.obj (T.obj (X, Y))) ≅ X ⊗ Y) := by
  obtain ⟨e, -⟩ := hG.exists_iso
  exact ⟨(forget C).mapIso (e.app (X, Y))⟩

/-- Value. The canonical functor sends `X ⊠ 𝟙` to `F₊ X`, the object `X` with the half-braiding
`c_{X,–}`. -/
theorem nonempty_iso_ofBraided (hG : IsCanonicalFunctor k T G) (X : C) :
    Nonempty (G.obj (T.obj (X, 𝟙_ C)) ≅ (ofBraided C).obj X) := by
  obtain ⟨e, -⟩ := hG.exists_iso
  exact ⟨e.app (X, 𝟙_ C) ≪≫ tensorObjUnitIso (ofReverseBraided C) ((ofBraided C).obj X)⟩

/-- Value. The canonical functor sends `𝟙 ⊠ Y` to `F₋ Y`, the object `Y` with the half-braiding
`c_{–,Y}⁻¹`. -/
theorem nonempty_iso_ofReverseBraided (hG : IsCanonicalFunctor k T G) (Y : C) :
    Nonempty (G.obj (T.obj (𝟙_ C, Y)) ≅ (ofReverseBraided C).obj Y) := by
  obtain ⟨e, -⟩ := hG.exists_iso
  exact ⟨e.app (𝟙_ C, Y) ≪≫ objUnitTensorIso (ofBraided C) ((ofReverseBraided C).obj Y)⟩

/-- Property. Two canonical functors for the same Deligne product agree, as monoidal functors,
on the objects `X ⊠ Y`. -/
theorem exists_iso_of_isCanonicalFunctor {G' : P ⥤ DrinfeldCenter C} [G'.Braided]
    [G'.Additive] [G'.Linear k] [G'.Faithful] (hG : IsCanonicalFunctor k T G)
    (hG' : IsCanonicalFunctor k T G') :
    ∃ e : T ⋙ G ≅ T ⋙ G', NatTrans.IsMonoidal e.hom := by
  obtain ⟨e, he⟩ := hG.exists_iso
  obtain ⟨e', he'⟩ := hG'.exists_iso
  exact ⟨e ≪≫ e'.symm, inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ e'.inv))⟩

/-- Property. The canonical functor identifies `X ⊠ 𝟙` with `𝟙 ⊠ X` exactly when `X` is
transparent: the two embeddings of `C` into its centre agree on the Müger centre of `C` and
nowhere else. -/
theorem nonempty_iso_swap_iff (hG : IsCanonicalFunctor k T G) (X : C) :
    Nonempty (G.obj (T.obj (X, 𝟙_ C)) ≅ G.obj (T.obj (𝟙_ C, X))) ↔ mugerCenter C X := by
  obtain ⟨e₁⟩ := nonempty_iso_ofBraided hG X
  obtain ⟨e₂⟩ := nonempty_iso_ofReverseBraided hG X
  rw [← nonempty_iso_iff_mugerCenter]
  exact ⟨fun ⟨φ⟩ => ⟨e₁.symm ≪≫ φ ≪≫ e₂⟩, fun ⟨ψ⟩ => ⟨e₁ ≪≫ ψ ≪≫ e₂.symm⟩⟩

/-- Property (the source is `C ⊠ C^op`). In the source of a canonical functor the double
braiding of `X ⊠ Y` with `X' ⊠ Y'` is the image of the double braiding of `X` with `X'` in the
first factor and of the inverse of the double braiding of `Y` with `Y'` in the second. -/
theorem doubleBraiding_obj (hG : IsCanonicalFunctor k T G) (X X' Y Y' : C) :
    ((β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom) ≫
        Functor.LaxMonoidal.μ T (X, Y) (X', Y') =
      Functor.LaxMonoidal.μ T (X, Y) (X', Y') ≫
        T.map (Prod.mkHom ((β_ X X').hom ≫ (β_ X' X).hom) ((β_ Y' Y).inv ≫ (β_ Y Y').inv)) :=
  @IsProdBraided.doubleBraiding C _ _ _ C _ _ (reverseBraiding C) P _ _ _ T _ hG.isProdBraided
    X X' Y Y'

/-- Property (the canonical functor is an equivalence only for a non-degenerate category). If
a canonical functor is full, then a transparent object of `C` without non-zero morphisms to
the unit object is zero, unless the unit object is: otherwise `X ⊠ 𝟙` and `𝟙 ⊠ X` would be
isomorphic objects of the Deligne product with no non-zero morphisms between them. -/
theorem id_eq_zero_of_mugerCenter (hG : IsCanonicalFunctor k T G) [G.Full] {X : C}
    (hX : mugerCenter C X) (h : Subsingleton (X ⟶ 𝟙_ C)) : 𝟙 X = 0 ∨ 𝟙 (𝟙_ C) = 0 := by
  obtain ⟨φ⟩ := (nonempty_iso_swap_iff hG X).2 hX
  exact hG.isDeligneProduct.id_eq_zero_of_iso (Or.inl h) (G.preimageIso φ)

/-- Property (the same, for simple objects). If a canonical functor is full, then every
transparent simple object of `C` is isomorphic to the unit object: the Müger centre of `C` is
trivial. -/
theorem nonempty_iso_unit_of_mugerCenter (hG : IsCanonicalFunctor k T G) [G.Full] {X : C}
    [Simple X] (hX : mugerCenter C X) : Nonempty (X ≅ 𝟙_ C) := by
  have : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  by_contra hne
  have hsub : Subsingleton (X ⟶ 𝟙_ C) := by
    refine subsingleton_of_forall_eq 0 fun f => ?_
    by_contra hf
    have := isIso_of_hom_simple hf
    exact hne ⟨asIso f⟩
  rcases id_eq_zero_of_mugerCenter hG hX hsub with h0 | h0
  · exact id_nonzero X h0
  · exact id_nonzero (𝟙_ C) h0

end Values

section Modular

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [IsFusion k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- Example (the canonical functor of a non-degenerate category is an equivalence). For a
modular category `C`, a spherical braided category that is modular for the twist of its
spherical structure, the functor `(X, Y) ↦ F₊ X ⊗ F₋ Y` exhibits the Drinfeld centre as
`C ⊠ C^op`, and the canonical functor is the identity functor of the centre. -/
theorem isCanonicalFunctor_id_of_isModular (hC : IsModular k (pivotalTwist C
    pivotalIso pivotalIso_naturality)) :
    IsCanonicalFunctor k
      ((ofBraided C).prod (ofReverseBraided C) ⋙ tensor (DrinfeldCenter C))
      (𝟭 (DrinfeldCenter C)) := by
  exact ⟨isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist hC,
    isProdBraided_ofBraided_ofReverseBraided, Functor.rightUnitor _, inferInstance⟩

end Modular

section GradedVectorSpaces

open groupCohomology VecG

/-- Example. For graded vector spaces of a finite abelian group `A` with the braiding of an
abelian 3-cocycle `(ω, c)` whose pairing `c(g,h) c(h,g)` is non-degenerate, the identity
functor of the Drinfeld centre is the canonical functor. -/
theorem isCanonicalFunctor_id_vecG {k : Type u} [Field k] [IsAlgClosed k] {A : Type v}
    [CommGroup A] [Finite A] (ζ : mulAbelianCocycles₃ A kˣ)
    (hζ : ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) :
    IsCanonicalFunctor k
      ((ofBraided (VecG k (mulAbelianCocycles₃.toCocycle ζ))).prod
          (ofReverseBraided (VecG k (mulAbelianCocycles₃.toCocycle ζ))) ⋙
        tensor (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ))))
      (𝟭 (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) := by
  apply isCanonicalFunctor_id_of_isModular
  rw [pivotalTwist_eq_twist]
  exact (isModular_twist_iff ζ).2 hζ

/-- Example. For the semion category, graded vector spaces of the group of order two in which
the non-trivial object has self-braiding `i`, the identity functor of the Drinfeld centre is
the canonical functor: the centre of the semion category is the product of the semion
category and its reverse. -/
theorem isCanonicalFunctor_id_semion :
    IsCanonicalFunctor ℂ
      ((ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))).prod
          (ofReverseBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))) ⋙
        tensor (DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))))
      (𝟭 (DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)))) := by
  apply isCanonicalFunctor_id_of_isModular
  rw [pivotalTwist_eq_twist]
  exact isModular_semion

/-- Non-example. For super vector spaces, graded vector spaces of the group of order two with
the sign braiding, no functor from the Drinfeld centre to itself is canonical for the functor
`(X, Y) ↦ F₊ X ⊗ F₋ Y`: the odd line `Π` is transparent, so `F₊ Π ⊗ F₋ 𝟙` and `F₊ 𝟙 ⊗ F₋ Π` are
isomorphic, while a Deligne product has no non-zero morphisms from `Π ⊠ 𝟙` to `𝟙 ⊠ Π`. -/
theorem not_isCanonicalFunctor_sVec (k : Type u) [Field k] [IsAlgClosed k]
    (G : DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) ⥤
      DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))) [G.Braided]
    [G.Additive] [G.Linear k] [G.Faithful] :
    ¬ IsCanonicalFunctor k
      ((ofBraided (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))).prod
          (ofReverseBraided (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))) ⋙
        tensor (DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))))
      G := by
  intro hG
  have hX : mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))
      (single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1)) := by
    rw [mugerCenter_sVec]
    trivial
  obtain ⟨ψ⟩ := nonempty_iso_tensor_of_mugerCenter hX
  have hsub := subsingleton_hom_single_unit (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle k))
    (g := Multiplicative.ofAdd (1 : ZMod 2)) (by decide)
  rcases hG.isDeligneProduct.id_eq_zero_of_iso (Or.inl hsub) ψ with h0 | h0
  · exact id_single_ne_zero _ h0
  · exact id_tensorUnit_ne_zero h0

/-- Non-example (a canonical functor that is no equivalence). No canonical functor of super
vector spaces is full, whatever the functor `T` that exhibits its source as `C ⊠ C^op` is: the
odd line `Π` is a transparent simple object that is not isomorphic to the unit object. -/
theorem not_full_of_isCanonicalFunctor_sVec {k : Type u} [Field k] [IsAlgClosed k]
    {P : Type u'} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [BraidedCategory P]
    {T : VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) ×
      VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) ⥤ P} [T.Monoidal]
    {G : P ⥤ DrinfeldCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))}
    [G.Braided] [G.Additive] [G.Linear k] [G.Faithful] (hG : IsCanonicalFunctor k T G) :
    ¬ G.Full := by
  intro hfull
  have hX : mugerCenter (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))
      (single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1)) := by
    rw [mugerCenter_sVec]
    trivial
  obtain ⟨e⟩ := nonempty_iso_unit_of_mugerCenter hG hX
  have hsub := subsingleton_hom_single_unit (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle k))
    (g := Multiplicative.ofAdd (1 : ZMod 2)) (by decide)
  have h0 : e.hom = 0 := Subsingleton.elim _ _
  exact id_single_ne_zero _ (by rw [← e.hom_inv_id, h0, Limits.zero_comp])

end GradedVectorSpaces

end CanonicalFunctorSanity

end DrinfeldCenter

end TensorCat
