import Canon.TensorCat.Witt
import Canon.TensorCat.Deligne.Sanity
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DeligneProduct.VecUnit
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciGlobalDim
import Canon.Lemmas.NumberTheory.GoldenSquareRoot
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.DeligneGlobalDim
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.GlobalDimUnit
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.UnitHom
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.ExternalToric
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.VecTensor
import Canon.TensorCat.Witnesses.PairCategory

/-!
# Witt equivalence: tests

* General properties: Witt equivalence is symmetric (`isWittEquivalent_symm`) and depends on
  each of the two categories only up to braided equivalence
  (`isWittEquivalent_of_isBraidedEquivalent_left`, `_right`).
* The domain: Witt equivalent categories are fusion categories (`IsWittEquivalent.isFusion`),
  so the category of pairs of vector spaces, a multifusion category whose unit object is not
  simple, is not Witt equivalent to itself (`not_isWittEquivalent_pairFGModuleCat`).  Between
  braided fusion categories in characteristic zero the bilinearity asked of the two products
  holds by itself: there the relation is the existence of two products with centres that are
  braided equivalent (`isWittEquivalent_iff_of_charZero`).
* A value of the products: a product of `C` with the centre of a fusion category has the
  endomorphisms of the unit object of `C`
  (`isProductWithCenter_nonempty_end_unit_linearEquiv`).
* Examples: the category of finite-dimensional vector spaces is Witt equivalent to itself
  (`isWittEquivalent_fgModuleCat`), and so is its centre, the centre of a fusion category
  (`isWittEquivalent_center_fgModuleCat`).
* The trivial class: a product of the category of vector spaces with the centre of a fusion
  category is braided equivalent to that centre
  (`isProductWithCenter_fgModuleCat_exists_isBraidedEquivalent`), and the centre of a fusion
  category over an algebraically closed field has trivial Müger centre.  Hence a category that
  is Witt equivalent to the category of vector spaces has trivial Müger centre
  (`isWittEquivalent_fgModuleCat_hasTrivialMugerCenter`).
* Non-example: the category of super vector spaces, a symmetric fusion category, is not Witt
  equivalent to the category of vector spaces (`not_isWittEquivalent_sVec_fgModuleCat`).
  Neither is the category of vector spaces graded by the Klein four-group with the trivial
  braiding, which differs from the toric code only in the braiding
  (`not_isWittEquivalent_vecG_klein_fgModuleCat`).
* Reflexivity on the source's domain: over an algebraically closed field, a braided fusion
  category `C` with trivial Müger centre is its own product with the centre of its Müger centre
  (`isProductWithCenter_self_of_hasTrivialMugerCenter`), so it is Witt equivalent to itself
  (`isWittEquivalent_refl_of_hasTrivialMugerCenter`), to every braided category equivalent to
  it (`isWittEquivalent_of_isBraidedEquivalent`) and to every factor `D` of which it is a
  product with a centre (`isWittEquivalent_of_isProductWithCenter`).  An instance is the
  Fibonacci category over the complex numbers (`isWittEquivalent_fib`).
* Centres are the trivial class: over an algebraically closed field, the Müger centre of a
  braided fusion category with trivial Müger centre is braided equivalent to the category of
  vector spaces (`isBraidedEquivalent_mugerCenter_fgModuleCat`), and the centre of a fusion
  category `A`, when it is a fusion category, is Witt equivalent to the category of vector
  spaces (`isWittEquivalent_center_fgModuleCat_of_isFusion`); in characteristic zero this holds
  for every fusion category (`isWittEquivalent_center_fgModuleCat_of_charZero`), so for every
  braided category equivalent to such a centre
  (`isWittEquivalent_fgModuleCat_of_isBraidedEquivalent_center`).  An instance is the centre
  of the graded vector spaces on a finite group with a 3-cocycle
  (`isWittEquivalent_center_vecG`); for the group with two elements and the trivial cocycle
  this is the toric code, which is Witt equivalent to the category of vector spaces and not
  braided equivalent to it (`isWittEquivalent_and_not_isBraidedEquivalent_toricCode`).

* An invariant on the source's domain: over an algebraically closed field of characteristic
  zero, a product of a braided fusion category `C` with the centre of a fusion category `A` is
  a fusion category of global dimension `dim C · (dim A)²` (`isProductWithCenter_globalDim`),
  so the global dimensions of Witt equivalent braided fusion categories `C` and `D` satisfy
  `dim C · a² = dim D · b²` for totally positive numbers `a` and `b`
  (`isWittEquivalent_globalDim`).  Hence the Fibonacci category over the complex numbers, a
  braided fusion category with trivial Müger centre whose global dimension is a root of
  `x² - 5x + 5`, is not Witt equivalent to the category of vector spaces
  (`not_isWittEquivalent_fib_fgModuleCat`), nor to the centre of any fusion category
  (`not_isWittEquivalent_fib_center`).
* Two centres, neither of them trivial: over an algebraically closed field of characteristic
  zero, the centres of two fusion categories `A` and `B` are Witt equivalent as soon as they
  have a Deligne product that is braided for the product braiding, which is a product of each
  of them with the centre of the other (`isWittEquivalent_center_center_of_isDeligneProduct`).

Transitivity of Witt equivalence rests on the equivalence of `Z(A) ⊠ Z(B)` with the centre of
`A ⊠ B` and is not proved here.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Limits

universe w v u₁ u₂ u₃ u

section General

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

omit [IsAlgClosed k] in
/-- The additive and linear structure of the centre that a product with a centre asks for is
the one that the library puts on the Drinfeld centre, the only inherited one: `D` is a product
of `C` with a centre exactly when, for some fusion category `A`, a monoidal functor from
`C × Z(A)`, braided for the product braiding, exhibits `D` as the Deligne product of `C` and
`Z(A)` with that structure. -/
theorem isProductWithCenter_iff :
    IsProductWithCenter k C D ↔
      ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
        (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
        IsFusion k A ∧
          ∃ (T : C × DrinfeldCenter A ⥤ D) (_ : T.Monoidal),
            IsDeligneProduct k T ∧ IsProdBraided T := by
  constructor
  · rintro ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, P, L, hI, T, hT, hD, hPB⟩
    obtain rfl := hI.preadditive_eq
    obtain rfl := hI.linear_eq
    exact ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, T, hT, hD, hPB⟩
  · rintro ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, T, hT, hD, hPB⟩
    exact ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, inferInstance, inferInstance,
      DrinfeldCenter.isInherited k A, T, hT, hD, hPB⟩

/-- Witt equivalence is symmetric. -/
theorem isWittEquivalent_symm (h : IsWittEquivalent k C D) : IsWittEquivalent k D C := by
  obtain ⟨hC, hD, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, h₁, h₂, h₃⟩ := h
  exact ⟨hD, hC, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, h₂, h₁,
    h₃.symm⟩

/-- **The domain.** Witt equivalent categories are fusion categories. -/
theorem IsWittEquivalent.isFusion (h : IsWittEquivalent k C D) : IsFusion k C ∧ IsFusion k D :=
  ⟨h.1, h.2.1⟩

section Transport

variable {C' : Type u₁} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C']
  {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P]

omit [IsAlgClosed k] in
/-- A product of `C` with a centre is a product of any braided equivalent `C'` with that centre. -/
theorem isProductWithCenter_of_isBraidedEquivalent (h : IsBraidedEquivalent k C' C)
    (hP : IsProductWithCenter k C P) : IsProductWithCenter k C' P := by
  obtain ⟨F, hB, hF, hE⟩ := h
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, T, hT, hD, hPB⟩ := isProductWithCenter_iff.1 hP
  have := hF.additive
  have := hF.linear
  refine isProductWithCenter_iff.2 ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA,
    F.prod (𝟭 (DrinfeldCenter A)) ⋙ T, inferInstance,
    hD.prod_comp k F (𝟭 (DrinfeldCenter A)), ?_⟩
  exact prod_braided_comp_braiding F (𝟭 (DrinfeldCenter A)) T hPB

/-- Witt equivalence depends on the first category only up to braided equivalence. -/
theorem isWittEquivalent_of_isBraidedEquivalent_left (h : IsBraidedEquivalent k C' C)
    (hW : IsWittEquivalent k C D) : IsWittEquivalent k C' D := by
  obtain ⟨hC, hD, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, h₁, h₂, h₃⟩ :=
    hW
  exact ⟨h.isTensorEquivalent.isFusion_iff.2 hC, hD, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇,
    P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, isProductWithCenter_of_isBraidedEquivalent h h₁, h₂, h₃⟩

end Transport

/-- Witt equivalence depends on the second category only up to braided equivalence. -/
theorem isWittEquivalent_of_isBraidedEquivalent_right
    {D' : Type u₂} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    [BraidedCategory D'] (h : IsBraidedEquivalent k D D')
    (hW : IsWittEquivalent k C D) : IsWittEquivalent k C D' :=
  isWittEquivalent_symm (isWittEquivalent_of_isBraidedEquivalent_left h.symm
    (isWittEquivalent_symm hW))

end General

section Unit

variable {k : Type w} [Field k]

/-- The identity of the unit object of the centre of a fusion category generates its
endomorphisms freely. -/
theorem bijective_smul_id_unit_center (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] :
    Function.Bijective fun a : k => a • 𝟙 (𝟙_ (DrinfeldCenter A)) := by
  have hA : Function.Bijective (algebraMap k (End (𝟙_ A))) := IsFusion.unit_end
  have key : ∀ a : k, (DrinfeldCenter.forget A).map (a • 𝟙 (𝟙_ (DrinfeldCenter A))) =
      algebraMap k (End (𝟙_ A)) a := by
    intro a
    rw [DrinfeldCenter.forget_map_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨fun a b hab => hA.1 ?_, fun f => ?_⟩
  · rw [← key, ← key]
    exact congrArg _ hab
  · obtain ⟨a, ha⟩ := hA.2 ((DrinfeldCenter.forget A).map f)
    exact ⟨a, DrinfeldCenter.hom_ext ((key a).trans ha)⟩

/-- The endomorphisms of the unit object of the centre of a fusion category are the scalars. -/
theorem nonempty_end_unit_center_linearEquiv (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] :
    Nonempty ((𝟙_ (DrinfeldCenter A) ⟶ 𝟙_ (DrinfeldCenter A)) ≃ₗ[k] k) :=
  ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ (DrinfeldCenter A))))
    (bijective_smul_id_unit_center A)).symm⟩

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

open TensorProduct in
/-- A product of `C` with the centre of a fusion category has the same endomorphisms of the
unit object as `C`. -/
theorem isProductWithCenter_nonempty_end_unit_linearEquiv (h : IsProductWithCenter k C D) :
    Nonempty ((𝟙_ D ⟶ 𝟙_ D) ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C)) := by
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, T, hT, hD, -⟩ := isProductWithCenter_iff.1 h
  obtain ⟨e, -⟩ := hD.exists_homEquiv (𝟙_ C) (𝟙_ C) (𝟙_ (DrinfeldCenter A))
    (𝟙_ (DrinfeldCenter A))
  obtain ⟨c⟩ := nonempty_end_unit_center_linearEquiv (k := k) A
  exact ⟨(Linear.homCongr k (Functor.Monoidal.εIso T) (Functor.Monoidal.εIso T)).trans
    (e.symm.trans ((TensorProduct.congr (LinearEquiv.refl k _) c).trans
      (TensorProduct.rid k _)))⟩

end Unit

section CenterOfUnitDetects

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

/-- If the unit object detects morphisms out of tensor products, the braiding of two objects of
the centre is the braiding of the underlying objects: an object has only one half-braiding. -/
theorem forget_map_braiding_of_unitDetects (hM : UnitDetects M) (X Y : DrinfeldCenter M) :
    (DrinfeldCenter.forget M).map (β_ X Y).hom =
      (β_ ((DrinfeldCenter.forget M).obj X) ((DrinfeldCenter.forget M).obj Y)).hom :=
  halfBraiding_hom_eq_braiding hM (Sigma.snd (show Center M from X)) _

/-- If the unit object detects morphisms out of tensor products, the forgetful functor from the
centre intertwines the braidings: its tensorator is an identity. -/
theorem μ_comp_forget_map_braiding_of_unitDetects (hM : UnitDetects M)
    (X Y : DrinfeldCenter M) :
    Functor.LaxMonoidal.μ (DrinfeldCenter.forget M) X Y ≫
        (DrinfeldCenter.forget M).map (β_ X Y).hom =
      (β_ ((DrinfeldCenter.forget M).obj X) ((DrinfeldCenter.forget M).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (DrinfeldCenter.forget M) Y X :=
  (Category.id_comp _).trans ((forget_map_braiding_of_unitDetects hM X Y).trans
    (Category.comp_id _).symm)

/-- If the unit object detects morphisms out of tensor products, the forgetful functor from the
centre is full: every morphism commutes with the half-braidings. -/
theorem full_forget_of_unitDetects (hM : UnitDetects M) : (DrinfeldCenter.forget M).Full where
  map_surjective {X Y} f := by
    refine ⟨DrinfeldCenter.homMk f fun U => ?_, rfl⟩
    have hX : (DrinfeldCenter.halfBraiding X U).hom = (β_ _ U).hom :=
      halfBraiding_hom_eq_braiding hM (Sigma.snd (show Center M from X)) U
    have hY : (DrinfeldCenter.halfBraiding Y U).hom = (β_ _ U).hom :=
      halfBraiding_hom_eq_braiding hM (Sigma.snd (show Center M from Y)) U
    rw [hX, hY]
    exact BraidedCategory.braiding_naturality_left f U

/-- The forgetful functor from the centre of a braided category is essentially surjective: an
object with its braiding is an object of the centre. -/
theorem essSurj_forget_of_braided : (DrinfeldCenter.forget M).EssSurj where
  mem_essImage X := ⟨(Center.ofBraided M).obj X, ⟨Iso.refl _⟩⟩

/-- **The centre of a braided category in which the unit object detects morphisms is braided
equivalent to the category**, through the forgetful functor. -/
theorem isBraidedEquivalent_center_of_unitDetects {k : Type w} [Field k] [Preadditive M]
    [Linear k M] [MonoidalPreadditive M] [MonoidalLinear k M] (hM : UnitDetects M) :
    IsBraidedEquivalent k (DrinfeldCenter M) M := by
  have := full_forget_of_unitDetects hM
  have := essSurj_forget_of_braided (M := M)
  have hE : (DrinfeldCenter.forget M).IsEquivalence := { }
  exact ⟨DrinfeldCenter.forget M,
    { toMonoidal := DrinfeldCenter.instMonoidalForget
      braided := μ_comp_forget_map_braiding_of_unitDetects hM },
    IsTensorFunctor.of_isEquivalence _, hE⟩

end CenterOfUnitDetects

section Vec

variable (k : Type u) [Field k]

/-- **The centre of the category of vector spaces is braided equivalent to it**, through the
forgetful functor: a vector space has only one half-braiding. -/
theorem isBraidedEquivalent_center_fgModuleCat :
    IsBraidedEquivalent k (DrinfeldCenter (FGModuleCat.{u} k)) (FGModuleCat.{u} k) :=
  isBraidedEquivalent_center_of_unitDetects (unitDetects_fgModuleCat k)

/-- **Example.** The category of finite-dimensional vector spaces is its own product with the
centre of the fusion category of finite-dimensional vector spaces, through the functor
`(V, W) ↦ V ⊗ W`. -/
theorem isProductWithCenter_fgModuleCat :
    IsProductWithCenter k (FGModuleCat.{u} k) (FGModuleCat.{u} k) := by
  have := full_forget_of_unitDetects (unitDetects_fgModuleCat k)
  have := essSurj_forget_of_braided (M := FGModuleCat.{u} k)
  let hB : (DrinfeldCenter.forget (FGModuleCat.{u} k)).Braided :=
    { toMonoidal := DrinfeldCenter.instMonoidalForget
      braided := μ_comp_forget_map_braiding_of_unitDetects (unitDetects_fgModuleCat k) }
  have hD : IsDeligneProduct k (tensor (FGModuleCat.{u} k)) :=
    ⟨fgModuleCat_hasFiniteBiproducts k, fgModuleCat_tensor_exists_homEquiv k, fun Z => by
      obtain ⟨n, b, hb, hZ⟩ := fgModuleCat_exists_biproduct_unit k Z
      exact ⟨n, fun _ => 𝟙_ _, fun _ => 𝟙_ _, b, hb, hZ⟩⟩
  refine isProductWithCenter_iff.2 ⟨FGModuleCat.{u} k, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, fgModuleCat_isFusion,
    (𝟭 (FGModuleCat.{u} k)).prod (DrinfeldCenter.forget (FGModuleCat.{u} k)) ⋙
      tensor (FGModuleCat.{u} k), inferInstance,
    hD.prod_comp k (𝟭 _) (DrinfeldCenter.forget (FGModuleCat.{u} k)), ?_⟩
  exact isProdBraided_prod_comp_tensor (𝟭 (FGModuleCat.{u} k))
    (DrinfeldCenter.forget (FGModuleCat.{u} k)) fun X Y => SymmetricCategory.symmetry _ _

/-- **Example.** Over an algebraically closed field, the category of finite-dimensional vector
spaces, the unit of the Witt group, is Witt equivalent to itself. -/
theorem isWittEquivalent_fgModuleCat [IsAlgClosed k] :
    IsWittEquivalent k (FGModuleCat.{u} k) (FGModuleCat.{u} k) :=
  ⟨fgModuleCat_isFusion, fgModuleCat_isFusion,
    FGModuleCat.{u} k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    FGModuleCat.{u} k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    isProductWithCenter_fgModuleCat k, isProductWithCenter_fgModuleCat k,
    IsBraidedEquivalent.refl k _⟩

/-- **Example.** Over an algebraically closed field, the centre of the fusion category of
finite-dimensional vector spaces is Witt equivalent to the category of finite-dimensional
vector spaces: a centre is in the trivial Witt class. -/
theorem isWittEquivalent_center_fgModuleCat [IsAlgClosed k] :
    IsWittEquivalent k (DrinfeldCenter (FGModuleCat.{u} k)) (FGModuleCat.{u} k) :=
  isWittEquivalent_of_isBraidedEquivalent_left (isBraidedEquivalent_center_fgModuleCat k)
    (isWittEquivalent_fgModuleCat k)

/-- **Non-example outside the domain.** The category of pairs of finite-dimensional vector
spaces, a braided multifusion category whose unit object is not simple, is not Witt equivalent
to itself: Witt equivalence holds only between fusion categories. -/
theorem not_isWittEquivalent_pairFGModuleCat [IsAlgClosed k] :
    ¬ IsWittEquivalent k (Discrete WalkingPair ⥤ FGModuleCat.{u} k)
      (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  fun h => pairFGModuleCat_not_isFusion k h.isFusion.1

end Vec

section Sections

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

open TensorProduct in
/-- If the endomorphisms of `X₀` are the scalars, a functor exhibiting a Deligne product is
bijective on morphisms in the second variable at `X₀`. -/
theorem IsDeligneProduct.bijective_map_id_left (h : IsDeligneProduct k T) (X₀ : C)
    (hX₀ : Function.Bijective fun a : k => a • 𝟙 X₀) (Y Y' : D) :
    Function.Bijective fun g : Y ⟶ Y' => T.map (Prod.mkHom (𝟙 X₀) g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X₀ X₀ Y Y'
  let c : k ≃ₗ[k] (X₀ ⟶ X₀) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 X₀)) hX₀
  let Ψ : (Y ⟶ Y') ≃ₗ[k] (T.obj (X₀, Y) ⟶ T.obj (X₀, Y')) :=
    ((TensorProduct.lid k (Y ⟶ Y')).symm.trans
      (TensorProduct.congr c (LinearEquiv.refl k (Y ⟶ Y')))).trans e
  have hΨ : ∀ g, Ψ g = T.map (Prod.mkHom (𝟙 X₀) g) := by
    intro g
    change e (TensorProduct.congr c (LinearEquiv.refl k (Y ⟶ Y')) ((1 : k) ⊗ₜ[k] g)) = _
    rw [TensorProduct.congr_tmul, ← he]
    change e (((1 : k) • 𝟙 X₀) ⊗ₜ[k] g) = _
    rw [one_smul]
  exact (funext hΨ : ⇑Ψ = _) ▸ Ψ.bijective

open TensorProduct in
/-- If the endomorphisms of `Y₀` are the scalars, a functor exhibiting a Deligne product is
bijective on morphisms in the first variable at `Y₀`. -/
theorem IsDeligneProduct.bijective_map_id_right (h : IsDeligneProduct k T) (Y₀ : D)
    (hY₀ : Function.Bijective fun a : k => a • 𝟙 Y₀) (X X' : C) :
    Function.Bijective fun f : X ⟶ X' => T.map (Prod.mkHom f (𝟙 Y₀)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y₀ Y₀
  let c : k ≃ₗ[k] (Y₀ ⟶ Y₀) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 Y₀)) hY₀
  let Ψ : (X ⟶ X') ≃ₗ[k] (T.obj (X, Y₀) ⟶ T.obj (X', Y₀)) :=
    ((TensorProduct.rid k (X ⟶ X')).symm.trans
      (TensorProduct.congr (LinearEquiv.refl k (X ⟶ X')) c)).trans e
  have hΨ : ∀ f, Ψ f = T.map (Prod.mkHom f (𝟙 Y₀)) := by
    intro f
    change e (TensorProduct.congr (LinearEquiv.refl k (X ⟶ X')) c (f ⊗ₜ[k] (1 : k))) = _
    rw [TensorProduct.congr_tmul, ← he]
    change e (f ⊗ₜ[k] ((1 : k) • 𝟙 Y₀)) = _
    rw [one_smul]
  exact (funext hΨ : ⇑Ψ = _) ▸ Ψ.bijective

end Sections

section Braided

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

open Functor.LaxMonoidal in
/-- A functor that is braided for the product braiding carries a pair of centralizing pairs to
a centralizing pair. -/
theorem IsProdBraided.centralize_map (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T)
    {X X' : C} {Y Y' : D} (hX : Centralize X X') (hY : Centralize Y Y') :
    Centralize (T.obj (X, Y)) (T.obj (X', Y')) := by
  unfold Centralize at hX hY ⊢
  have h1 := hT X X' Y Y'
  have h2 := hT X' X Y' Y
  have h3 : ((β_ (T.obj (X, Y)) (T.obj (X', Y'))).hom ≫ (β_ (T.obj (X', Y')) (T.obj (X, Y))).hom) ≫
      μ T (X, Y) (X', Y') = 𝟙 _ ≫ μ T (X, Y) (X', Y') := by
    rw [Category.assoc, ← h2, ← Category.assoc, ← h1, Category.assoc, ← T.map_comp]
    have h4 : Prod.mkHom (β_ X X').hom (β_ Y Y').hom ≫ Prod.mkHom (β_ X' X).hom (β_ Y' Y).hom =
        𝟙 ((X, Y) ⊗ (X', Y')) := by
      change Prod.mkHom ((β_ X X').hom ≫ (β_ X' X).hom) ((β_ Y Y').hom ≫ (β_ Y' Y).hom) = _
      rw [hX, hY]
      rfl
    rw [h4, T.map_id, Category.comp_id, Category.id_comp]
  exact (cancel_mono (μ T (X, Y) (X', Y'))).mp h3

open Functor.LaxMonoidal in
/-- For a functor `T` that is braided for the product braiding, the functor `Y ↦ T (𝟙, Y)`,
with the tensorator of `T` followed by the image of the unit constraint `𝟙 ⊗ 𝟙 ≅ 𝟙`,
intertwines the braidings. -/
theorem IsProdBraided.μ_comp_map_unit_braiding (T : C × D ⥤ E) [T.Monoidal]
    (hT : IsProdBraided T) (Y Y' : D) :
    (μ T (𝟙_ C, Y) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y ⊗ Y')))) ≫
        T.map (Prod.mkHom (𝟙 (𝟙_ C)) (β_ Y Y').hom) =
      (β_ (T.obj (𝟙_ C, Y)) (T.obj (𝟙_ C, Y'))).hom ≫
        μ T (𝟙_ C, Y') (𝟙_ C, Y) ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y' ⊗ Y))) := by
  have key : Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y ⊗ Y')) ≫ Prod.mkHom (𝟙 (𝟙_ C)) (β_ Y Y').hom =
      Prod.mkHom (β_ (𝟙_ C) (𝟙_ C)).hom (β_ Y Y').hom ≫
        Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y' ⊗ Y)) := by
    change Prod.mkHom ((λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)) (𝟙 (Y ⊗ Y') ≫ (β_ Y Y').hom) =
      Prod.mkHom ((β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom) ((β_ Y Y').hom ≫ 𝟙 (Y' ⊗ Y))
    rw [Category.comp_id, Category.id_comp, Category.comp_id, braiding_leftUnitor,
      unitors_equal]
  rw [Category.assoc, ← T.map_comp, key, T.map_comp, ← Category.assoc, hT (𝟙_ C) (𝟙_ C) Y Y',
    Category.assoc]

end Braided

section TrivialClass

variable {k : Type u} [Field k]

variable {P : Type u₂} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P]

/-- **A product of the category of vector spaces with a centre is that centre.** If `P` is a
product of the category of finite-dimensional vector spaces with the centre of a fusion
category `A`, then `Y ↦ T (𝟙, Y)` is a braided equivalence from the centre of `A` to `P`. -/
theorem isProductWithCenter_fgModuleCat_exists_isBraidedEquivalent
    (h : IsProductWithCenter k (FGModuleCat.{u} k) P) :
    ∃ (A : Type (u + 1)) (_ : Category.{u} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
      IsFusion k A ∧ IsBraidedEquivalent k (DrinfeldCenter A) P := by
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, T, hT, hD, hPB⟩ := isProductWithCenter_iff.1 h
  refine ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, ?_⟩
  let _ : ((Functor.const (DrinfeldCenter A)).obj (𝟙_ (FGModuleCat.{u} k))).Monoidal :=
    Functor.constUnitMonoidalB (DrinfeldCenter A)
  let F : DrinfeldCenter A ⥤ FGModuleCat.{u} k × DrinfeldCenter A :=
    ((Functor.const (DrinfeldCenter A)).obj (𝟙_ (FGModuleCat.{u} k))).prod'
      (𝟭 (DrinfeldCenter A))
  have hμ : ∀ Y Y' : DrinfeldCenter A, Functor.LaxMonoidal.μ F Y Y' =
      Prod.mkHom (λ_ (𝟙_ (FGModuleCat.{u} k))).hom (𝟙 (Y ⊗ Y')) := fun Y Y' =>
    Prod.hom_ext (Functor.prod'_μ_fst _ _ Y Y') (Functor.prod'_μ_snd _ _ Y Y')
  have hunit : Function.Bijective fun a : k => a • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
    have h0 := fgModuleCat_unit_end (k := k)
    have h1 : (fun a : k => a • 𝟙 (𝟙_ (FGModuleCat.{u} k))) =
        algebraMap k (End (𝟙_ (FGModuleCat.{u} k))) := by
      funext a
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1]
    exact h0
  have hbij := hD.bijective_map_id_left (𝟙_ (FGModuleCat.{u} k)) hunit
  have hfaith : (F ⋙ T).Faithful := ⟨fun {Y Y'} g g' hg => (hbij Y Y').1 hg⟩
  have hfull : (F ⋙ T).Full := ⟨fun {Y Y'} φ => (hbij Y Y').2 φ⟩
  have hadd : (F ⋙ T).Additive := ⟨fun {Y Y' g g'} => by
    obtain ⟨B, hB⟩ := hD.exists_bilinear (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k)) Y Y'
    exact (hB (𝟙 _) (g + g')).symm.trans
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (hB (𝟙 _) g) (hB (𝟙 _) g')))⟩
  have hlin : (F ⋙ T).Linear k := ⟨fun {Y Y'} g a => by
    obtain ⟨B, hB⟩ := hD.exists_bilinear (𝟙_ (FGModuleCat.{u} k)) (𝟙_ (FGModuleCat.{u} k)) Y Y'
    exact (hB (𝟙 _) (a • g)).symm.trans
      ((map_smul _ _ _).trans (congrArg (a • ·) (hB (𝟙 _) g)))⟩
  have : HasFiniteBiproducts A := IsLocallyFinite.hasFiniteBiproducts k A
  have : HasFiniteBiproducts (DrinfeldCenter A) := CenterBiproduct.hasFiniteBiproducts
  have hess : (F ⋙ T).EssSurj := ⟨fun Z => hD.exists_iso_map_unit_fgModuleCat Z⟩
  have hE : (F ⋙ T).IsEquivalence := { }
  refine ⟨F ⋙ T, { toMonoidal := inferInstance
                   braided := fun Y Y' => ?_ },
    IsTensorFunctor.of_isEquivalence (F ⋙ T), hE⟩
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, hμ, hμ]
  exact hPB.μ_comp_map_unit_braiding T Y Y'

end TrivialClass

section Transparent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P]

/-- **A factor of a product with trivial Müger centre has trivial Müger centre.** If `P` is a
product of `C` with a centre, the tensor product of `P` is additive and every transparent
object of `P` is a direct sum of copies of the unit object, then the same holds in `C`. -/
theorem isProductWithCenter_hasTrivialMugerCenter [MonoidalPreadditive P]
    (h : IsProductWithCenter k C P) (hP : HasTrivialMugerCenter P) :
    HasTrivialMugerCenter C := by
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, T, hT, hD, hPB⟩ := isProductWithCenter_iff.1 h
  intro X hX
  have hW : mugerCenter P (T.obj (X, 𝟙_ (DrinfeldCenter A))) := by
    rw [mugerCenter_iff]
    intro Q
    obtain ⟨n, X', Y', b, ⟨hb⟩, ⟨i⟩⟩ := hD.exists_biproduct Q
    have h1 : ∀ j, Centralize (T.obj (X' j, Y' j)) (T.obj (X, 𝟙_ (DrinfeldCenter A))) :=
      fun j => (hPB.centralize_map T ((mugerCenter_iff C).1 hX (X' j))
        (centralize_unit_left (Y' j))).symm
    exact ((Centralize.of_isBilimit hb h1).of_iso_left i).symm
  have hbij := hD.bijective_map_id_right (𝟙_ (DrinfeldCenter A))
    (bijective_smul_id_unit_center A)
  have hfaith : (Prod.sectL C (𝟙_ (DrinfeldCenter A)) ⋙ T).Faithful :=
    ⟨fun {X X'} f f' hf => (hbij X X').1 hf⟩
  have hfull : (Prod.sectL C (𝟙_ (DrinfeldCenter A)) ⋙ T).Full :=
    ⟨fun {X X'} φ => (hbij X X').2 φ⟩
  have hadd : (Prod.sectL C (𝟙_ (DrinfeldCenter A)) ⋙ T).Additive := ⟨fun {X X' f f'} => by
    obtain ⟨B, hB⟩ := hD.exists_bilinear X X' (𝟙_ (DrinfeldCenter A)) (𝟙_ (DrinfeldCenter A))
    exact (hB (f + f') (𝟙 _)).symm.trans (((congrArg (fun l => l (𝟙 _)) (map_add B f f')).trans
      (LinearMap.add_apply _ _ _)).trans (congrArg₂ (· + ·) (hB f (𝟙 _)) (hB f' (𝟙 _))))⟩
  exact exists_bicone_unit_of_map (Prod.sectL C (𝟙_ (DrinfeldCenter A)) ⋙ T)
    (Functor.Monoidal.εIso T) (hP _ hW)

end Transparent

section WittTrivial

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- **A category in the trivial Witt class has trivial Müger centre.** Over an algebraically
closed field, if `C` is Witt equivalent to the category of finite-dimensional vector spaces,
then every transparent object of `C` is a finite direct sum of copies of the unit object. -/
theorem isWittEquivalent_fgModuleCat_hasTrivialMugerCenter
    (h : IsWittEquivalent k C (FGModuleCat.{u} k)) : HasTrivialMugerCenter C := by
  obtain ⟨-, -, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, h₁, h₂, h₃⟩ := h
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, hA, hZ⟩ :=
    isProductWithCenter_fgModuleCat_exists_isBraidedEquivalent h₂
  obtain ⟨E, hEB, hEF, hEE⟩ := h₃.trans hZ.symm
  have := hEF.additive
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hP₁ : HasTrivialMugerCenter P₁ :=
    HasTrivialMugerCenter.of_essSurj E (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hA)
  exact isProductWithCenter_hasTrivialMugerCenter h₁ hP₁

end WittTrivial

/-- **Non-example.** The category of super vector spaces is not Witt equivalent to the category
of vector spaces: the fermion is a transparent simple object that is not the unit object. -/
theorem not_isWittEquivalent_sVec_fgModuleCat :
    ¬ IsWittEquivalent ℂ SVec.1 (FGModuleCat.{0} ℂ) := fun h => by
  have h1 := isWittEquivalent_fgModuleCat_hasTrivialMugerCenter h
  have : IsSemisimple SVec.1 := inferInstance
  rw [hasTrivialMugerCenter_iff_forall_simple ℂ] at h1
  exact SVec.not_nonempty_fermion_iso_unit
    (h1 SVec.fermion SVec.simple_fermion (SVec.mugerCenter_eq_top ▸ trivial))

open groupCohomology in
/-- **Non-example.** The vector spaces graded by the Klein four-group, with trivial associator and
trivial braiding, are not Witt equivalent to the vector spaces: every object is transparent. So
neither the braidings of the products nor those of the functors to them can be forgotten. -/
theorem not_isWittEquivalent_vecG_klein_fgModuleCat :
    ¬ IsWittEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ))) (FGModuleCat.{0} ℂ) :=
  fun h =>
    VecG.not_hasTrivialMugerCenter_klein (isWittEquivalent_fgModuleCat_hasTrivialMugerCenter h)

section UnitDetectsGenerated

variable {M : Type u} [Category.{v} M] [Preadditive M] [MonoidalCategory M]
  [MonoidalPreadditive M]

/-- If the identity of every object is a sum of morphisms through the unit object, the unit
object detects morphisms out of tensor products. -/
theorem unitDetects_of_sum_comp_eq_id
    (hgen : ∀ X : M, ∃ (n : ℕ) (i : Fin n → (𝟙_ M ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ M)),
      ∑ j, p j ≫ i j = 𝟙 X) : UnitDetects M := by
  intro X U Z g h hgh
  obtain ⟨n, f, p, hsum⟩ := hgen U
  have key : ∀ m : X ⊗ U ⟶ Z, m = ∑ j, X ◁ p j ≫ X ◁ f j ≫ m := by
    intro m
    have h2 : X ◁ (∑ j, p j ≫ f j) ≫ m = m := by
      rw [hsum, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [whiskerLeft_sum, Preadditive.sum_comp] at h2
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h2
    exact h2.symm
  rw [key g, key h]
  exact Finset.sum_congr rfl fun j _ => by rw [hgh (f j)]

end UnitDetectsGenerated

section MugerCenterGenerated

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

omit [MonoidalPreadditive C] in
/-- In a braided category with trivial Müger centre, the identity of every transparent object
is a sum of morphisms through the unit object, in the Müger centre. -/
theorem exists_sum_comp_eq_id_mugerCenter (hC : HasTrivialMugerCenter C)
    (U : (centralizer (⊤ : ObjectProperty C)).FullSubcategory) :
    ∃ (n : ℕ) (i : Fin n → (𝟙_ (centralizer (⊤ : ObjectProperty C)).FullSubcategory ⟶ U))
      (p : Fin n → (U ⟶ 𝟙_ (centralizer (⊤ : ObjectProperty C)).FullSubcategory)),
      ∑ j, p j ≫ i j = 𝟙 U := by
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hC U.obj U.property
  let ι := (centralizer (⊤ : ObjectProperty C)).ι
  refine ⟨n, fun j => ι.preimage (b.ι j ≫ e.inv), fun j => ι.preimage (e.hom ≫ b.π j), ?_⟩
  apply ι.map_injective
  rw [ι.map_sum]
  simp only [Functor.map_comp, Functor.map_preimage, Category.assoc]
  have h1 : ∑ j, e.hom ≫ b.π j ≫ b.ι j ≫ e.inv = e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    simp
  rw [h1, IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
  rfl

/-- In a braided category with trivial Müger centre, the unit object detects morphisms out of
tensor products in the Müger centre: a transparent object is a direct sum of copies of the unit
object. -/
theorem unitDetects_mugerCenter (hC : HasTrivialMugerCenter C) :
    UnitDetects (centralizer (⊤ : ObjectProperty C)).FullSubcategory :=
  unitDetects_of_sum_comp_eq_id (exists_sum_comp_eq_id_mugerCenter hC)

end MugerCenterGenerated

section Reflexive

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

open TensorProduct in
/-- **A braided fusion category with trivial Müger centre is its own product with the centre of
its Müger centre.** Over an algebraically closed field, let `C` be a braided fusion category
with trivial Müger centre `C'`. Then `C'` is a fusion category, its centre is `C'` itself, and
`(X, Y) ↦ X ⊗ Y` exhibits `C` as the product of `C` and the centre of `C'`. -/
theorem isProductWithCenter_self_of_hasTrivialMugerCenter [IsFusion k C]
    (hC : HasTrivialMugerCenter C) : IsProductWithCenter k C C := by
  have hMP : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hML : MonoidalLinear k C := IsMultitensor.monoidalLinear (k := k)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hZ := (hasTrivialMugerCenter_iff_forall_simple k).1 hC
  have hT₀ : IsDeligneProduct k
      (((⊤ : ObjectProperty C).ι.prod (centralizer (⊤ : ObjectProperty C)).ι) ⋙ tensor C) :=
    isDeligneProduct_tensor_centralizer_of_forall k hsplit ⊤
      (fun w _ hw => hZ w.out inferInstance hw)
      (fun z => ⟨z.out, 𝟙_ C, trivial, centralizer_unit ⊤, ⟨(ρ_ _).symm⟩⟩)
  have hT₁ : IsDeligneProduct k
      ((𝟭 C).prod (centralizer (⊤ : ObjectProperty C)).ι ⋙ tensor C) := by
    refine ⟨hT₀.hasFiniteBiproducts, fun X X' Y Y' => ?_, fun Z => ?_⟩
    · obtain ⟨e, he⟩ := hT₀.exists_homEquiv ⟨X, trivial⟩ ⟨X', trivial⟩ Y Y'
      let eL : ((⟨X, trivial⟩ : (⊤ : ObjectProperty C).FullSubcategory) ⟶ ⟨X', trivial⟩) ≃ₗ[k]
          (X ⟶ X') :=
        LinearEquiv.ofBijective ((⊤ : ObjectProperty C).ι.mapLinearMap k)
          ⟨(⊤ : ObjectProperty C).ι.map_injective, (⊤ : ObjectProperty C).ι.map_surjective⟩
      refine ⟨(TensorProduct.congr eL.symm (LinearEquiv.refl k (Y ⟶ Y'))).trans e,
        fun f g => ?_⟩
      rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, he]
      have h1 : (⊤ : ObjectProperty C).ι.map (eL.symm f) = f := eL.apply_symm_apply f
      change (tensor C).map (Prod.mkHom ((⊤ : ObjectProperty C).ι.map (eL.symm f)) _) = _
      rw [h1]
      rfl
    · obtain ⟨n, X, Y, b, hb, hZ'⟩ := hT₀.exists_biproduct Z
      exact ⟨n, fun i => (X i).obj, Y, b, hb, hZ'⟩
  have hM := unitDetects_mugerCenter hC
  have hMF : IsFusion k (centralizer (⊤ : ObjectProperty C)).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  have := full_forget_of_unitDetects hM
  have := essSurj_forget_of_braided (M := (centralizer (⊤ : ObjectProperty C)).FullSubcategory)
  let _ : (DrinfeldCenter.forget (centralizer (⊤ : ObjectProperty C)).FullSubcategory).Braided :=
    { toMonoidal := DrinfeldCenter.instMonoidalForget
      braided := μ_comp_forget_map_braiding_of_unitDetects hM }
  refine isProductWithCenter_iff.2 ⟨(centralizer (⊤ : ObjectProperty C)).FullSubcategory,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hMF,
    (𝟭 C).prod (DrinfeldCenter.forget (centralizer (⊤ : ObjectProperty C)).FullSubcategory) ⋙
      ((𝟭 C).prod (centralizer (⊤ : ObjectProperty C)).ι ⋙ tensor C), inferInstance,
    hT₁.prod_comp k (𝟭 C) (DrinfeldCenter.forget _), ?_⟩
  exact prod_braided_comp_braiding (𝟭 C) (DrinfeldCenter.forget _) _
    (isProdBraided_prod_comp_tensor (𝟭 C) (centralizer (⊤ : ObjectProperty C)).ι
      fun X Y => (Y.property X trivial).symm)

/-- **Reflexivity on the source's domain.** Over an algebraically closed field, a braided fusion
category with trivial Müger centre is Witt equivalent to itself. -/
theorem isWittEquivalent_refl_of_hasTrivialMugerCenter [IsFusion k C]
    (hC : HasTrivialMugerCenter C) : IsWittEquivalent k C C :=
  ⟨inferInstance, inferInstance,
    C, inferInstance, inferInstance, inferInstance, inferInstance,
    IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear (k := k),
    inferInstance,
    C, inferInstance, inferInstance, inferInstance, inferInstance,
    IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear (k := k),
    inferInstance,
    isProductWithCenter_self_of_hasTrivialMugerCenter hC,
    isProductWithCenter_self_of_hasTrivialMugerCenter hC, IsBraidedEquivalent.refl k C⟩

/-- **Braided equivalent categories are Witt equivalent.** Over an algebraically closed field, a
braided category that is braided equivalent to a braided fusion category `C` with trivial Müger
centre is Witt equivalent to `C`. -/
theorem isWittEquivalent_of_isBraidedEquivalent [IsFusion k C] (hC : HasTrivialMugerCenter C)
    {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] (h : IsBraidedEquivalent k D C) : IsWittEquivalent k D C :=
  isWittEquivalent_of_isBraidedEquivalent_left h (isWittEquivalent_refl_of_hasTrivialMugerCenter hC)

/-- **A product with a centre is Witt equivalent to its factor.** Over an algebraically closed
field, let the braided fusion category `P` with trivial Müger centre be a product of a braided
fusion category `D` with the centre of a fusion category. Then `P` is Witt equivalent to
`D`. -/
theorem isWittEquivalent_of_isProductWithCenter [IsFusion k C] (hC : HasTrivialMugerCenter C)
    {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFusion k D] (h : IsProductWithCenter k D C) :
    IsWittEquivalent k C D :=
  ⟨inferInstance, inferInstance,
    C, inferInstance, inferInstance, inferInstance, inferInstance,
    IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear (k := k),
    inferInstance,
    C, inferInstance, inferInstance, inferInstance, inferInstance,
    IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear (k := k),
    inferInstance,
    isProductWithCenter_self_of_hasTrivialMugerCenter hC, h, IsBraidedEquivalent.refl k C⟩

end Reflexive

open FSymbol.Fibonacci in
/-- **Example.** The Fibonacci category over the complex numbers, a braided fusion category with
two simple objects and trivial Müger centre, is Witt equivalent to itself. -/
theorem isWittEquivalent_fib : IsWittEquivalent ℂ (Fib complexDatum) (Fib complexDatum) :=
  have := Fib.isFusion complexDatum
  isWittEquivalent_refl_of_hasTrivialMugerCenter Fib.hasTrivialMugerCenter


section TrivialClassCenters

variable {k : Type v} [Field k] [IsAlgClosed k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- **The Müger centre of a non-degenerate braided fusion category is the category of vector
spaces.** Over an algebraically closed field, the full subcategory of transparent objects of a
braided fusion category with trivial Müger centre is braided equivalent to the category of
finite-dimensional vector spaces, by `X ↦ Hom(𝟙, X)`. -/
theorem isBraidedEquivalent_mugerCenter_fgModuleCat [IsFusion k C]
    (hC : HasTrivialMugerCenter C) :
    IsBraidedEquivalent k (centralizer (⊤ : ObjectProperty C)).FullSubcategory
      (FGModuleCat.{v} k) := by
  have hMP : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hML : MonoidalLinear k C := IsMultitensor.monoidalLinear (k := k)
  have hMF : IsFusion k (centralizer (⊤ : ObjectProperty C)).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  have := IsLocallyFinite.hasFiniteBiproducts k
    (centralizer (⊤ : ObjectProperty C)).FullSubcategory
  have hunit : Function.Bijective fun a : k =>
      a • 𝟙 (𝟙_ (centralizer (⊤ : ObjectProperty C)).FullSubcategory) := by
    have h0 : Function.Bijective (algebraMap k
        (End (𝟙_ (centralizer (⊤ : ObjectProperty C)).FullSubcategory))) := IsFusion.unit_end
    have h1 : (fun a : k => a • 𝟙 (𝟙_ (centralizer (⊤ : ObjectProperty C)).FullSubcategory)) =
        algebraMap k (End (𝟙_ (centralizer (⊤ : ObjectProperty C)).FullSubcategory)) := by
      funext a
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h1]
    exact h0
  exact isBraidedEquivalent_fgModuleCat_of_unit hunit (exists_sum_comp_eq_id_mugerCenter hC)

open TensorProduct in
/-- **A non-degenerate braided fusion category is the product of its Müger centre and
itself.** Over an algebraically closed field, for a braided fusion category `C` with trivial
Müger centre `C'`, the functor `(X, Y) ↦ X ⊗ Y` exhibits `C` as the Deligne product of `C'` and
`C`. -/
theorem isDeligneProduct_mugerCenter_tensor [IsFusion k C] (hC : HasTrivialMugerCenter C) :
    IsDeligneProduct k ((centralizer (⊤ : ObjectProperty C)).ι.prod (𝟭 C) ⋙ tensor C) := by
  have hMP : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have hML : MonoidalLinear k C := IsMultitensor.monoidalLinear (k := k)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hZ := (hasTrivialMugerCenter_iff_forall_simple k).1 hC
  have hall : ∀ X : C, centralizer (centralizer (⊤ : ObjectProperty C)) X := fun X Y hY =>
    (hY X trivial).symm
  have hT₀ : IsDeligneProduct k (((centralizer (⊤ : ObjectProperty C)).ι.prod
      (centralizer (centralizer (⊤ : ObjectProperty C))).ι) ⋙ tensor C) :=
    isDeligneProduct_tensor_centralizer_of_forall k hsplit (centralizer ⊤)
      (fun w hw _ => hZ w.out inferInstance hw)
      (fun z => ⟨𝟙_ C, z.out, centralizer_unit ⊤, hall z.out, ⟨(λ_ _).symm⟩⟩)
  refine ⟨hT₀.hasFiniteBiproducts, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨e, he⟩ := hT₀.exists_homEquiv X X' ⟨Y, hall Y⟩ ⟨Y', hall Y'⟩
    let eR : ((⟨Y, hall Y⟩ : (centralizer (centralizer (⊤ : ObjectProperty C))).FullSubcategory) ⟶
        ⟨Y', hall Y'⟩) ≃ₗ[k] (Y ⟶ Y') :=
      LinearEquiv.ofBijective
        ((centralizer (centralizer (⊤ : ObjectProperty C))).ι.mapLinearMap k)
        ⟨(centralizer (centralizer (⊤ : ObjectProperty C))).ι.map_injective,
          (centralizer (centralizer (⊤ : ObjectProperty C))).ι.map_surjective⟩
    refine ⟨(TensorProduct.congr (LinearEquiv.refl k (X ⟶ X')) eR.symm).trans e,
      fun f g => ?_⟩
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, he]
    have h1 : (centralizer (centralizer (⊤ : ObjectProperty C))).ι.map (eR.symm g) = g :=
      eR.apply_symm_apply g
    change (tensor C).map (Prod.mkHom _
      ((centralizer (centralizer (⊤ : ObjectProperty C))).ι.map (eR.symm g))) = _
    rw [h1]
    rfl
  · obtain ⟨n, X, Y, b, hb, hZ'⟩ := hT₀.exists_biproduct Z
    exact ⟨n, X, fun i => (Y i).obj, b, hb, hZ'⟩

variable (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A]

/-- Over an algebraically closed field, let `A` be a fusion category whose centre is a fusion
category. Then the centre of `A` is a product of its own Müger centre with the centre of `A`,
by the functor `(X, Y) ↦ X ⊗ Y`. -/
theorem isProductWithCenter_mugerCenter_center [IsFusion k A] [IsFusion k (DrinfeldCenter A)] :
    IsProductWithCenter k (centralizer (⊤ : ObjectProperty (DrinfeldCenter A))).FullSubcategory
      (DrinfeldCenter A) := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hC : HasTrivialMugerCenter (DrinfeldCenter A) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  exact isProductWithCenter_iff.2 ⟨A, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (centralizer (⊤ : ObjectProperty (DrinfeldCenter A))).ι.prod (𝟭 (DrinfeldCenter A)) ⋙
      tensor (DrinfeldCenter A), inferInstance, isDeligneProduct_mugerCenter_tensor hC,
    isProdBraided_prod_comp_tensor (centralizer (⊤ : ObjectProperty (DrinfeldCenter A))).ι
      (𝟭 (DrinfeldCenter A)) fun X Y => X.property Y trivial⟩

/-- **Centres are in the trivial Witt class.** Over an algebraically closed field, let `A` be a
fusion category whose centre is a fusion category. Then the centre of `A` is Witt equivalent to
the category of finite-dimensional vector spaces. -/
theorem isWittEquivalent_center_fgModuleCat_of_isFusion [IsFusion k A]
    [IsFusion k (DrinfeldCenter A)] :
    IsWittEquivalent k (DrinfeldCenter A) (FGModuleCat.{v} k) := by
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have hC : HasTrivialMugerCenter (DrinfeldCenter A) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance
  exact ⟨inferInstance, fgModuleCat_isFusion,
    DrinfeldCenter A, inferInstance, inferInstance, inferInstance, inferInstance,
    IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear (k := k),
    inferInstance,
    DrinfeldCenter A, inferInstance, inferInstance, inferInstance, inferInstance,
    IsMultitensor.monoidalPreadditiveB (k := k), IsMultitensor.monoidalLinear (k := k),
    inferInstance, isProductWithCenter_self_of_hasTrivialMugerCenter hC,
    isProductWithCenter_of_isBraidedEquivalent
      (isBraidedEquivalent_mugerCenter_fgModuleCat hC).symm
      (isProductWithCenter_mugerCenter_center A),
    IsBraidedEquivalent.refl k _⟩

/-- **Centres are in the trivial Witt class, in characteristic zero.** Over an algebraically
closed field of characteristic zero, the centre of every fusion category is Witt equivalent to
the category of finite-dimensional vector spaces. -/
theorem isWittEquivalent_center_fgModuleCat_of_charZero [CharZero k] [IsFusion k A] :
    IsWittEquivalent k (DrinfeldCenter A) (FGModuleCat.{v} k) :=
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero k (C := A)
  isWittEquivalent_center_fgModuleCat_of_isFusion A

/-- **The trivial Witt class contains the centres.** Over an algebraically closed field of
characteristic zero, a braided category that is braided equivalent to the centre of a fusion
category is Witt equivalent to the category of finite-dimensional vector spaces. -/
theorem isWittEquivalent_fgModuleCat_of_isBraidedEquivalent_center [CharZero k] [IsFusion k A]
    (h : IsBraidedEquivalent k C (DrinfeldCenter A)) :
    IsWittEquivalent k C (FGModuleCat.{v} k) :=
  isWittEquivalent_of_isBraidedEquivalent_left h
    (isWittEquivalent_center_fgModuleCat_of_charZero A)

end TrivialClassCenters

open groupCohomology in
/-- **Example.** For a finite group `G` and a 3-cocycle `ω`, the centre of the category of
`G`-graded complex vector spaces with associativity constraint `ω` is Witt equivalent to the
category of finite-dimensional complex vector spaces. -/
theorem isWittEquivalent_center_vecG (G : Type) [Group G] [Finite G]
    (ω : mulCocycles₃ G ℂˣ) :
    IsWittEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (FGModuleCat.{0} ℂ) :=
  isWittEquivalent_center_fgModuleCat_of_charZero (VecG ℂ ω)

open groupCohomology in
/-- **Example: Witt equivalent, not braided equivalent.** The toric code, the centre of the
category of complex vector spaces graded by the group with two elements, with the trivial
3-cocycle, is Witt equivalent to the category of finite-dimensional complex vector spaces, and
it is not braided equivalent to it: it has simple objects that are not isomorphic to each
other. -/
theorem isWittEquivalent_and_not_isBraidedEquivalent_toricCode
    (ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) (hω : ω = 1) :
    IsWittEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (FGModuleCat.{0} ℂ) ∧
      ¬ IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ ω)) (FGModuleCat.{0} ℂ) := by
  subst hω
  refine ⟨isWittEquivalent_center_vecG (Multiplicative (ZMod 2)) 1, ?_⟩
  rintro ⟨F, hB, hF, hE⟩
  obtain ⟨X, h1, h2, -⟩ := VecG.exists_toric_simples_drinfeldCenter_unit ℂ two_ne_zero
  have hs0 : Simple (F.obj (X 0)) := simple_obj F _
  have hs1 : Simple (F.obj (X (1, 0))) := simple_obj F _
  obtain ⟨e⟩ := fgModuleCat_simple_iso (F.obj (X 0))
  obtain ⟨e'⟩ := fgModuleCat_simple_iso (F.obj (X (1, 0)))
  obtain ⟨t, -, huniq⟩ := h2 (X 0) (h1 0)
  have h3 : (0 : ZMod 2 × ZMod 2) = t := huniq 0 ⟨Iso.refl _⟩
  have h4 : ((1, 0) : ZMod 2 × ZMod 2) = t := huniq (1, 0) ⟨F.preimageIso (e ≪≫ e'.symm)⟩
  exact absurd (h4.trans h3.symm) (by decide)

section Dimension

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

/-- Over an algebraically closed field of characteristic zero, a product `P` of a braided
fusion category `C` with the centre of a fusion category `A` is a fusion category, and its
global dimension is that of `C` times the square of a totally positive number, the global
dimension of `A`. -/
theorem isProductWithCenter_globalDim [IsFusion k C] {P : Type u₃} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    (h : IsProductWithCenter k C P) :
    IsFusion k P ∧ ∀ [RightRigidCategory P],
      ∃ a : k, IsTotallyPositiveB a ∧ globalDim k P = globalDim k C * a ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, hA, T, _, hT, -⟩ := isProductWithCenter_iff.1 h
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  have hrigid : Nonempty (RigidCategory P) := by
    let _ : RigidCategory C := IsMultitensor.rigidCategory k C
    have := IsLocallyFinite.hasFiniteBiproducts k C
    have := IsLocallyFinite.hasFiniteBiproducts k (DrinfeldCenter A)
    exact hT.nonempty_rigidCategory
  have hP : IsFusion k P := by
    let _ : RigidCategory P := hrigid.some
    exact isFusion_of_isDeligneProduct hT
  refine ⟨hP, ?_⟩
  intro RP
  exact ⟨globalDim k A, isTotallyPositive_globalDim k A, by
    rw [globalDim_eq_mul_of_isDeligneProduct hT, globalDim_drinfeldCenter_eq_sq k A]⟩

/-- **A Witt invariant: the global dimension up to squares of totally positive numbers.** Over
an algebraically closed field of characteristic zero, let the braided fusion categories `C` and
`D` be Witt equivalent. Then `dim C · a² = dim D · b²` for totally positive numbers `a` and
`b`, the global dimensions of the two fusion categories whose centres are used. -/
theorem isWittEquivalent_globalDim [IsFusion k C] [IsFusion k D] (h : IsWittEquivalent k C D) :
    ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
      globalDim k C * a ^ 2 = globalDim k D * b ^ 2 := by
  obtain ⟨-, -, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _, h₁, h₂, F, hB, hF, hE⟩ := h
  obtain ⟨hP₁, key₁⟩ := isProductWithCenter_globalDim h₁
  obtain ⟨hP₂, key₂⟩ := isProductWithCenter_globalDim h₂
  let _ : RigidCategory P₁ := IsMultitensor.rigidCategory k P₁
  let _ : RigidCategory P₂ := IsMultitensor.rigidCategory k P₂
  obtain ⟨a, ha, ea⟩ := key₁
  obtain ⟨b, hb, eb⟩ := key₂
  have := hF.1
  have := hF.2.1
  exact ⟨a, b, ha, hb, by rw [← ea, ← eb, globalDim_eq_of_equivalence k F]⟩

end Dimension

section CharZero

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- **On braided fusion categories in characteristic zero, Witt equivalence is the source's
relation.** Over an algebraically closed field of characteristic zero, two braided fusion
categories `C` and `D` are Witt equivalent if and only if some product `P₁` of `C` with the
centre of a fusion category and some product `P₂` of `D` with the centre of a fusion category
are braided equivalent: such products are fusion categories, so the bilinearity of their tensor
products holds by itself. -/
theorem isWittEquivalent_iff_of_charZero [IsFusion k C] [IsFusion k D] :
    IsWittEquivalent k C D ↔
      ∃ (P₁ : Type (max u₁ (v + 1))) (_ : Category.{v} P₁) (_ : Preadditive P₁)
        (_ : Linear k P₁) (_ : MonoidalCategory P₁) (_ : BraidedCategory P₁)
        (P₂ : Type (max u₂ (v + 1))) (_ : Category.{v} P₂) (_ : Preadditive P₂)
        (_ : Linear k P₂) (_ : MonoidalCategory P₂) (_ : BraidedCategory P₂),
        IsProductWithCenter k C P₁ ∧ IsProductWithCenter k D P₂ ∧
          IsBraidedEquivalent k P₁ P₂ := by
  constructor
  · rintro ⟨-, -, P₁, i₁, i₂, i₃, i₄, i₅, i₆, i₇, P₂, j₁, j₂, j₃, j₄, j₅, j₆, j₇, h₁, h₂, h₃⟩
    exact ⟨P₁, i₁, i₂, i₃, i₄, i₇, P₂, j₁, j₂, j₃, j₄, j₇, h₁, h₂, h₃⟩
  · rintro ⟨P₁, i₁, i₂, i₃, i₄, i₅, P₂, j₁, j₂, j₃, j₄, j₅, h₁, h₂, h₃⟩
    let _ : RigidCategory C := IsMultitensor.rigidCategory k C
    let _ : RigidCategory D := IsMultitensor.rigidCategory k D
    have hP₁ : IsFusion k P₁ := (isProductWithCenter_globalDim h₁).1
    have hP₂ : IsFusion k P₂ := (isProductWithCenter_globalDim h₂).1
    exact ⟨inferInstance, inferInstance,
      P₁, i₁, i₂, i₃, i₄, IsMultitensor.monoidalPreadditiveB (k := k),
      IsMultitensor.monoidalLinear (k := k), i₅,
      P₂, j₁, j₂, j₃, j₄, IsMultitensor.monoidalPreadditiveB (k := k),
      IsMultitensor.monoidalLinear (k := k), j₅, h₁, h₂, h₃⟩

end CharZero

section Swap

variable (C : Type u₁) [Category.{v} C] [MonoidalCategory C]
  (D : Type u₂) [Category.{v} D] [MonoidalCategory D]

/-- Exchanging the two factors of a product of monoidal categories is a monoidal functor, with
identities as structure morphisms. -/
@[instance_reducible]
def prodSwapMonoidal : (CategoryTheory.Prod.swap C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl
      μIso_hom_natural_right := fun _ _ => by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl
      associativity := fun _ _ _ => by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, id_whiskerRight,
          MonoidalCategory.whiskerLeft_id]
        rfl
      left_unitality := fun _ => by
        simp only [Iso.refl_hom, Category.id_comp, id_whiskerRight]
        rfl
      right_unitality := fun _ => by
        simp only [Iso.refl_hom, Category.id_comp, MonoidalCategory.whiskerLeft_id]
        rfl }

variable {C D} [BraidedCategory C] [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- Exchanging the two variables of a functor that is braided for the product braiding gives a
functor that is braided for the product braiding. -/
theorem IsProdBraided.swap (T : C × D ⥤ E) [T.Monoidal] (hT : IsProdBraided T) :
    letI := prodSwapMonoidal D C
    IsProdBraided (CategoryTheory.Prod.swap D C ⋙ T) := by
  let _ := prodSwapMonoidal D C
  intro Y Y' X X'
  have h1 : ∀ (A B : D × C), Functor.LaxMonoidal.μ (CategoryTheory.Prod.swap D C) A B = 𝟙 _ :=
    fun _ _ => rfl
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, h1, h1, T.map_id, T.map_id,
    Category.comp_id, Category.comp_id]
  exact hT X X' Y Y'

end Swap

section TwoCenters

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A]
  (B : Type (v + 1)) [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear k B]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P]

/-- **Two centres are Witt equivalent through their product.** Over an algebraically closed
field of characteristic zero, let `A` and `B` be fusion categories and let `P` be a Deligne
product of their centres, by a monoidal functor that is braided for the product braiding. Then
the centres of `A` and `B` are Witt equivalent: `P` is a product of the centre of `A` with the
centre of `B` and, with the two variables exchanged, a product of the centre of `B` with the
centre of `A`. -/
theorem isWittEquivalent_center_center_of_isDeligneProduct [IsFusion k A] [IsFusion k B]
    (T : DrinfeldCenter A × DrinfeldCenter B ⥤ P) [T.Monoidal] (hT : IsDeligneProduct k T)
    (hB : IsProdBraided T) : IsWittEquivalent k (DrinfeldCenter A) (DrinfeldCenter B) := by
  have hZA : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hZB : IsFusion k (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ := prodSwapMonoidal (DrinfeldCenter B) (DrinfeldCenter A)
  have h₁ : IsProductWithCenter k (DrinfeldCenter A) P :=
    isProductWithCenter_iff.2 ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, T, inferInstance, hT, hB⟩
  have h₂ : IsProductWithCenter k (DrinfeldCenter B) P :=
    isProductWithCenter_iff.2 ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, CategoryTheory.Prod.swap _ _ ⋙ T,
      inferInstance, hT.swap, hB.swap T⟩
  exact isWittEquivalent_iff_of_charZero.2
    ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      h₁, h₂, IsBraidedEquivalent.refl k P⟩

end TwoCenters

open FSymbol.Fibonacci in
/-- **Non-example on the source's domain.** The Fibonacci category over the complex numbers is
a braided fusion category with trivial Müger centre, and it is not Witt equivalent to the
category of finite-dimensional complex vector spaces: its global dimension `x`, a root of
`x² - 5x + 5`, is not the square of a quotient of totally positive numbers. -/
theorem not_isWittEquivalent_fib_fgModuleCat :
    IsFusion ℂ (Fib complexDatum) ∧ HasTrivialMugerCenter (Fib complexDatum) ∧
      ¬ IsWittEquivalent ℂ (Fib complexDatum) (FGModuleCat.{0} ℂ) := by
  refine ⟨Fib.isFusion complexDatum, Fib.hasTrivialMugerCenter, fun h => ?_⟩
  have := Fib.isFusion complexDatum
  have : IsFusion ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isFusion
  let _ : RigidCategory (Fib complexDatum) := (Fib.nonempty_rigidCategory complexDatum).some
  obtain ⟨a, b, ha, hb, e⟩ := isWittEquivalent_globalDim h
  rw [globalDim_eq_one_of_forall_iso_unit ℂ fun X _ => fgModuleCat_simple_iso X, one_mul] at e
  exact MinpolyRoots.mul_sq_ne_sq_of_quadratic (Fib.globalDim_sq complexDatum) ha hb e

open FSymbol.Fibonacci in
/-- **The Fibonacci category is not in the trivial Witt class.** The Fibonacci category over
the complex numbers is not Witt equivalent to the centre of any fusion category: the global
dimension of a centre is the square of a totally positive number. -/
theorem not_isWittEquivalent_fib_center (A : Type u) [Category.{0} A] [Preadditive A]
    [Linear ℂ A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A]
    [IsFusion ℂ A] : ¬ IsWittEquivalent ℂ (Fib complexDatum) (DrinfeldCenter A) := by
  intro h
  have := Fib.isFusion complexDatum
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ : RigidCategory (Fib complexDatum) := (Fib.nonempty_rigidCategory complexDatum).some
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory ℂ (DrinfeldCenter A)
  obtain ⟨a, b, ha, hb, e⟩ := isWittEquivalent_globalDim h
  rw [globalDim_drinfeldCenter_eq_sq ℂ A, ← mul_pow] at e
  refine MinpolyRoots.mul_sq_ne_sq_of_quadratic (Fib.globalDim_sq complexDatum) ha ?_ e
  exact MinpolyRoots.forall_root_mul (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
    (fun _ ⟨r, hr, e₁⟩ _ ⟨t, ht, e₂⟩ =>
      ⟨r * t, mul_pos hr ht, by rw [e₁, e₂, Complex.ofReal_mul]⟩)
    (isTotallyPositive_globalDim ℂ A) hb

end TensorCat
