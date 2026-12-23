/-
Tests for cocontinuous linear functors, cocontinuous bilinear functors and the
Deligne–Kelly tensor product.
-/
import Canon.PrTensor.DeligneKelly
import Canon.Lemmas.FurtherNotions.KellyProduct.Absolute
import Canon.Lemmas.PrOperad.Multilinear
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.DeligneKellyEnoughProjectives
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.Family
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.PrTensor.Tensor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Core
import Mathlib.Data.Complex.Basic

/-!
# Tests for the Deligne–Kelly tensor product

* Tensoring with a vector space is cocontinuous linear; `Hom(V, -)` on vector spaces is
  linear, and it is cocontinuous exactly when `V` is finite-dimensional; complex conjugation
  of the scalars is additive and cocontinuous, but not linear. Identity functors and
  composites of cocontinuous linear functors are cocontinuous linear.
* The tensor product of vector spaces is cocontinuous bilinear, and so is the functor of two
  variables that is constantly zero; the two projections `(V, W) ↦ V` and `(V, W) ↦ W` are
  not, and neither is `(V, W) ↦ Hom(U, V) ⊗ W` for `U` of infinite dimension, which is
  cocontinuous in `W` only, nor `(V, W) ↦ V̄ ⊗ W` on complex vector spaces, which is linear
  in `W` only.
* Cocontinuous bilinear functors are the functors of two variables that are cocontinuous and linear
  in each variable in the sense of `PrTensor.IsCocontinuousMultilinear`.
* The unit law: a cocontinuous bilinear functor `T` from vector spaces and `X` to `X` with
  `T(k, -) ≅ 𝟭` exhibits `X` as the Deligne–Kelly product of vector spaces and `X`. So the
  tensor product exhibits the category of vector spaces as the Deligne–Kelly product of two
  copies of itself; the functor of two variables that is constantly zero does not.
* Any two locally presentable linear categories have a Deligne–Kelly product.
* Every cocontinuous bilinear functor factors through a Deligne–Kelly product, and
  isomorphisms of composites come from unique isomorphisms of the factors; the product is
  symmetric; it is unique up to an equivalence that carries one universal functor to the
  other, so every Deligne–Kelly product of vector spaces with vector spaces is equivalent to
  the category of vector spaces.
* The universal property restricts to an equivalence of groupoids, the form in which the
  source states it; the tensor product of finite-dimensional vector spaces is no
  Deligne–Kelly product, its target not being locally presentable.
* The product of two categories with enough compact projectives has enough compact projectives: the
  products of compact projective generators are compact projective and generate it.
* The objects `T (m, n)` of a Deligne–Kelly product detect zero: a cocontinuous linear
  functor out of it that sends all of them to zero objects sends every object to a zero
  object. Hence the product with a zero category, such as the category of families of vector
  spaces indexed by the empty type, is zero.
* The product commutes with families: if `T` exhibits `P` as the Deligne–Kelly product of `M`
  and `N`, then `((A i), n) ↦ (T (A i, n))` exhibits the category of families in `P` as the
  Deligne–Kelly product of the category of families in `M` and `N`, and likewise in the
  second variable. Hence the families of vector spaces indexed by `I` and `J`, with
  `((V i), (W j)) ↦ (V i ⊗ W j)`, are the Deligne–Kelly product of the families indexed by
  `I` and the families indexed by `J`: a product neither factor of which is equivalent to
  the category of vector spaces when `I` and `J` have two distinct elements each.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

section Vect

variable (k : Type u) [Field k]

/-! ### Cocontinuous linear functors -/

/-- Tensoring on the left with a vector space is a cocontinuous linear functor. -/
theorem isCocontinuousLinear_tensorLeft_moduleCat (V : ModuleCat.{u} k) :
    IsCocontinuousLinear k (tensorLeft V) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Tensoring with a vector space on the left and with another one on the right is a
cocontinuous linear functor, as a composite of two such functors. -/
theorem isCocontinuousLinear_tensorLeft_comp_tensorRight_moduleCat (V W : ModuleCat.{u} k) :
    IsCocontinuousLinear k (tensorLeft V ⋙ tensorRight W) :=
  (isCocontinuousLinear_tensorLeft_moduleCat k V).comp k
    ⟨inferInstance, inferInstance, (isPrTensor_moduleCat k).preservesColimits_tensorRight W⟩

/-- On vector spaces the linear functor `Hom(V, -)` is cocontinuous exactly when `V` is
finite-dimensional. -/
theorem isCocontinuousLinear_linearCoyoneda_moduleCat_iff (V : ModuleCat.{u} k) :
    IsCocontinuousLinear k ((linearCoyoneda k (ModuleCat.{u} k)).obj (op V)) ↔
      Module.Finite k V :=
  ⟨fun h => PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k V h.2.2,
    fun _ => ⟨inferInstance, PrTensorLemmas.linear_linearCoyoneda_obj k _,
      PrTensorLemmas.preservesColimits_linearCoyoneda_of_finite k V⟩⟩

/-- For the space `V` of finitely supported sequences the functor `Hom(V, -)`, although
additive and linear, is not cocontinuous linear. -/
theorem not_isCocontinuousLinear_linearCoyoneda_finsupp :
    ¬ IsCocontinuousLinear k
      ((linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k (ℕ →₀ k)))) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k
    ((isCocontinuousLinear_linearCoyoneda_moduleCat_iff k _).1 h)

/-- Complex conjugation of the scalars, `V ↦ V̄`, is an additive and cocontinuous functor on
complex vector spaces, but it is not linear, hence not cocontinuous linear: it sends
multiplication by `i` on `ℂ` to multiplication by `-i`. -/
theorem not_isCocontinuousLinear_restrictScalars_conj :
    ¬ IsCocontinuousLinear ℂ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) := by
  rintro ⟨-, h, -⟩
  have h1 := h.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I
  have h2 : Complex.I * (1 : ℂ) = (starRingEnd ℂ) Complex.I * (1 : ℂ) :=
    congrArg (fun f => f.hom (1 : ℂ)) h1
  have h3 := congrArg Complex.im h2
  norm_num at h3

/-! ### Cocontinuous bilinear functors -/

/-- The tensor product of vector spaces is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_curriedTensor_moduleCat :
    IsCocontinuousBilinear k (curriedTensor (ModuleCat.{u} k)) :=
  (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor

/-- The first projection `(V, W) ↦ V` is not cocontinuous bilinear: for fixed `V = k` it is
constant in `W`, hence not additive. -/
theorem not_isCocontinuousBilinear_const :
    ¬ IsCocontinuousBilinear k (Functor.const (ModuleCat.{u} k) : ModuleCat.{u} k ⥤ _) :=
  fun h => by
    have := (h.1 (ModuleCat.of k k)).1
    exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
      (((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k k)).map_zero
        (ModuleCat.of k k) (ModuleCat.of k k))

/-- The second projection `(V, W) ↦ W` is not cocontinuous bilinear: for fixed `W = k` it is
constant in `V`, hence not additive. -/
theorem not_isCocontinuousBilinear_const_id :
    ¬ IsCocontinuousBilinear k
      ((Functor.const (ModuleCat.{u} k)).obj (𝟭 (ModuleCat.{u} k))) := fun h => by
  have := (h.2 (ModuleCat.of k k)).1
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    ((((Functor.const (ModuleCat.{u} k)).obj (𝟭 (ModuleCat.{u} k))).flip.obj
      (ModuleCat.of k k)).map_zero (ModuleCat.of k k) (ModuleCat.of k k))

/-- The functor `(V, W) ↦ Hom(U, V) ⊗ W`, for the space `U` of finitely supported sequences,
is linear in each variable and cocontinuous in `W`, but it is not cocontinuous bilinear: for
`W = k` it is not cocontinuous in `V`. -/
theorem not_isCocontinuousBilinear_hom_tensor :
    ¬ IsCocontinuousBilinear k
      ((linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k (ℕ →₀ k))) ⋙
        curriedTensor (ModuleCat.{u} k)) := fun h => by
  have h₃ := (h.2 (𝟙_ (ModuleCat.{u} k))).2.2
  have e : ((linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k (ℕ →₀ k))) ⋙
      curriedTensor (ModuleCat.{u} k)).flip.obj (𝟙_ (ModuleCat.{u} k)) ≅
      (linearCoyoneda k (ModuleCat.{u} k)).obj (op (ModuleCat.of k (ℕ →₀ k))) :=
    Functor.isoWhiskerLeft _ (rightUnitorNatIso (ModuleCat.{u} k)) ≪≫ Functor.rightUnitor _
  exact PrTensorLemmas.not_finite_finsupp_nat k
    (PrTensorLemmas.finite_of_preservesColimits_linearCoyoneda k _
      (preservesColimits_of_natIso e))

/-- The functor `(V, W) ↦ V̄ ⊗ W` on complex vector spaces, where `V̄` is `V` with the
complex conjugate scalars, is not cocontinuous bilinear: for `W = ℂ` it is complex conjugation
of the scalars, which is additive and cocontinuous but conjugate-linear. -/
theorem not_isCocontinuousBilinear_conj_tensor :
    ¬ IsCocontinuousBilinear ℂ
      (ModuleCat.restrictScalars.{0} (starRingEnd ℂ) ⋙ curriedTensor (ModuleCat.{0} ℂ)) :=
  fun h => by
    have e : (ModuleCat.restrictScalars.{0} (starRingEnd ℂ) ⋙
        curriedTensor (ModuleCat.{0} ℂ)).flip.obj (𝟙_ (ModuleCat.{0} ℂ)) ≅
        ModuleCat.restrictScalars.{0} (starRingEnd ℂ) :=
      Functor.isoWhiskerLeft _ (rightUnitorNatIso (ModuleCat.{0} ℂ)) ≪≫ Functor.rightUnitor _
    exact not_isCocontinuousLinear_restrictScalars_conj ((h.2 (𝟙_ _)).of_iso e)

/-! ### The Deligne–Kelly product with the category of vector spaces -/

/-- The unit law of the Deligne–Kelly product: the category of vector spaces is a unit.
A cocontinuous bilinear functor `T` from vector spaces and a locally presentable category `X`
to `X` whose restriction `T(k, -)` is isomorphic to the identity exhibits `X` as the
Deligne–Kelly product of the category of vector spaces and `X`. -/
theorem isDeligneKellyProduct_of_unit {X : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [IsLocallyPresentable.{u} X] (T : ModuleCat.{u} k ⥤ X ⥤ X)
    (hT : IsCocontinuousBilinear k T) (e : T.obj (ModuleCat.of k k) ≅ 𝟭 X) :
    IsDeligneKellyProduct k T where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hT
  isEquivalence L _ _ _ _ := by
    have hT₁ := fun x => (hT.2 x).1
    have hT₂ := fun x => (hT.2 x).2.1
    have hT₃ := fun x => (hT.2 x).2.2
    exact
      { faithful := ⟨fun {G G'} α β h => by
          refine InducedCategory.hom_ext (PrTensorLemmas.natTrans_ext_of_app_obj_unit T e
            fun x => ?_)
          exact congrArg (fun τ => (NatTrans.app (NatTrans.app τ.hom (ModuleCat.of k k)) x)) h⟩
        full := ⟨fun {G G'} θ => by
          have hG := G.property.2.2
          obtain ⟨α, hα⟩ := PrTensorLemmas.exists_natTrans_app_obj T e G.obj G'.obj θ.hom
          refine ⟨ObjectProperty.homMk α, InducedCategory.hom_ext ?_⟩
          ext V x
          exact hα V x⟩
        essSurj := ⟨fun F => by
          have h₁ := (F.property.1 (ModuleCat.of k k)).1
          have h₂ := (F.property.1 (ModuleCat.of k k)).2.1
          have h₃ := (F.property.1 (ModuleCat.of k k)).2.2
          have h₄ := fun x => (F.property.2 x).1
          have h₅ := fun x => (F.property.2 x).2.1
          have h₆ := fun x => (F.property.2 x).2.2
          obtain ⟨i⟩ := PrTensorLemmas.nonempty_comp_iso_of_unit T e F.obj
          exact ⟨⟨F.obj.obj (ModuleCat.of k k), F.property.1 _⟩, ⟨ObjectProperty.isoMk _ i⟩⟩⟩ }

/-- The tensor product of vector spaces exhibits the category of vector spaces as the
Deligne–Kelly product of two copies of itself. -/
theorem isDeligneKellyProduct_curriedTensor_moduleCat :
    IsDeligneKellyProduct k (curriedTensor (ModuleCat.{u} k)) :=
  have := (isPrTensor_moduleCat k).locallyPresentable
  isDeligneKellyProduct_of_unit k _ (isCocontinuousBilinear_curriedTensor_moduleCat k)
    (leftUnitorNatIso (ModuleCat.{u} k))

/-- The functor of two variables that is constantly the zero space is cocontinuous and
linear in each variable. -/
theorem isCocontinuousBilinear_const_zero :
    IsCocontinuousBilinear k ((Functor.const (ModuleCat.{u} k)).obj
      ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k PUnit.{u + 1}))) := by
  have hz : IsZero (ModuleCat.of k PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  exact ⟨fun _ => ⟨PrTensorLemmas.additive_of_isZero_obj _ fun _ => hz,
      PrTensorLemmas.linear_of_isZero_obj k _ fun _ => hz,
      PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj _ fun _ => hz⟩,
    fun _ => ⟨PrTensorLemmas.additive_of_isZero_obj _ fun _ => hz,
      PrTensorLemmas.linear_of_isZero_obj k _ fun _ => hz,
      PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj _ fun _ => hz⟩⟩

/-- The functor of two variables that is constantly the zero space, although cocontinuous
bilinear with a locally presentable target, is no Deligne–Kelly product of vector spaces
with vector spaces: the tensor product does not factor through it. -/
theorem not_isDeligneKellyProduct_const_zero :
    ¬ IsDeligneKellyProduct k ((Functor.const (ModuleCat.{u} k)).obj
      ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k PUnit.{u + 1}))) := fun h => by
  have := (isPrTensor_moduleCat k).locallyPresentable
  have := h.isEquivalence (ModuleCat.{u} k)
  let Φ := postcompBilinear k (ModuleCat.{u} k) _ h.isCocontinuousBilinear
  let T : (cocontinuousBilinear k (ModuleCat.{u} k) (ModuleCat.{u} k)
      (ModuleCat.{u} k)).FullSubcategory :=
    ⟨curriedTensor (ModuleCat.{u} k), isCocontinuousBilinear_curriedTensor_moduleCat k⟩
  have e := (cocontinuousBilinear k (ModuleCat.{u} k) (ModuleCat.{u} k)
    (ModuleCat.{u} k)).ι.mapIso (Φ.objObjPreimageIso T)
  have e₁ : (Φ.objPreimage T).obj.obj (ModuleCat.of k PUnit.{u + 1}) ≅
      𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k) :=
    (e.app (𝟙_ _)).app (𝟙_ _)
  have e₂ : (Φ.objPreimage T).obj.obj (ModuleCat.of k PUnit.{u + 1}) ≅
      ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k PUnit.{u + 1} :=
    (e.app (ModuleCat.of k PUnit.{u + 1})).app (ModuleCat.of k PUnit.{u + 1})
  have hz : IsZero (ModuleCat.of k PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  have hz' : IsZero (ModuleCat.of k PUnit.{u + 1} ⊗ ModuleCat.of k PUnit.{u + 1}) :=
    (tensorLeft (ModuleCat.of k PUnit.{u + 1})).map_isZero hz
  have hk : IsZero (ModuleCat.of k k) :=
    hz'.of_iso ((λ_ (𝟙_ (ModuleCat.{u} k))).symm ≪≫ e₁.symm ≪≫ e₂)
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k (hk.eq_of_src _ _)

/-- The tensor product of finite-dimensional vector spaces is no Deligne–Kelly product: the
category of finite-dimensional vector spaces is not locally presentable. -/
theorem not_isDeligneKellyProduct_curriedTensor_fgModuleCat :
    ¬ IsDeligneKellyProduct k (curriedTensor (FGModuleCat.{u} k)) := fun h =>
  PrTensorLemmas.not_isLocallyPresentable_fgModuleCat k h.isLocallyPresentable

end Vect

/-! ### General properties -/

section General

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

variable (M N) in
/-- Any two locally presentable linear categories have a Deligne–Kelly product. -/
theorem exists_isDeligneKellyProduct [IsLocallyPresentable.{u} M] [IsLocallyPresentable.{u} N] :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
      (T : M ⥤ N ⥤ P), IsDeligneKellyProduct k T :=
  FurtherNotions.KellyProduct.exists_isDeligneKellyProduct k M N

/-- A cocontinuous linear functor sends zero objects to zero objects. -/
theorem IsCocontinuousLinear.isZero_obj {F : M ⥤ N} (h : IsCocontinuousLinear k F) {X : M}
    (hX : IsZero X) : IsZero (F.obj X) :=
  have := h.1
  F.map_isZero hX

/-- A linear equivalence of categories is a cocontinuous linear functor. -/
theorem isCocontinuousLinear_of_isEquivalence (F : M ⥤ N) [F.Additive] [F.Linear k]
    [F.IsEquivalence] : IsCocontinuousLinear k F :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The cocontinuous linear functors contain the identity functors and are closed under
composition, as the 1-morphisms of `Pr` must be. -/
theorem isCocontinuousLinear_id_and_comp {F : M ⥤ N} {G : N ⥤ P}
    (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G) :
    IsCocontinuousLinear k (𝟭 M) ∧ IsCocontinuousLinear k (F ⋙ G) :=
  ⟨isCocontinuousLinear_id k, hF.comp k hG⟩

/-- A functor of two variables is cocontinuous bilinear exactly when the functor with the two
variables exchanged is. -/
theorem isCocontinuousBilinear_flip_iff (T : M ⥤ N ⥤ P) :
    IsCocontinuousBilinear k T.flip ↔ IsCocontinuousBilinear k T :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The notion for functors of several variables, in the case of two: a functor of two variables
on nonempty linear categories is cocontinuous bilinear exactly when it is, as a functor on the
product of the two categories, cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_iff_isCocontinuousMultilinear {C : Fin 2 → Type (u + 1)}
    [∀ i, Category.{u} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    [∀ i, Nonempty (C i)] (T : C 0 ⥤ C 1 ⥤ P) :
    IsCocontinuousBilinear k T ↔
      IsCocontinuousMultilinear k
        ((Pi.eval C 0).prod' (Pi.eval C 1) ⋙ Functor.uncurry.obj T) := by
  have e₀ (x : ∀ i, C i) : T.flip.obj (x 1) ≅
      single x 0 ⋙ (Pi.eval C 0).prod' (Pi.eval C 1) ⋙ Functor.uncurry.obj T :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => bifunctor_map_fst T f (x 1)
  have e₁ (x : ∀ i, C i) : T.obj (x 0) ≅
      single x 1 ⋙ (Pi.eval C 0).prod' (Pi.eval C 1) ⋙ Functor.uncurry.obj T :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => bifunctor_map_snd T (x 0) f
  constructor
  · rintro ⟨h₁, h₂⟩
    refine isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
    match i with
    | 0 =>
      obtain ⟨h, h', h''⟩ := h₂ (x 1)
      exact ⟨T.flip.obj (x 1), h, h', h'', ⟨e₀ x⟩⟩
    | 1 =>
      obtain ⟨h, h', h''⟩ := h₁ (x 0)
      exact ⟨T.obj (x 0), h, h', h'', ⟨e₁ x⟩⟩
  · intro h
    have x : ∀ i, C i := fun i => Classical.arbitrary (C i)
    refine ⟨fun X => ?_, fun Y => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h 1 (Function.update x 0 X)
      have e := (e₁ (Function.update x 0 X)).symm
      exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
    · obtain ⟨h₁, h₂, h₃⟩ := h 0 (Function.update x 1 Y)
      have e := (e₀ (Function.update x 1 Y)).symm
      exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

/-- The composite of a cocontinuous bilinear functor with a cocontinuous linear functor is
cocontinuous bilinear. -/
theorem IsCocontinuousBilinear.comp {T : M ⥤ N ⥤ P} (hT : IsCocontinuousBilinear k T)
    {G : P ⥤ L} (hG : IsCocontinuousLinear k G) :
    IsCocontinuousBilinear k (T ⋙ (Functor.whiskeringRight N P L).obj G) :=
  ((postcompBilinear k L T hT).obj ⟨G, hG⟩).property

/-- Every cocontinuous bilinear functor into a locally presentable category factors, up to
isomorphism, through a Deligne–Kelly product by a cocontinuous linear functor. -/
theorem IsDeligneKellyProduct.exists_comp_iso {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T)
    [IsLocallyPresentable.{u} L] (F : M ⥤ N ⥤ L) (hF : IsCocontinuousBilinear k F) :
    ∃ G : P ⥤ L, IsCocontinuousLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N P L).obj G ≅ F) := by
  have := h.isEquivalence L
  let Φ := postcompBilinear k L T h.isCocontinuousBilinear
  exact ⟨(Φ.objPreimage ⟨F, hF⟩).obj, (Φ.objPreimage ⟨F, hF⟩).property,
    ⟨(cocontinuousBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso ⟨F, hF⟩)⟩⟩

/-- Two cocontinuous linear functors out of a Deligne–Kelly product whose composites with
the universal functor are isomorphic are isomorphic. -/
theorem IsDeligneKellyProduct.nonempty_iso_of_comp_iso {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) [IsLocallyPresentable.{u} L] {G G' : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (e : T ⋙ (Functor.whiskeringRight N P L).obj G ≅
      T ⋙ (Functor.whiskeringRight N P L).obj G') : Nonempty (G ≅ G') := by
  have := h.isEquivalence L
  let Φ := postcompBilinear k L T h.isCocontinuousBilinear
  have e' : Φ.obj ⟨G, hG⟩ ≅ Φ.obj ⟨G', hG'⟩ := ObjectProperty.isoMk _ e
  exact ⟨(cocontinuousLinear k P L).ι.mapIso (Φ.preimageIso e')⟩

/-- An isomorphism between the composites of the universal functor of a Deligne–Kelly product
with two cocontinuous linear functors comes from exactly one isomorphism of these functors.
With the factorisation above this is the equivalence of groupoids of the cited definition. -/
theorem IsDeligneKellyProduct.existsUnique_iso_of_comp_iso {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) [IsLocallyPresentable.{u} L] {G G' : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (e : T ⋙ (Functor.whiskeringRight N P L).obj G ≅
      T ⋙ (Functor.whiskeringRight N P L).obj G') :
    ∃! i : G ≅ G',
      Functor.isoWhiskerLeft T ((Functor.whiskeringRight N P L).mapIso i) = e := by
  have := h.isEquivalence L
  let Φ := postcompBilinear k L T h.isCocontinuousBilinear
  let e' : Φ.obj ⟨G, hG⟩ ≅ Φ.obj ⟨G', hG'⟩ := ObjectProperty.isoMk _ e
  refine ⟨(cocontinuousLinear k P L).ι.mapIso (Φ.preimageIso e'), ?_, fun i hi => ?_⟩
  · ext : 1
    exact congrArg InducedCategory.Hom.hom (Φ.map_preimage e'.hom)
  · ext : 1
    have h₁ : Φ.map (ObjectProperty.homMk i.hom : (⟨G, hG⟩ :
        (cocontinuousLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩) = e'.hom :=
      InducedCategory.hom_ext (congrArg Iso.hom hi)
    exact congrArg InducedCategory.Hom.hom (Φ.map_injective (h₁.trans (Φ.map_preimage e'.hom).symm))

/-- The Deligne–Kelly product is symmetric: if `T` exhibits `P` as a Deligne–Kelly product of
`M` and `N`, then `T` with its two variables exchanged exhibits `P` as a Deligne–Kelly product
of `N` and `M`. -/
theorem IsDeligneKellyProduct.flip {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T) :
    IsDeligneKellyProduct k T.flip where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear := ⟨h.isCocontinuousBilinear.2, h.isCocontinuousBilinear.1⟩
  isEquivalence L _ _ _ _ := by
    have := h.isEquivalence L
    let Φ := postcompBilinear k L T h.isCocontinuousBilinear
    exact
      { faithful := ⟨fun {G G'} α β hαβ => Φ.map_injective (InducedCategory.hom_ext (by
          ext m n
          exact congrArg (fun τ => (NatTrans.app (NatTrans.app τ.hom n) m)) hαβ))⟩
        full := ⟨fun {G G'} θ => by
          let θ' : Φ.obj G ⟶ Φ.obj G' := ObjectProperty.homMk ((flipFunctor N M L).map θ.hom)
          refine ⟨Φ.preimage θ', InducedCategory.hom_ext ?_⟩
          ext n m
          exact congrArg (fun τ => (NatTrans.app (NatTrans.app τ.hom m) n)) (Φ.map_preimage θ')⟩
        essSurj := ⟨fun F => by
          let F' : (cocontinuousBilinear k M N L).FullSubcategory :=
            ⟨F.obj.flip, ⟨F.property.2, F.property.1⟩⟩
          exact ⟨Φ.objPreimage F', ⟨ObjectProperty.isoMk _ ((flipFunctor M N L).mapIso
            ((cocontinuousBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso F')))⟩⟩⟩ }

/-- A Deligne–Kelly product is unique: two Deligne–Kelly products of the same pair of
categories are related by an equivalence of categories, with a cocontinuous linear functor,
that carries the first universal functor to the second. -/
theorem IsDeligneKellyProduct.exists_equivalence {T : M ⥤ N ⥤ P} {T' : M ⥤ N ⥤ P'}
    (h : IsDeligneKellyProduct k T) (h' : IsDeligneKellyProduct k T') :
    ∃ e : P ≌ P', IsCocontinuousLinear k e.functor ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N P P').obj e.functor ≅ T') := by
  have := h.isLocallyPresentable
  have := h'.isLocallyPresentable
  obtain ⟨G, hG, ⟨a⟩⟩ := h.exists_comp_iso k T' h'.isCocontinuousBilinear
  obtain ⟨G', hG', ⟨a'⟩⟩ := h'.exists_comp_iso k T h.isCocontinuousBilinear
  have e₁ : T ⋙ (Functor.whiskeringRight N P P).obj (G ⋙ G') ≅
      T ⋙ (Functor.whiskeringRight N P P).obj (𝟭 P) :=
    Functor.isoWhiskerRight a ((Functor.whiskeringRight N P' P).obj G') ≪≫ a'
  have e₂ : T' ⋙ (Functor.whiskeringRight N P' P').obj (G' ⋙ G) ≅
      T' ⋙ (Functor.whiskeringRight N P' P').obj (𝟭 P') :=
    Functor.isoWhiskerRight a' ((Functor.whiskeringRight N P P').obj G) ≪≫ a
  obtain ⟨u⟩ := h.nonempty_iso_of_comp_iso k (hG.comp k hG') (isCocontinuousLinear_id k) e₁
  obtain ⟨c⟩ := h'.nonempty_iso_of_comp_iso k (hG'.comp k hG) (isCocontinuousLinear_id k) e₂
  exact ⟨CategoryTheory.Equivalence.mk G G' u.symm c, hG, ⟨a⟩⟩

/-- The universal property of a Deligne–Kelly product restricts to an equivalence between
the groupoid of cocontinuous linear functors `P ⥤ L` and natural isomorphisms and the
groupoid of cocontinuous bilinear functors `M × N → L` and natural isomorphisms. -/
theorem IsDeligneKellyProduct.isEquivalence_core {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) (L : Type (u + 1)) [Category.{u} L] [Preadditive L]
    [Linear k L] [IsLocallyPresentable.{u} L] :
    (postcompBilinear k L T h.isCocontinuousBilinear).core.IsEquivalence := by
  have := h.isEquivalence L
  exact (postcompBilinear k L T h.isCocontinuousBilinear).asEquivalence.core.isEquivalence_functor

/-- The target of a Deligne–Kelly product has all small colimits. -/
theorem IsDeligneKellyProduct.hasColimits {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T) :
    HasColimitsOfSize.{u, u} P := by
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := P)
    (self := h.isLocallyPresentable)
  infer_instance

/-- A Deligne–Kelly product of two categories with enough compact projectives has enough compact
projectives. -/
theorem IsDeligneKellyProduct.hasEnoughCompactProjectives {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) (hM : HasEnoughCompactProjectives k M)
    (hN : HasEnoughCompactProjectives k N) : HasEnoughCompactProjectives k P :=
  PrTensorLemmas.hasEnoughCompactProjectives_deligneKelly k h hM hN

/-- If compact projective objects `G i` and `H j` generate the two categories under small colimits,
then the objects `T (G i, H j)` are compact projective and generate the product. -/
theorem IsDeligneKellyProduct.isCompactProjective_and_colimitsClosure_eq_top {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) {I J : Type u} (G : I → M) (H : J → N)
    (hG : ∀ i, IsCompactProjective k (G i)) (hH : ∀ j, IsCompactProjective k (H j))
    (hG' : (ObjectProperty.ofObj G).colimitsClosure (fun K : Cat.{u, u} => (K : Type u)) = ⊤)
    (hH' : (ObjectProperty.ofObj H).colimitsClosure (fun K : Cat.{u, u} => (K : Type u)) = ⊤) :
    (∀ i j, IsCompactProjective k ((T.obj (G i)).obj (H j))) ∧
      (ObjectProperty.ofObj fun p : I × J => (T.obj (G p.1)).obj (H p.2)).colimitsClosure
        (fun K : Cat.{u, u} => (K : Type u)) = ⊤ :=
  ⟨fun i j => PrTensorLemmas.isCompactProjective_deligneKelly_obj k h (hG i) (hH j),
    PrTensorLemmas.colimitsClosure_deligneKelly_eq_top k h G H hG hH hG' hH'⟩

/-- The objects `T (m, n)` of a Deligne–Kelly product detect zero: a cocontinuous linear
functor from the product to a locally presentable category that sends every object `T (m, n)`
to a zero object sends every object to a zero object. -/
theorem IsDeligneKellyProduct.isZero_obj_of_forall_isZero_obj {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) [IsLocallyPresentable.{u} L] {G : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hz : ∀ (m : M) (n : N), IsZero (G.obj ((T.obj m).obj n)))
    (p : P) : IsZero (G.obj p) := by
  have h₁ : (𝟙 G : G ⟶ G) = 0 := h.natTrans_ext hG hG fun m n => (hz m n).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun τ => τ.app p) h₁)

/-- The Deligne–Kelly product with a zero category is zero: if every object of `N` is a zero
object, then every object of a Deligne–Kelly product of `M` and `N` is a zero object. -/
theorem IsDeligneKellyProduct.isZero_of_forall_isZero {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) (hN : ∀ n : N, IsZero n) (p : P) : IsZero p := by
  have := h.isLocallyPresentable
  exact h.isZero_obj_of_forall_isZero_obj k (isCocontinuousLinear_id k)
    (fun m n => (h.isCocontinuousBilinear.1 m).isZero_obj k (hN n)) p

/-- A value: in the category of families of vector spaces indexed by the empty type every
object is zero, so every object of a Deligne–Kelly product of `M` with this category is a
zero object. -/
theorem IsDeligneKellyProduct.isZero_of_family_pempty
    {T : M ⥤ (Discrete PEmpty.{u + 1} ⥤ ModuleCat.{u} k) ⥤ P} (h : IsDeligneKellyProduct k T)
    (p : P) : IsZero p :=
  h.isZero_of_forall_isZero k (fun B => B.isZero fun X => X.as.elim) p

/-- Every Deligne–Kelly product of the category of vector spaces with itself is equivalent
to the category of vector spaces, by an equivalence that carries the tensor product to the
universal functor. -/
theorem IsDeligneKellyProduct.exists_equivalence_moduleCat
    {T : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ P} (h : IsDeligneKellyProduct k T) :
    ∃ e : ModuleCat.{u} k ≌ P, Nonempty (curriedTensor (ModuleCat.{u} k) ⋙
      (Functor.whiskeringRight (ModuleCat.{u} k) (ModuleCat.{u} k) P).obj e.functor ≅ T) := by
  obtain ⟨e, -, he⟩ := (isDeligneKellyProduct_curriedTensor_moduleCat k).exists_equivalence k h
  exact ⟨e, he⟩

end General

/-! ### Families -/

section Family

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- For a cocontinuous bilinear functor `T`, the functor of two variables that sends a
family `(A i)`, indexed by a small type, and an object `n` to the family `(T (A i, n))` is
cocontinuous bilinear. -/
theorem IsCocontinuousBilinear.family {T : M ⥤ N ⥤ P} (hT : IsCocontinuousBilinear k T)
    (I : Type u) [HasColimitsOfSize.{u, u} M] [HasColimitsOfSize.{u, u} P] :
    IsCocontinuousBilinear k (T.flip ⋙ Functor.whiskeringRight (Discrete I) M P).flip := by
  change IsCocontinuousBilinear k (PrTensorLemmas.familyBifunctor I T)
  refine ⟨fun A => ⟨⟨fun {n n' f g} => ?_⟩, ⟨fun {n n'} f r => ?_⟩, ⟨fun {J} _ => ?_⟩⟩,
    fun n => ?_⟩
  · ext j
    have := (hT.1 (A.obj j)).1
    exact (T.obj (A.obj j)).map_add
  · ext j
    have := (hT.1 (A.obj j)).2.1
    exact (T.obj (A.obj j)).map_smul r f
  · refine preservesColimitsOfShape_of_evaluation _ _ fun j => ?_
    have := (hT.1 (A.obj j)).2.2
    exact (inferInstance : PreservesColimitsOfShape J (T.obj (A.obj j)))
  · have h₁ := (hT.2 n).1
    have h₂ := (hT.2 n).2.1
    have h₃ := (hT.2 n).2.2
    refine ⟨inferInstanceAs ((Functor.whiskeringRight (Discrete I) M P).obj
        (T.flip.obj n)).Additive, ⟨fun {A B} f r => ?_⟩,
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((Functor.whiskeringRight (Discrete I) M P).obj (T.flip.obj n)))⟩
    ext j
    exact (T.flip.obj n).map_smul r (f.app j)

/-- The Deligne–Kelly product commutes with families in the first variable: if `T` exhibits
`P` as a Deligne–Kelly product of `M` and `N`, then the functor that sends a family `(A i)`
of objects of `M`, indexed by a small type, and an object `n` of `N` to the family
`(T (A i, n))` exhibits the category of families in `P` as a Deligne–Kelly product of the
category of families in `M` and of `N`. Here `M` is assumed to have small colimits and `P`
pullbacks, from which Mathlib derives that the families in `P` form a locally presentable
category. -/
theorem IsDeligneKellyProduct.family {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T)
    (I : Type u) [HasColimitsOfSize.{u, u} M] [HasPullbacks P] :
    IsDeligneKellyProduct k (T.flip ⋙ Functor.whiskeringRight (Discrete I) M P).flip := by
  change IsDeligneKellyProduct k (PrTensorLemmas.familyBifunctor I T)
  have := h.isLocallyPresentable
  have hP : HasColimitsOfSize.{u, u} P := h.hasColimits k
  have hTI : IsCocontinuousBilinear k (PrTensorLemmas.familyBifunctor I T) :=
    h.isCocontinuousBilinear.family k I
  refine ⟨PrTensorLemmas.isLocallyPresentable_discrete_functor I P, hTI, fun L _ _ _ _ => ?_⟩
  have hL : HasColimitsOfSize.{u, u} L := by
    obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal.{u} L
    infer_instance
  have := h.isEquivalence L
  let Φ₁ := postcompBilinear k L T h.isCocontinuousBilinear
  have hT₃ : ∀ n : N, PreservesColimitsOfSize.{u, u} (T.flip.obj n) := fun n =>
    (h.isCocontinuousBilinear.2 n).2.2
  have hTI₃ : ∀ n : N,
      PreservesColimitsOfSize.{u, u} ((PrTensorLemmas.familyBifunctor I T).flip.obj n) :=
    fun n => (hTI.2 n).2.2
  let c := fun i : I => PrTensorLemmas.compFamilySingleIso T i
  have hsP : ∀ i : I, IsCocontinuousLinear k (PrTensorLemmas.familySingle (X := P) i) :=
    fun i => ⟨inferInstance, inferInstance, inferInstance⟩
  have hsM : ∀ i : I, IsCocontinuousLinear k (PrTensorLemmas.familySingle (X := M) i) :=
    fun i => ⟨inferInstance, inferInstance, inferInstance⟩
  exact
    { faithful := ⟨fun {G G'} α β hαβ => by
        have hG := G.property.2.2
        refine InducedCategory.hom_ext
          (PrTensorLemmas.natTrans_ext_of_app_familySingle fun i p => ?_)
        let Gi : (cocontinuousLinear k P L).FullSubcategory :=
          ⟨PrTensorLemmas.familySingle i ⋙ G.obj, (hsP i).comp k G.property⟩
        let Gi' : (cocontinuousLinear k P L).FullSubcategory :=
          ⟨PrTensorLemmas.familySingle i ⋙ G'.obj, (hsP i).comp k G'.property⟩
        let αi : Gi ⟶ Gi' :=
          ObjectProperty.homMk (Functor.whiskerLeft (PrTensorLemmas.familySingle i) α.hom)
        let βi : Gi ⟶ Gi' :=
          ObjectProperty.homMk (Functor.whiskerLeft (PrTensorLemmas.familySingle i) β.hom)
        have hi : αi = βi := Φ₁.map_injective (InducedCategory.hom_ext (by
          ext m n
          change α.hom.app ((PrTensorLemmas.familySingle i).obj ((T.obj m).obj n)) =
            β.hom.app ((PrTensorLemmas.familySingle i).obj ((T.obj m).obj n))
          have h₁ := α.hom.naturality (((c i).hom.app m).app n)
          have h₂ := β.hom.naturality (((c i).hom.app m).app n)
          have h₃ : α.hom.app (((PrTensorLemmas.familyBifunctor I T).obj
                ((PrTensorLemmas.familySingle i).obj m)).obj n) =
              β.hom.app (((PrTensorLemmas.familyBifunctor I T).obj
                ((PrTensorLemmas.familySingle i).obj m)).obj n) :=
            congrArg (fun τ => (NatTrans.app (NatTrans.app τ.hom
              ((PrTensorLemmas.familySingle i).obj m)) n)) hαβ
          rw [← cancel_mono (G'.obj.map (((c i).hom.app m).app n))]
          exact (h₁.symm.trans (congrArg
            (fun t => G.obj.map (((c i).hom.app m).app n) ≫ t) h₃)).trans h₂))
        exact congrArg (fun τ => τ.hom.app p) hi⟩
      full := ⟨fun {G G'} θ => by
        have hG := G.property.2.2
        let θ' : PrTensorLemmas.familyBifunctor I T ⋙
              (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G.obj ⟶
            PrTensorLemmas.familyBifunctor I T ⋙
              (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G'.obj :=
          θ.hom
        let Gi : I → (cocontinuousLinear k P L).FullSubcategory := fun i =>
          ⟨PrTensorLemmas.familySingle i ⋙ G.obj, (hsP i).comp k G.property⟩
        let Gi' : I → (cocontinuousLinear k P L).FullSubcategory := fun i =>
          ⟨PrTensorLemmas.familySingle i ⋙ G'.obj, (hsP i).comp k G'.property⟩
        let θi : ∀ i, Φ₁.obj (Gi i) ⟶ Φ₁.obj (Gi' i) := fun i => ObjectProperty.homMk
          (Functor.whiskerRight (c i).hom
              ((Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G.obj) ≫
            Functor.whiskerLeft (PrTensorLemmas.familySingle i) θ' ≫
            Functor.whiskerRight (c i).inv
              ((Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G'.obj))
        let βi : ∀ i, Gi i ⟶ Gi' i := fun i => Φ₁.preimage (θi i)
        have hβ : ∀ (i : I) (m : M) (n : N), (βi i).hom.app ((T.obj m).obj n) =
            G.obj.map (((c i).hom.app m).app n) ≫
              (θ'.app ((PrTensorLemmas.familySingle i).obj m)).app n ≫
                G'.obj.map (((c i).inv.app m).app n) := fun i m n =>
          congrArg (fun τ => (NatTrans.app (NatTrans.app τ.hom m) n)) (Φ₁.map_preimage (θi i))
        obtain ⟨α, hα⟩ := PrTensorLemmas.exists_natTrans_app_familySingle G.obj G'.obj
          fun i => (βi i).hom
        refine ⟨ObjectProperty.homMk α, InducedCategory.hom_ext ?_⟩
        have hH : PreservesColimitsOfShape (Discrete I) (PrTensorLemmas.familyBifunctor I T ⋙
            (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G.obj) :=
          preservesColimitsOfShape_of_evaluation _ _ fun n =>
            (inferInstance : PreservesColimitsOfShape (Discrete I)
              ((PrTensorLemmas.familyBifunctor I T).flip.obj n ⋙ G.obj))
        refine PrTensorLemmas.natTrans_ext_of_app_familySingle
          (G := PrTensorLemmas.familyBifunctor I T ⋙
            (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G.obj) (β := θ') fun i m => ?_
        ext n
        change α.app (((PrTensorLemmas.familyBifunctor I T).obj
            ((PrTensorLemmas.familySingle i).obj m)).obj n) =
          (θ'.app ((PrTensorLemmas.familySingle i).obj m)).app n
        have h₁ : G.obj.map (((c i).hom.app m).app n) ≫
            α.app (((PrTensorLemmas.familyBifunctor I T).obj
              ((PrTensorLemmas.familySingle i).obj m)).obj n) =
            α.app ((PrTensorLemmas.familySingle i).obj ((T.obj m).obj n)) ≫
              G'.obj.map (((c i).hom.app m).app n) :=
          α.naturality (((c i).hom.app m).app n)
        have hc : G'.obj.map (((c i).inv.app m).app n) ≫
            G'.obj.map (((c i).hom.app m).app n) = 𝟙 _ := by
          rw [← G'.obj.map_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, Iso.inv_hom_id]
          exact G'.obj.map_id _
        refine (cancel_epi (G.obj.map (((c i).hom.app m).app n))).1 (h₁.trans ?_)
        rw [(hα i _).trans (hβ i m n), Category.assoc, Category.assoc, hc]
        exact congrArg (fun t => G.obj.map (((c i).hom.app m).app n) ≫ t) (Category.comp_id _)⟩
      essSurj := ⟨fun F => by
        have hF₃ : ∀ n, PreservesColimitsOfSize.{u, u} (F.obj.flip.obj n) := fun n =>
          (F.property.2 n).2.2
        let Fi : I → (cocontinuousBilinear k M N L).FullSubcategory := fun i =>
          ⟨PrTensorLemmas.familySingle i ⋙ F.obj,
            ⟨fun m => F.property.1 _, fun n => (hsM i).comp k (F.property.2 n)⟩⟩
        let Gi : I → (cocontinuousLinear k P L).FullSubcategory := fun i =>
          Φ₁.objPreimage (Fi i)
        have φ : ∀ i, T ⋙ (Functor.whiskeringRight N P L).obj (Gi i).obj ≅
            PrTensorLemmas.familySingle i ⋙ F.obj :=
          fun i => (cocontinuousBilinear k M N L).ι.mapIso (Φ₁.objObjPreimageIso (Fi i))
        have hG₁ : ∀ i, ((Gi i).obj).Additive := fun i => (Gi i).property.1
        have hG₂ : ∀ i, ((Gi i).obj).Linear k := fun i => (Gi i).property.2.1
        have hG₃ : ∀ i, PreservesColimitsOfSize.{u, u} (Gi i).obj := fun i => (Gi i).property.2.2
        let G : (Discrete I ⥤ P) ⥤ L := PrTensorLemmas.familyDesc fun i => (Gi i).obj
        have hGprop : IsCocontinuousLinear k G := ⟨inferInstance, inferInstance,
          ⟨fun {J} _ => inferInstance⟩⟩
        have hG := hGprop.2.2
        have e : ∀ i, PrTensorLemmas.familySingle i ⋙ G ≅ (Gi i).obj := fun i =>
          Classical.choice (PrTensorLemmas.nonempty_familySingle_comp_familyDesc_iso _ i)
        have hH : PreservesColimitsOfShape (Discrete I) (PrTensorLemmas.familyBifunctor I T ⋙
            (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G) :=
          preservesColimitsOfShape_of_evaluation _ _ fun n =>
            (inferInstance : PreservesColimitsOfShape (Discrete I)
              ((PrTensorLemmas.familyBifunctor I T).flip.obj n ⋙ G))
        have hF' : PreservesColimitsOfShape (Discrete I) F.obj :=
          preservesColimitsOfShape_of_evaluation F.obj _ fun n =>
            (inferInstance : PreservesColimitsOfShape (Discrete I) (F.obj.flip.obj n))
        have ei : ∀ i, PrTensorLemmas.familySingle i ⋙ PrTensorLemmas.familyBifunctor I T ⋙
            (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G ≅
            PrTensorLemmas.familySingle i ⋙ F.obj := fun i =>
          have e₁ : PrTensorLemmas.familySingle i ⋙ PrTensorLemmas.familyBifunctor I T ⋙
              (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G ≅
              T ⋙ (Functor.whiskeringRight N P L).obj (PrTensorLemmas.familySingle i ⋙ G) :=
            Functor.isoWhiskerRight (c i).symm
              ((Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G)
          e₁ ≪≫ Functor.isoWhiskerLeft T ((Functor.whiskeringRight N P L).mapIso (e i)) ≪≫ φ i
        obtain ⟨iso⟩ := PrTensorLemmas.nonempty_iso_of_familySingle_iso
          (PrTensorLemmas.familyBifunctor I T ⋙
            (Functor.whiskeringRight N (Discrete I ⥤ P) L).obj G) F.obj ei
        exact ⟨⟨G, hGprop⟩, ⟨ObjectProperty.isoMk _ iso⟩⟩⟩ }

/-- The Deligne–Kelly product commutes with families in the second variable: if `T` exhibits
`P` as a Deligne–Kelly product of `M` and `N`, then the functor that sends an object `m` of
`M` and a family `(B j)` of objects of `N` to the family `(T (m, B j))` exhibits the
category of families in `P` as a Deligne–Kelly product of `M` and of the category of
families in `N`. -/
theorem IsDeligneKellyProduct.family_right {T : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k T)
    (J : Type u) [HasColimitsOfSize.{u, u} N] [HasPullbacks P] :
    IsDeligneKellyProduct k (T ⋙ Functor.whiskeringRight (Discrete J) N P) :=
  (h.flip.family k J).flip

end Family

section FamilyVect

variable (k : Type u) [Field k]

/-- For small index types `I` and `J`, the functor that sends a family `(V i)` and a family
`(W j)` of vector spaces to the family `(V i ⊗ W j)` exhibits the category of families
indexed by `I` and `J` as the Deligne–Kelly product of the category of families indexed by
`I` and the category of families indexed by `J`. -/
theorem isDeligneKellyProduct_family_tensor_moduleCat (I J : Type u) :
    IsDeligneKellyProduct k
      ((curriedTensor (ModuleCat.{u} k) ⋙
          Functor.whiskeringRight (Discrete J) (ModuleCat.{u} k) (ModuleCat.{u} k)).flip ⋙
        Functor.whiskeringRight (Discrete I) (ModuleCat.{u} k)
          (Discrete J ⥤ ModuleCat.{u} k)).flip :=
  ((isDeligneKellyProduct_curriedTensor_moduleCat k).family_right k J).family k I

/-- A Deligne–Kelly product neither factor of which is the unit: for index types `I` and `J`
with two distinct elements each, there is a functor of two variables with values
`(V i ⊗ W j)` on families `(V i)` and `(W j)` of vector spaces that exhibits the families
indexed by `I` and `J` as the Deligne–Kelly product of the families indexed by `I` and the
families indexed by `J`, and neither of these two categories is equivalent to the category
of vector spaces. -/
theorem exists_isDeligneKellyProduct_family_moduleCat {I J : Type u} {i i' : I} {j j' : J}
    (hi : i ≠ i') (hj : j ≠ j') :
    ∃ T : (Discrete I ⥤ ModuleCat.{u} k) ⥤ (Discrete J ⥤ ModuleCat.{u} k) ⥤
        Discrete I ⥤ Discrete J ⥤ ModuleCat.{u} k,
      IsDeligneKellyProduct k T ∧
        (∀ A B a b, (((T.obj A).obj B).obj a).obj b = A.obj a ⊗ B.obj b) ∧
        IsEmpty ((Discrete I ⥤ ModuleCat.{u} k) ≌ ModuleCat.{u} k) ∧
        IsEmpty ((Discrete J ⥤ ModuleCat.{u} k) ≌ ModuleCat.{u} k) :=
  ⟨_, isDeligneKellyProduct_family_tensor_moduleCat k I J, fun _ _ _ _ => rfl,
    PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat k hi,
    PrTensorLemmas.isEmpty_equivalence_discrete_functor_moduleCat k hj⟩

end FamilyVect

end PrTensor
