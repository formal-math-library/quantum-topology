/-
Tests for the composition of balanced functors with right exact linear functors.
-/
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.Vec
import Canon.Published3.TensorCat.BalancedComposition
import Canon.TensorCat.RelativeDeligneTensorProduct

namespace Published3.BalancedCompositionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The value of the composite at a pair of objects. -/
theorem obj_obj_functor_obj_obj (B : BalancedFunctor k C M N P)
    (G : (rightExactLinear k P L).FullSubcategory) (m : M) (n : N) :
    ((((balancedComposition k C M N P L).obj B).obj G).functor.obj m).obj n =
      G.obj.obj ((B.functor.obj m).obj n) :=
  rfl

/-- The composite on a pair of morphisms. -/
theorem obj_obj_functor_map (B : BalancedFunctor k C M N P)
    (G : (rightExactLinear k P L).FullSubcategory) {m m' : M} (f : m ⟶ m') {n n' : N}
    (g : n ⟶ n') :
    ((((balancedComposition k C M N P L).obj B).obj G).functor.map f).app n ≫
        ((((balancedComposition k C M N P L).obj B).obj G).functor.obj m').map g =
      G.obj.map ((B.functor.map f).app n ≫ (B.functor.obj m').map g) :=
  (G.obj.map_comp _ _).symm

/-- The balancing of the composite is the image of the balancing. -/
theorem obj_obj_balancing_hom (B : BalancedFunctor k C M N P)
    (G : (rightExactLinear k P L).FullSubcategory) (m : M) (c : C) (n : N) :
    ((((balancedComposition k C M N P L).obj B).obj G).balancing m c n).hom =
      G.obj.map (B.balancing m c n).hom :=
  rfl

/-- A transformation of balanced functors is composed with `G` by applying `G`. -/
theorem map_app_natTrans_app_app {B B' : BalancedFunctor k C M N P} (β : B ⟶ B')
    (G : (rightExactLinear k P L).FullSubcategory) (m : M) (n : N) :
    ((((balancedComposition k C M N P L).map β).app G).natTrans.app m).app n =
      G.obj.map ((β.natTrans.app m).app n) :=
  rfl

/-- A transformation of right exact functors is composed with `B` by taking its components at the
values of `B`. -/
theorem obj_map_natTrans_app_app (B : BalancedFunctor k C M N P)
    {G G' : (rightExactLinear k P L).FullSubcategory} (θ : G ⟶ G') (m : M) (n : N) :
    ((((balancedComposition k C M N P L).obj B).map θ).natTrans.app m).app n =
      θ.hom.app ((B.functor.obj m).obj n) :=
  rfl

/-- Composition with the identity functor is the identity, up to an isomorphism with identity
components. -/
theorem exists_iso_comp_id (B : BalancedFunctor k C M N P) :
    ∃ e : ((balancedComposition k C M N P P).obj B).obj ⟨𝟭 P, isRightExactLinear_id⟩ ≅ B,
      ∀ (m : M) (n : N), (e.hom.natTrans.app m).app n = 𝟙 ((B.functor.obj m).obj n) :=
  ⟨BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      change (B.balancing m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (B.balancing m c n).hom
      simp, fun _ _ => rfl⟩

/-- Composition is associative, up to an isomorphism with identity components. -/
theorem exists_iso_comp_comp {L' : Type u} [Category.{v} L'] [Preadditive L'] [Linear k L']
    (B : BalancedFunctor k C M N P) (G : (rightExactLinear k P L).FullSubcategory)
    (H : (rightExactLinear k L L').FullSubcategory) :
    ∃ e : ((balancedComposition k C M N L L').obj
          (((balancedComposition k C M N P L).obj B).obj G)).obj H ≅
        ((balancedComposition k C M N P L').obj B).obj
          ⟨G.obj ⋙ H.obj, G.property.comp H.property⟩,
      ∀ (m : M) (n : N),
        (e.hom.natTrans.app m).app n = 𝟙 (H.obj.obj (G.obj.obj ((B.functor.obj m).obj n))) :=
  ⟨BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      change H.obj.map (G.obj.map (B.balancing m c n).hom) ≫ 𝟙 _ =
        𝟙 _ ≫ H.obj.map (G.obj.map (B.balancing m c n).hom)
      simp, fun _ _ => rfl⟩

/-- A balanced functor into an abelian category is a relative Deligne tensor product exactly when
composition with it is an equivalence for every linear abelian target. -/
theorem isRelativeDeligneTensorProduct_iff {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (B : BalancedFunctor k C M N P) :
    IsRelativeDeligneTensorProduct k B ↔
      ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L],
        ((balancedComposition k C M N P L).obj B).IsEquivalence :=
  ⟨fun h => h.2, fun h => ⟨⟨inferInstance, rfl⟩, h⟩⟩

/-- Composition with a balanced functor all of whose values are zero is not an equivalence onto the
balanced functors with values in `P`, unless all objects of `P` are zero. -/
theorem not_isEquivalence_of_isZero (B : BalancedFunctor k C M N P)
    (hB : ∀ (m : M) (n : N), IsZero ((B.functor.obj m).obj n)) {p : P} (hp : ¬ IsZero p) :
    ¬ ((balancedComposition k C M N P P).obj B).IsEquivalence := by
  intro h
  let G : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let z : 𝟭 P ⟶ 𝟭 P := { app := fun _ => 0 }
  have e : ((balancedComposition k C M N P P).obj B).map (𝟙 G) =
      ((balancedComposition k C M N P P).obj B).map (ObjectProperty.homMk z : G ⟶ G) := by
    apply BalancedFunctor.Hom.ext
    ext m n
    exact (hB m n).eq_of_src _ _
  have e' := ((balancedComposition k C M N P P).obj B).map_injective e
  refine hp ((IsZero.iff_id_eq_zero p).2 ?_)
  exact congrArg (fun t => t.hom.app p) e'

end

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The unit law: composition with the action `C × N → N`, a balanced functor, is an equivalence
from the right exact linear functors on `N` to the balanced functors on `C × N`. -/
theorem isEquivalence_ofLeftAction
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    ((balancedComposition k C C N N L).obj
      (BalancedFunctor.ofLeftAction k C N h)).IsEquivalence :=
  BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence h

end

/-- For the tensor product of finite-dimensional vector spaces composition is an equivalence: the
balanced functors on pairs of vector spaces are the right exact linear functors of their tensor
product. -/
theorem exists_isEquivalence_tensor_vect (k : Type w) [Field k] :
    ∃ (B : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
        (FGModuleCat.{w} k)) (_ : B.functor ≅ curriedTensor (FGModuleCat.{w} k)),
      ∀ (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L],
        ((balancedComposition k _ _ _ _ L).obj B).IsEquivalence :=
  ⟨BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (isRightExactBilinear_curriedTensor_of_rigid k _ fgModuleCat_nonempty_rigidCategory),
    Iso.refl _, fun _ _ _ _ => isEquivalence_ofLeftAction _⟩

end Published3.BalancedCompositionSanity
