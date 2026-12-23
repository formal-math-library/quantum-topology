/-
Tests for balanced functors of bimodule categories.
-/
import Canon.Lemmas.Links3.TensorCat.PointedBalanced
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Published3.TensorCat.BimoduleBalancedFunctor
import Canon.TensorCat.BimoduleBalancedAction
import Canon.TensorCat.TC.Composite

/-!
# Tests for balanced functors of bimodule categories

* They are the balanced functors with a bimodule structure (`exists_equiv`).
* The composite of two finite bimodule categories is a universal balanced functor of bimodule
  categories (`exists_composite_iff`), and every other one is the universal one followed by a
  bimodule functor (`exists_bimoduleFunctor`).
* The two action functors of a bimodule category are examples (`exists_leftAction`,
  `exists_rightAction`).
* In the pointed category of a group the tensor product followed by the inversion of the labels is
  balanced, and it is a balanced functor of bimodule categories only if every element of the group
  is its own inverse (`mul_self_eq_one_of_inverseTensor`).  The isomorphisms for the outer actions
  are not arbitrary coherent ones (`not_exists_ratio`). -/

namespace Published3.BimoduleBalancedFunctorSanity

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Composite

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- A balanced functor presents the composite of two finite bimodule categories exactly when it is
universal and underlies a balanced functor of bimodule categories. -/
theorem exists_composite_iff
    (G : BalancedFunctor k B.carrier M.carrier N.carrier P.carrier) :
    (∃ c : FinBimodCat.Composite M N P, c.functor = G) ↔
      IsRelativeDeligneProduct k G ∧
        ∃ F : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier
          P.carrier, F.toBalancedFunctor = G := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.isRelativeDeligneProduct,
      ⟨c.functor, c.leftLinear, c.rightLinear, c.isBimoduleBalanced⟩, rfl⟩
  · rintro ⟨h, F, rfl⟩
    exact ⟨⟨F.toBalancedFunctor, h, F.leftLinear, F.rightLinear, F.isBimoduleBalanced⟩, rfl⟩

/-- The universal property: a balanced functor of bimodule categories is the universal one followed
by a bimodule functor `H`, up to isomorphisms `H (m ⊠ n) ≅ F (m, n)` that are natural and take the
balancing and the isomorphisms for the outer actions to those of `F`. -/
theorem exists_bimoduleFunctor (c : FinBimodCat.Composite M N P)
    (F : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier
      P'.carrier) :
    ∃ (H : P ⟶ P') (e : ∀ (m : M.carrier) (n : N.carrier),
        H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅ (F.functor.obj m).obj n),
      PrTensorLemmas.IsBalancedComparison c.functor F.toBalancedFunctor H.toFunctor e ∧
        (∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
          H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
              δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫ a ⊴ₗ (e m n).hom =
            (e (a ⊙ₗ m) n).hom ≫ δₗ (F.functor.flip.obj n) a m) ∧
        ∀ (m : M.carrier) (n : N.carrier) (x : C.carrier),
          H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
              δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫ (e m n).hom ⊵ᵣ x =
            (e m (n ⊙ᵣ x)).hom ≫ δᵣ (F.functor.obj m) n x :=
  c.isRelativeDeligneProduct.exists_bimoduleFunctor_isBalancedComparison
    P'.isFiniteAbelian.abelian c.isBimoduleBalanced F.isBimoduleBalanced P.leftAction_bilinear.1
    P.rightAction_bilinear.1 P'.leftAction_bilinear.1 P'.rightAction_bilinear.1

end Composite

/-- A balanced functor of bimodule categories is a balanced functor with a bimodule structure. -/
theorem exists_equiv (k : Type w) [Field k] (A B C : Type u) [Category.{v} A]
    [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B] [Category.{v} C]
    [MonoidalCategory C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] (N : Type u)
    [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
    [MonoidalRightAction C N] [BimoduleCategory B C N] (P : Type u) [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalLeftAction A P] [MonoidalRightAction C P]
    [BimoduleCategory A C P] :
    ∃ e : BimoduleBalancedFunctor k A B C M N P ≃
        Σ F : BalancedFunctor k B M N P, F.BimoduleStructure A C,
      ∀ F, e F = ⟨F.toBalancedFunctor, (F.leftLinear, F.rightLinear), F.isBimoduleBalanced⟩ :=
  ⟨{ toFun := fun F => ⟨F.toBalancedFunctor, (F.leftLinear, F.rightLinear), F.isBimoduleBalanced⟩
     invFun := fun x => ⟨x.1, x.2.1.1, x.2.1.2, x.2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

section Action

variable (k : Type w) [Field k] (A B : Type u) [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] (M : Type u) [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

/-- The left action `A × M → M` is a balanced functor of bimodule categories. -/
theorem exists_leftAction [Preadditive A] [Linear k A]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M)) :
    ∃ F : BimoduleBalancedFunctor k A A B A M M,
      F.toBalancedFunctor = BalancedFunctor.ofLeftAction k A M h :=
  ⟨⟨BalancedFunctor.ofLeftAction k A M h, BalancedFunctor.ofLeftAction.leftLinear k A M h,
    BalancedFunctor.ofLeftAction.rightLinear k A B M h,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction k A B M h⟩, rfl⟩

/-- The right action `M × B → M` is a balanced functor of bimodule categories. -/
theorem exists_rightAction [Preadditive B] [Linear k B]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M)) :
    ∃ F : BimoduleBalancedFunctor k A B B M B M,
      F.toBalancedFunctor = BalancedFunctor.ofRightAction k B M h :=
  ⟨⟨BalancedFunctor.ofRightAction k B M h, BalancedFunctor.ofRightAction.leftLinear k A B M h,
    BalancedFunctor.ofRightAction.rightLinear k B M h,
    BalancedFunctor.isBimoduleBalanced_ofRightAction k A B M h⟩, rfl⟩

end Action

section Pointed

open PointedBalanced

/-- In the pointed category of a group `G` the tensor product followed by the inversion of the
labels is a balanced functor.  It commutes with the left actions only if `g * g = 1` for all `g`. -/
theorem mul_self_eq_one_of_inverseTensor (k : Type w) [Field k] (G : Type u) [Group G]
    (F : BimoduleBalancedFunctor k (PointedSkel k G) (PointedSkel k G) (PointedSkel k G)
      (PointedSkel k G) (PointedSkel k G) (PointedSkel k G))
    (hF : F.toBalancedFunctor = inverseTensor k G) (g : G) : g * g = 1 := by
  have h := PointedSkel.as_eq_of_iso
    (Functor.LeftLinear.μₗIso (F.functor.flip.obj ⟨1⟩) (⟨g⟩ : PointedSkel k G) ⟨1⟩)
  have h' : g * (((F.functor.obj ⟨1⟩).obj ⟨1⟩).as) = ((F.functor.obj ⟨g * 1⟩).obj ⟨1⟩).as := h
  rw [hF, inverseTensor_obj_obj_as, inverseTensor_obj_obj_as] at h'
  simpa [mul_eq_one_iff_eq_inv] using h'

/-- On the pointed category of the group `{1, -1}` over `ℚ` the tensor product, with the associators
as balancing, is not a balanced functor of bimodule categories by isomorphisms
`(a ⊗ m) ⊗ n ≅ a ⊗ (m ⊗ n)` of scalar `f (a m) / f m` for `f 1 = 1`, `f (-1) = 2`, coherent as these
are. -/
theorem not_exists_ratio :
    ¬ ∃ F : BimoduleBalancedFunctor ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ),
      F.toBalancedFunctor = tensor ℚ ℤˣ ∧ ∀ a m n : PointedSkel ℚ ℤˣ,
        (δₗ (F.functor.flip.obj n) a m).1 =
          (if a.as * m.as = 1 then 1 else 2) / (if m.as = 1 then 1 else 2) := by
  rintro ⟨F, hF, hl⟩
  let s : PointedSkel ℚ ℤˣ := ⟨-1⟩
  let u : PointedSkel ℚ ℤˣ := ⟨1⟩
  have hb : ∀ x y z : PointedSkel ℚ ℤˣ, (F.balancing x y z).hom.1 = 1 := by
    rw [hF]
    exact fun _ _ _ => rfl
  have hm : ∀ {x y : PointedSkel ℚ ℤˣ} (g : x ⟶ y) (z : PointedSkel ℚ ℤˣ),
      ((F.functor.map g).app z).1 = g.1 := by
    rw [hF]
    exact fun _ _ => rfl
  have h := congrArg Subtype.val (F.isBimoduleBalanced.2.2.2.1 s u s u)
  simp only [PointedSkel.comp_val, hb, hm, hl, PointedSkel.leftActionHomRight_val,
    PointedSkel.middleAssocIso_hom_val] at h
  norm_num [s, u] at h

end Pointed

end Published3.BimoduleBalancedFunctorSanity
