/-
Tests for the multiplication opposite of a central algebra.
-/
import Canon.Lemmas.Links5.OppositeTwist
import Canon.Lemmas.Links5.RegularOpposite
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.PrTensor.CentralTensorLinear
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Published5.CentralOpposite
import Canon.PrTensor.RegularAlgebra

/-!
# Tests for the multiplication opposite of a central algebra

* The equivalence `(z, β) ↦ (z, β⁻¹)` between the Drinfeld centres and its two tensor comparisons.
* The two opposites: the tensor category, the objects, the half-braidings and the tensor
  comparisons, in terms of the half-braidings and in terms of the braidings of `A` and `B`.
* The opposite of the opposite is the central algebra.
* The right action of `A` on the opposite of an `A`–`B`-central algebra is its left action on the
  central algebra, and the left action of `B` is its right action, with the associativity
  constraints changed by the braidings.
* The two opposites agree for symmetric braidings. For the representations of the Klein four-group
  with the twisted braiding the opposites of the regular central algebra have different tensor
  comparisons.
* The opposite of the identity 1-morphism of a braided tensor category is again an identity
  1-morphism exactly when the category has a twist.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor BraidedCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

section Centre

variable (C : TensCat k)

/-- The equivalence between the Drinfeld centres keeps the underlying object. -/
theorem centerMulOpposite_functor_obj_fst (z : Center C.carrier) :
    ((centerMulOpposite C).functor.obj z).1 = C.toMulOpposite.obj z.1 :=
  rfl

/-- The half-braiding of the image of `z` moves it from the left of `x` to the right, in the
tensor product of `C^mop`, by the inverse of the half-braiding of `z`. -/
theorem centerMulOpposite_functor_obj_β_hom (z : Center C.carrier) (x : C.carrier) :
    (((centerMulOpposite C).functor.obj z).2.β (C.toMulOpposite.obj x)).hom =
      C.toMulOpposite.map (z.2.β x).inv :=
  rfl

/-- The inverse of the equivalence is the equivalence for the tensor category `C^mop`. -/
theorem centerMulOpposite_inverse :
    (centerMulOpposite C).inverse = (centerMulOpposite C.mulOpposite).functor :=
  rfl

/-- The tensor comparison formed with the braiding moves `w` from the left of `z` to the right by
the half-braiding of `w`. -/
theorem centerMulOppositeBraided_μ_f (z w : Center C.carrier) :
    ((centerMulOppositeBraided C).μ z w).f = C.toMulOpposite.map (w.2.β z.1).hom :=
  rfl

/-- The tensor comparison formed with the inverse braiding moves `z` from the right of `w` to the
left by the inverse of the half-braiding of `z`. -/
theorem centerMulOppositeInvBraided_μ_f (z w : Center C.carrier) :
    ((centerMulOppositeInvBraided C).μ z w).f = C.toMulOpposite.map (z.2.β w.1).inv :=
  (Iso.hom_comp_eq_id (z.2.β w.1)).1 (congrArg (fun g => g.f) (Center.braiding z w).hom_inv_id)

end Centre

section Opposite

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {A B : BrTensCat k} (C : CentralAlg A B)

/-- The tensor category of the opposite is the multiplication opposite. -/
theorem mulOppositeAlg_toTensCat :
    (mulOppositeAlg C).toTensCat = C.toTensCat.mulOpposite ∧
      (mulOppositeInvAlg C).toTensCat = C.toTensCat.mulOpposite :=
  ⟨rfl, rfl⟩

/-- The central functor of the opposite sends `(b, a)` to `F (a ⊠ b)`. -/
theorem mulOppositeAlg_functor_obj_fst (a : A.carrier) (b : B.carrier) :
    ((mulOppositeAlg C).functor.obj (b, a)).1 = (C.functor.obj (a, b)).1 :=
  rfl

/-- In the opposite `F (a ⊠ b)` moves across `x` by the inverse of its half-braiding. -/
theorem mulOppositeAlg_functor_obj_β_hom (a : A.carrier) (b : B.carrier) (x : C.carrier) :
    (((mulOppositeAlg C).functor.obj (b, a)).2.β x).hom = ((C.functor.obj (a, b)).2.β x).inv :=
  rfl

/-- The two opposites have the same central functor. -/
theorem mulOppositeInvAlg_functor : (mulOppositeInvAlg C).functor = (mulOppositeAlg C).functor :=
  rfl

/-- The tensor comparison of the opposite, as a morphism of `C`: the half-braiding of
`F (a' ⊠ b')`, followed by the tensor comparison of the central functor `F` of `C`. -/
theorem mulOppositeAlg_μ_f (a a' : A.carrier) (b b' : B.carrier) :
    (μ (mulOppositeAlg C).functor (b, a) (b', a')).f =
      ((C.functor.obj (a', b')).2.β (C.functor.obj (a, b)).1).hom ≫
        (μ C.functor (a, b) (a', b')).f := by
  let _ := (centerMulOppositeBraided C.toTensCat).toMonoidal
  exact congrArg (fun g => g.f) (Published5Lemmas.μ_swap_comp (A := A.carrier) (B := B.carrier)
    C.functor (centerMulOpposite C.toTensCat).functor (b, a) (b', a'))

/-- The tensor comparison of the opposite formed with the inverse braiding. -/
theorem mulOppositeInvAlg_μ_f (a a' : A.carrier) (b b' : B.carrier) :
    (μ (mulOppositeInvAlg C).functor (b, a) (b', a')).f =
      ((C.functor.obj (a, b)).2.β (C.functor.obj (a', b')).1).inv ≫
        (μ C.functor (a, b) (a', b')).f := by
  let _ := (centerMulOppositeInvBraided C.toTensCat).toMonoidal
  refine (congrArg (fun g => g.f) (Published5Lemmas.μ_swap_comp (A := A.carrier)
    (B := B.carrier) C.functor (centerMulOpposite C.toTensCat).functor (b, a) (b', a'))).trans ?_
  exact congrArg (· ≫ (μ C.functor (a, b) (a', b')).f)
    (centerMulOppositeInvBraided_μ_f C.toTensCat _ _)

/-- The unit comparison of the opposite is that of `C`. -/
theorem mulOppositeAlg_ε_f : (ε (mulOppositeAlg C).functor).f = (ε C.functor).f := by
  let _ := (centerMulOppositeBraided C.toTensCat).toMonoidal
  exact (congrArg (fun g => g.f) (Published5Lemmas.ε_swap_comp (A := A.carrier) (B := B.carrier)
    C.functor (centerMulOpposite C.toTensCat).functor)).trans (Category.id_comp _)

/-- The unit comparison of the opposite formed with the inverse braiding is that of `C`. -/
theorem mulOppositeInvAlg_ε_f : (ε (mulOppositeInvAlg C).functor).f = (ε C.functor).f := by
  let _ := (centerMulOppositeInvBraided C.toTensCat).toMonoidal
  exact (congrArg (fun g => g.f) (Published5Lemmas.ε_swap_comp (A := A.carrier) (B := B.carrier)
    C.functor (centerMulOpposite C.toTensCat).functor)).trans (Category.id_comp _)

/-- The tensor comparison of the opposite is also the tensor comparison of `F` in the other order,
followed by the braiding of `A ⊠ B^bop`: the braiding of `A` and the inverse braiding of `B`. -/
theorem mulOppositeAlg_μ_f_eq_comp_braiding (a a' : A.carrier) (b b' : B.carrier) :
    (μ (mulOppositeAlg C).functor (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b)).f ≫
        (C.functor.map (Prod.mkHom (β_ a' a).hom (β_ b b').inv)).f :=
  (mulOppositeAlg_μ_f C a a' b b').trans
    (congrArg (fun g => g.f) (C.isProdBraided a' a b' b)).symm

/-- For the opposite formed with the inverse braiding it is the inverse of the braiding of
`A ⊠ B^bop`: the inverse braiding of `A` and the braiding of `B`. -/
theorem mulOppositeInvAlg_μ_f_eq_comp_braiding (a a' : A.carrier) (b b' : B.carrier) :
    (μ (mulOppositeInvAlg C).functor (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b)).f ≫
        (C.functor.map (Prod.mkHom (β_ a a').inv (β_ b' b).hom)).f := by
  let e : (a, b) ⊗ (a', b') ≅ (a', b') ⊗ (a, b) :=
    (β_ a a').prod (@braiding B.carrier _ _ _ b' b).symm
  have h : μ C.functor (a, b) (a', b') ≫ C.functor.map e.hom =
      (β_ (C.functor.obj (a, b)) (C.functor.obj (a', b'))).hom ≫ μ C.functor (a', b') (a, b) :=
    C.isProdBraided a a' b b'
  have h : ((C.functor.obj (a, b)).2.β (C.functor.obj (a', b')).1).hom ≫
      (μ C.functor (a', b') (a, b)).f ≫ (C.functor.map e.inv).f = (μ C.functor (a, b) (a', b')).f :=
    congrArg (fun g => g.f) ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq (C.functor.mapIso e)).2 h.symm))
  rw [mulOppositeInvAlg_μ_f]
  exact (Iso.inv_comp_eq _).2 h.symm

/-- Two central algebras with the same functor and equal monoidal structures are equal. -/
theorem centralAlg_mk_eq {T : TensCat k} {F : A.carrier × B.bop.carrier ⥤ Center T.carrier}
    {m m' : F.Monoidal} (h : m = m') (h₁ h₂ h₁' h₂') :
    @CentralAlg.mk k _ A B T F m h₁ h₂ = @CentralAlg.mk k _ A B T F m' h₁' h₂' := by
  subst h
  rfl

/-- The opposite of the opposite is the central algebra. -/
theorem mulOppositeAlg_mulOppositeAlg : mulOppositeAlg (mulOppositeAlg C) = C := by
  refine centralAlg_mk_eq (Functor.Monoidal.toLaxMonoidal_injective _ ?_) _ _ _ _
  refine Functor.LaxMonoidal.ext (Center.ext _ _ ?_)
    (funext fun p => funext fun q => Center.ext _ _ ?_)
  · exact (mulOppositeAlg_ε_f (mulOppositeAlg C)).trans (mulOppositeAlg_ε_f C)
  refine (mulOppositeAlg_μ_f (mulOppositeAlg C) p.2 q.2 p.1 q.1).trans ?_
  refine (congrArg (_ ≫ ·) (mulOppositeAlg_μ_f C p.1 q.1 p.2 q.2)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- The same holds for the opposite formed with the inverse braiding. -/
theorem mulOppositeInvAlg_mulOppositeInvAlg : mulOppositeInvAlg (mulOppositeInvAlg C) = C := by
  refine centralAlg_mk_eq (Functor.Monoidal.toLaxMonoidal_injective _ ?_) _ _ _ _
  refine Functor.LaxMonoidal.ext (Center.ext _ _ ?_)
    (funext fun p => funext fun q => Center.ext _ _ ?_)
  · exact (mulOppositeInvAlg_ε_f (mulOppositeInvAlg C)).trans (mulOppositeInvAlg_ε_f C)
  refine (mulOppositeInvAlg_μ_f (mulOppositeInvAlg C) p.2 q.2 p.1 q.1).trans ?_
  refine (congrArg (_ ≫ ·) (mulOppositeInvAlg_μ_f C p.1 q.1 p.2 q.2)).trans ?_
  exact Iso.hom_inv_id_assoc _ _

/-- If the tensor comparison of an opposite is that of `F` in the other order followed by an
isomorphism, then its inverse is the inverse of the isomorphism followed by that of `F`. -/
theorem δ_induced_f {a a' : A.carrier} {b b' : B.carrier}
    (G : @Functor.Braided (Center C.carrier) _ _ (reverseBraiding (Center C.carrier))
      (Center C.toTensCat.mulOpposite.carrier) _ _ _ (centerMulOpposite C.toTensCat).functor)
    {e : (a', b') ⊗ (a, b) ≅ (a, b) ⊗ (a', b')}
    (h : (μ (mulOppositeAlg.induced C G).functor (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b)).f ≫ (C.functor.map e.hom).f) :
    (δ (mulOppositeAlg.induced C G).functor (b, a) (b', a')).f =
      (C.functor.map e.inv).f ≫ (δ C.functor (a', b') (a, b)).f := by
  have h₁ : (μ C.functor (a', b') (a, b) ≫ C.functor.map e.hom) ≫
      C.functor.map e.inv ≫ δ C.functor (a', b') (a, b) = 𝟙 _ := by simp
  have h₁ : (μ (mulOppositeAlg.induced C G).functor (b, a) (b', a')).f ≫
      (C.functor.map e.inv).f ≫ (δ C.functor (a', b') (a, b)).f = 𝟙 _ :=
    (congrArg (· ≫ _) h).trans (congrArg (fun g => g.f) h₁)
  have h₂ := congrArg (fun g => g.f)
    (Functor.Monoidal.δ_μ (mulOppositeAlg.induced C G).functor (b, a) (b', a'))
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact Category.id_comp _

/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_tensorUnit_tensorUnit (A : BrTensCat k) :
    (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).hom = 𝟙 _ ∧
      (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).inv = 𝟙 _ :=
  ⟨by simp [← unitors_equal], by simp [unitors_equal]⟩

/-- The inverse tensor comparison of the restriction of an opposite to `A`. -/
theorem δ_right_induced_f {a a' : A.carrier}
    (G : @Functor.Braided (Center C.carrier) _ _ (reverseBraiding (Center C.carrier))
      (Center C.toTensCat.mulOpposite.carrier) _ _ _ (centerMulOpposite C.toTensCat).functor)
    {e : a' ⊗ a ≅ a ⊗ a'} {e' : 𝟙_ B.carrier ⊗ 𝟙_ B.carrier ≅ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier}
    (he : e'.inv = 𝟙 _)
    (h : (μ (mulOppositeAlg.induced C G).functor (𝟙_ B.carrier, a) (𝟙_ B.carrier, a')).f =
      (μ C.functor (a', 𝟙_ B.carrier) (a, 𝟙_ B.carrier)).f ≫
        (C.functor.map (Prod.mkHom e.hom e'.hom)).f) :
    (δ (mulOppositeAlg.induced C G).right a a').f = (C.left.map e.inv ≫ δ C.left a' a).f := by
  have h₁ := δ_induced_f C G (e := e.prod e') h
  have h₂ : C.functor.map (Prod.mkHom (𝟙 (a ⊗ a')) (λ_ (𝟙_ B.carrier)).inv) ≫
      C.functor.map (Prod.mkHom e.inv e'.inv) =
      C.functor.map (Prod.mkHom e.inv (𝟙 (𝟙_ B.carrier))) ≫
        C.functor.map (Prod.mkHom (𝟙 (a' ⊗ a)) (λ_ (𝟙_ B.carrier)).inv) := by
    rw [he, ← C.functor.map_comp, ← C.functor.map_comp]
    exact congrArg C.functor.map (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have h₂ := congrArg (fun g => (g ≫ δ C.functor (a', 𝟙_ B.carrier) (a, 𝟙_ B.carrier)).f) h₂
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans (h₂.trans ?_))
  exact Category.assoc _ _ _

/-- The inverse tensor comparison of the restriction of an opposite to `B`. -/
theorem δ_left_induced_f {b b' : B.carrier}
    (G : @Functor.Braided (Center C.carrier) _ _ (reverseBraiding (Center C.carrier))
      (Center C.toTensCat.mulOpposite.carrier) _ _ _ (centerMulOpposite C.toTensCat).functor)
    {e : 𝟙_ A.carrier ⊗ 𝟙_ A.carrier ≅ 𝟙_ A.carrier ⊗ 𝟙_ A.carrier} (he : e.inv = 𝟙 _)
    {e' : b' ⊗ b ≅ b ⊗ b'}
    (h : (μ (mulOppositeAlg.induced C G).functor (b, 𝟙_ A.carrier) (b', 𝟙_ A.carrier)).f =
      (μ C.functor (𝟙_ A.carrier, b') (𝟙_ A.carrier, b)).f ≫
        (C.functor.map (Prod.mkHom e.hom e'.hom)).f) :
    (δ (mulOppositeAlg.induced C G).left b b').f = (C.right.map e'.inv ≫ δ C.right b' b).f := by
  have h₁ := δ_induced_f C G (e := e.prod e') h
  have h₂ : C.functor.map (Prod.mkHom (λ_ (𝟙_ A.carrier)).inv (𝟙 (b ⊗ b'))) ≫
      C.functor.map (Prod.mkHom e.inv e'.inv) =
      C.functor.map (Prod.mkHom (𝟙 (𝟙_ A.carrier)) e'.inv) ≫
        C.functor.map (Prod.mkHom (λ_ (𝟙_ A.carrier)).inv (𝟙 (b' ⊗ b))) := by
    rw [he, ← C.functor.map_comp, ← C.functor.map_comp]
    exact congrArg C.functor.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have h₂ := congrArg (fun g => (g ≫ δ C.functor (𝟙_ A.carrier, b') (𝟙_ A.carrier, b)).f) h₂
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans (h₂.trans ?_))
  exact Category.assoc _ _ _

/-- The right action of `A` on the opposite of `C` is `(x, a) ↦ a ⊙ x`, the left action on `C`
read from the other side. -/
theorem rightAction_mulOppositeAlg_actionObj (a : A.carrier) (x : C.carrier) :
    @MonoidalRightActionStruct.actionObj A.carrier (mulOppositeAlg C).carrier _ _ _ _ x a =
      a ⊙ₗ x :=
  rfl

/-- For the opposite formed with the inverse braiding, the right action of `A` is the canonical
right module structure of the left module `C`: its associativity constraint
`(a ⊗ a') ⊙ x ⟶ a' ⊙ (a ⊙ x)` is the braiding of `a` and `a'`, followed by the associativity
constraint of the left action. -/
theorem rightAction_mulOppositeInvAlg_actionAssocIso_hom (a a' : A.carrier) (x : C.carrier) :
    (@MonoidalRightAction.actionAssocIso A.carrier (mulOppositeInvAlg C).carrier _ _ _ _
        x a a').hom = ((β_ a a').hom ⊵ₗ x) ≫ (αₗ a' a x).hom := by
  refine (CentralAlg.rightAction_actionAssocIso_hom (mulOppositeInvAlg C) x a a').trans ?_
  rw [CentralAlg.leftAction_actionAssocIso_hom C x a' a]
  refine (congrArg (fun g => g ▷ x ≫ (α_ (C.left.obj a').1 (C.left.obj a).1 x).hom)
    (δ_right_induced_f C (centerMulOppositeInvBraided C.toTensCat) (e := (β_ a a').symm)
      (e' := β_ (𝟙_ B.carrier) (𝟙_ B.carrier)) (braiding_tensorUnit_tensorUnit B).2
      (mulOppositeInvAlg_μ_f_eq_comp_braiding C a a' _ _))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (comp_whiskerRight _ _ _)

/-- For the opposite formed with the braiding, the associativity constraint of the right action of
`A` is formed with the inverse of the braiding of `a'` and `a`. -/
theorem rightAction_mulOppositeAlg_actionAssocIso_hom (a a' : A.carrier) (x : C.carrier) :
    (@MonoidalRightAction.actionAssocIso A.carrier (mulOppositeAlg C).carrier _ _ _ _
        x a a').hom = ((β_ a' a).inv ⊵ₗ x) ≫ (αₗ a' a x).hom := by
  refine (CentralAlg.rightAction_actionAssocIso_hom (mulOppositeAlg C) x a a').trans ?_
  rw [CentralAlg.leftAction_actionAssocIso_hom C x a' a]
  refine (congrArg (fun g => g ▷ x ≫ (α_ (C.left.obj a').1 (C.left.obj a).1 x).hom)
    (δ_right_induced_f C (centerMulOppositeBraided C.toTensCat) (e := β_ a' a)
      (e' := (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).symm) (braiding_tensorUnit_tensorUnit B).1
      (mulOppositeAlg_μ_f_eq_comp_braiding C a a' _ _))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (comp_whiskerRight _ _ _)

/-- The left action of `B` on the opposite of `C` is `(b, x) ↦ x ⊙ b`, the right action on `C`
read from the other side. -/
theorem leftAction_mulOppositeAlg_actionObj (b : B.carrier) (x : C.carrier) :
    @MonoidalLeftActionStruct.actionObj B.carrier (mulOppositeAlg C).carrier _ _ _ _ b x =
      x ⊙ᵣ b :=
  rfl

/-- For the opposite formed with the braiding, the left action of `B` is the canonical left module
structure of the right module `C`: its associativity constraint
`x ⊙ (b ⊗ b') ⟶ (x ⊙ b') ⊙ b` is the braiding of `b` and `b'`, followed by the associativity
constraint of the right action. -/
theorem leftAction_mulOppositeAlg_actionAssocIso_hom (b b' : B.carrier) (x : C.carrier) :
    (@MonoidalLeftAction.actionAssocIso B.carrier (mulOppositeAlg C).carrier _ _ _ _
        b b' x).hom = (x ⊴ᵣ (β_ b b').hom) ≫ (αᵣ x b' b).hom := by
  refine (CentralAlg.leftAction_actionAssocIso_hom (mulOppositeAlg C) x b b').trans ?_
  rw [CentralAlg.rightAction_actionAssocIso_hom C x b' b]
  refine (congrArg (fun g => x ◁ g ≫ (α_ x (C.right.obj b').1 (C.right.obj b).1).inv)
    (δ_left_induced_f C (centerMulOppositeBraided C.toTensCat)
      (e := β_ (𝟙_ A.carrier) (𝟙_ A.carrier)) (braiding_tensorUnit_tensorUnit A).2
      (e' := (@braiding B.carrier _ _ _ b b').symm)
      (mulOppositeAlg_μ_f_eq_comp_braiding C _ _ b b'))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- For the opposite formed with the inverse braiding, the associativity constraint of the left
action of `B` is formed with the inverse of the braiding of `b'` and `b`. -/
theorem leftAction_mulOppositeInvAlg_actionAssocIso_hom (b b' : B.carrier) (x : C.carrier) :
    (@MonoidalLeftAction.actionAssocIso B.carrier (mulOppositeInvAlg C).carrier _ _ _ _
        b b' x).hom = (x ⊴ᵣ (β_ b' b).inv) ≫ (αᵣ x b' b).hom := by
  refine (CentralAlg.leftAction_actionAssocIso_hom (mulOppositeInvAlg C) x b b').trans ?_
  rw [CentralAlg.rightAction_actionAssocIso_hom C x b' b]
  refine (congrArg (fun g => x ◁ g ≫ (α_ x (C.right.obj b').1 (C.right.obj b).1).inv)
    (δ_left_induced_f C (centerMulOppositeInvBraided C.toTensCat)
      (e := (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).symm) (braiding_tensorUnit_tensorUnit A).1
      (e' := @braiding B.carrier _ _ _ b' b)
      (mulOppositeInvAlg_μ_f_eq_comp_braiding C _ _ b b'))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)

end Opposite

section Difference

variable {A B : BrTensCat k}

/-- For symmetric braidings the two opposites agree. -/
theorem mulOppositeInvAlg_eq_mulOppositeAlg (C : CentralAlg A B)
    (hA : ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y))
    (hB : ∀ x y : B.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) :
    mulOppositeInvAlg C = mulOppositeAlg C := by
  refine centralAlg_mk_eq (Functor.Monoidal.toLaxMonoidal_injective _ ?_) _ _ _ _
  refine Functor.LaxMonoidal.ext (Center.ext _ _ ?_)
    (funext fun p => funext fun q => Center.ext _ _ ?_)
  · exact (mulOppositeInvAlg_ε_f C).trans (mulOppositeAlg_ε_f C).symm
  have hA' : (@braiding A.carrier _ _ _ p.2 q.2).inv = (@braiding A.carrier _ _ _ q.2 p.2).hom :=
    ((Iso.comp_hom_eq_id _).1 (hA q.2 p.2)).symm
  have hB' : (β_ q.1 p.1).hom = (β_ p.1 q.1).inv := (Iso.comp_hom_eq_id _).1 (hB q.1 p.1)
  refine (mulOppositeInvAlg_μ_f_eq_comp_braiding C p.2 q.2 p.1 q.1).trans
    (Eq.trans ?_ (mulOppositeAlg_μ_f_eq_comp_braiding C p.2 q.2 p.1 q.1).symm)
  exact congrArg (fun g => (μ C.functor (q.2, q.1) (p.2, p.1)).f ≫ (C.functor.map g).f)
    (Prod.ext hA' hB')

/-- For the regular central algebra of a braided tensor category `A` the two opposites have the
same tensor comparison only if the braiding of `A` is symmetric. -/
theorem braiding_comp_braiding_of_μ_eq (A : BrTensCat k)
    (h : ∀ p q : A.carrier × A.carrier, (μ (mulOppositeAlg (CentralAlg.regular A)).functor p q).f =
      (μ (mulOppositeInvAlg (CentralAlg.regular A)).functor p q).f) (x y : A.carrier) :
    (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y) := by
  have h := (mulOppositeAlg_μ_f_eq_comp_braiding (CentralAlg.regular A) y x _ _).symm.trans
    ((h (𝟙_ A.carrier, y) (𝟙_ A.carrier, x)).trans
      (mulOppositeInvAlg_μ_f_eq_comp_braiding (CentralAlg.regular A) y x _ _))
  have h := Published5Lemmas.tensorHom_eq_of_regularFunctor_μ_comp_eq (C := A.carrier)
    (x, 𝟙_ A.carrier) (y, 𝟙_ A.carrier)
    (Prod.mkHom (β_ x y).hom (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).inv)
    (Prod.mkHom (β_ y x).inv (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).hom) h
  rw [(braiding_tensorUnit_tensorUnit A).1, (braiding_tensorUnit_tensorUnit A).2] at h
  have h : (β_ x y).hom = (β_ y x).inv := Published5Lemmas.eq_of_tensorHom_id_tensorUnit h
  rw [h, Iso.inv_hom_id]

/-- Over a field in which `2` is invertible there is a central algebra whose two opposites have
different tensor comparisons: the regular central algebra of the representations of the Klein
four-group with the twisted braiding. -/
theorem exists_μ_ne [NeZero (2 : k)] : ∃ (A : BrTensCat k) (p q : A.carrier × A.carrier),
    (μ (mulOppositeAlg (CentralAlg.regular A)).functor p q).f ≠
      (μ (mulOppositeInvAlg (CentralAlg.regular A)).functor p q).f := by
  by_contra! h
  exact PrTensorLemmas.kleinBraiding_not_symmetric k (braiding_comp_braiding_of_μ_eq
    (PrTensorLemmas.kleinBrTensCat k) (h (PrTensorLemmas.kleinBrTensCat k)) _ _)

end Difference

section Regular

/-- An equivalence of two central algebras `C` and `D` over the same pair: a monoidal equivalence
`G` of the tensor categories with a monoidal isomorphism `e` from the central functor of `C`,
followed by `G`, to that of `D`, under which the half-braidings of `C` become those of `D`. -/
structure IsCentralEquivalence {A B : BrTensCat k} {C D : CentralAlg A B}
    (G : C.carrier ⥤ D.carrier) [G.Monoidal]
    (e : (C.functor ⋙ Center.forget C.carrier) ⋙ G ≅ D.functor ⋙ Center.forget D.carrier) :
    Prop where
  isEquivalence : G.IsEquivalence
  isMonoidal : NatTrans.IsMonoidal e.hom
  halfBraiding : ∀ (p : A.carrier × B.bop.carrier) (x : C.carrier),
    e.hom.app p ▷ G.obj x ≫ ((D.functor.obj p).2.β (G.obj x)).hom =
      μ G (C.functor.obj p).1 x ≫ G.map ((C.functor.obj p).2.β x).hom ≫
        δ G x (C.functor.obj p).1 ≫ G.obj x ◁ e.hom.app p

/-- The identity functor of `A`, from the regular central algebra of `A` to its opposite. -/
def toOpposite (A : BrTensCat k) :
    (CentralAlg.regular A).carrier ⥤ (mulOppositeAlg (CentralAlg.regular A)).carrier :=
  A.toTensCat.toMulOpposite

/-- The identity functor of `A`, from the regular central algebra of `A` to its opposite formed with
the inverse braiding. -/
def toOppositeInv (A : BrTensCat k) :
    (CentralAlg.regular A).carrier ⥤ (mulOppositeInvAlg (CentralAlg.regular A)).carrier :=
  A.toTensCat.toMulOpposite

variable (A : BrTensCat k) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)

include hθ in
/-- For a braided tensor category `A` with a twist `θ` the opposite of its identity 1-morphism is an
identity 1-morphism: the identity functor of `A`, with the braiding `y ⊗ x ⟶ x ⊗ y` as tensor
comparison, and the isomorphisms `b ⊗ a ⟶ a ⊗ b` formed with the inverse of the braiding and the
inverse of `θ_b` are an equivalence from the regular central algebra of `A` to its opposite. -/
theorem isCentralEquivalence_toOpposite :
    ∃ (m : (toOpposite A).Monoidal)
      (e : ((CentralAlg.regular A).functor ⋙ Center.forget (CentralAlg.regular A).carrier) ⋙
          toOpposite A ≅
        (mulOppositeAlg (CentralAlg.regular A)).functor ⋙
          Center.forget (mulOppositeAlg (CentralAlg.regular A)).carrier),
      (∀ x y : A.carrier, m.μ x y = A.toTensCat.toMulOpposite.map (β_ y x).hom) ∧
      (∀ a b : A.carrier, e.hom.app (b, a) =
        A.toTensCat.toMulOpposite.map ((β_ a b).inv ≫ (a ◁ θ.inv.app b))) ∧
      IsCentralEquivalence (toOpposite A) e := by
  let m : (toOpposite A).Monoidal := Published5Lemmas.reverseIdMonoidal A.carrier
  have h₁ : θ.inv.app (𝟙_ A.carrier) = 𝟙 (𝟙_ A.carrier) := by
    rw [← cancel_epi (θ.hom.app (𝟙_ A.carrier)), Iso.hom_inv_id_app,
      ModifiedTrace.twist_app_tensorUnit hθ]
    exact (Category.comp_id _).symm
  refine ⟨m, NatIso.ofComponents (fun p => (@braiding A.carrier _ _ _ p.2 p.1).symm ≪≫
      whiskerLeftIso (C := A.carrier) p.2 (θ.symm.app p.1)) (fun {p q} f => ?_), fun _ _ => rfl,
    fun _ _ => rfl, inferInstanceAs (𝟭 A.carrier).IsEquivalence, ⟨?_, fun p q => ?_⟩, fun p x => ?_⟩
  · exact Published5Lemmas.tensorHom_comp_comp_whiskerLeft (C := A.carrier)
      (braiding_inv_naturality (C := A.carrier) f.1 f.2) (θ.inv.naturality f.1)
  · have h : (λ_ (𝟙_ A.carrier)).inv ≫ (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).inv ≫
        𝟙_ A.carrier ◁ θ.inv.app (𝟙_ A.carrier) = (λ_ (𝟙_ A.carrier)).inv := by
      rw [h₁, MonoidalCategory.whiskerLeft_id, (braiding_tensorUnit_tensorUnit A).2]
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
    rw [← PrTensorLemmas.regularFunctor_ε_f A.carrier] at h
    refine Eq.trans ?_ (h.trans ((mulOppositeAlg_ε_f (CentralAlg.regular A)).symm.trans
      (Category.id_comp _).symm))
    exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.id_comp _))
  · have h := @Published5Lemmas.comp_tensorμ_comp_whiskerLeft A.carrier _ _
      (reverseBraiding A.carrier) (fun x => θ.inv.app x) _ _ _ _ _ _ _ _ _ _ _
      (Published5Lemmas.braiding_comp_tensorμ_comp_braiding_inv p.1 p.2 q.1 q.2)
      (Published5Lemmas.braiding_comp_twist_inv hθ p.1 q.1)
    rw [← PrTensorLemmas.regularFunctor_μ_f A.carrier p q] at h
    refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) (Eq.trans ?_
      ((mulOppositeAlg_μ_f_eq_comp_braiding (CentralAlg.regular A) p.2 q.2 p.1 q.1).symm.trans
        (Category.id_comp _).symm))))
    · exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.id_comp _)))
    · exact congrArg (· ≫ _) (PrTensorLemmas.regularFunctor_μ_f A.carrier q.swap p.swap).symm
  · exact Published5Lemmas.halfBraiding_regularFunctor_comp_whiskerLeft (C := A.carrier)
      (Published5Lemmas.halfBraiding_regularFunctor_reverse p.1 p.2 x) (θ.inv.app p.1)

include hθ in
/-- The same for the opposite formed with the inverse braiding, with the inverse braiding
`y ⊗ x ⟶ x ⊗ y` as tensor comparison and the isomorphisms `b ⊗ a ⟶ a ⊗ b` formed with the braiding
and `θ_b`. -/
theorem isCentralEquivalence_toOppositeInv :
    ∃ (m : (toOppositeInv A).Monoidal)
      (e : ((CentralAlg.regular A).functor ⋙ Center.forget (CentralAlg.regular A).carrier) ⋙
          toOppositeInv A ≅
        (mulOppositeInvAlg (CentralAlg.regular A)).functor ⋙
          Center.forget (mulOppositeInvAlg (CentralAlg.regular A)).carrier),
      (∀ x y : A.carrier, m.μ x y = A.toTensCat.toMulOpposite.map (β_ x y).inv) ∧
      (∀ a b : A.carrier, e.hom.app (b, a) =
        A.toTensCat.toMulOpposite.map ((β_ b a).hom ≫ (a ◁ θ.hom.app b))) ∧
      IsCentralEquivalence (toOppositeInv A) e := by
  let m : (toOppositeInv A).Monoidal :=
    @Published5Lemmas.reverseIdMonoidal A.carrier _ _ (reverseBraiding A.carrier)
  refine ⟨m, NatIso.ofComponents (fun p => @braiding A.carrier _ _ _ p.1 p.2 ≪≫
      whiskerLeftIso (C := A.carrier) p.2 (θ.app p.1)) (fun {p q} f => ?_), fun _ _ => rfl,
    fun _ _ => rfl, inferInstanceAs (𝟭 A.carrier).IsEquivalence, ⟨?_, fun p q => ?_⟩, fun p x => ?_⟩
  · exact Published5Lemmas.tensorHom_comp_comp_whiskerLeft (C := A.carrier)
      (braiding_naturality (C := A.carrier) f.1 f.2) (θ.hom.naturality f.1)
  · have h : (λ_ (𝟙_ A.carrier)).inv ≫ (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).hom ≫
        𝟙_ A.carrier ◁ θ.hom.app (𝟙_ A.carrier) = (λ_ (𝟙_ A.carrier)).inv := by
      rw [ModifiedTrace.twist_app_tensorUnit hθ, MonoidalCategory.whiskerLeft_id,
        (braiding_tensorUnit_tensorUnit A).1]
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
    rw [← PrTensorLemmas.regularFunctor_ε_f A.carrier] at h
    refine Eq.trans ?_ (h.trans ((mulOppositeInvAlg_ε_f (CentralAlg.regular A)).symm.trans
      (Category.id_comp _).symm))
    exact congrArg (· ≫ _) ((Category.id_comp _).trans (Category.id_comp _))
  · have h := @Published5Lemmas.comp_tensorμ_comp_whiskerLeft A.carrier _ _
      (reverseBraiding A.carrier) (fun x => θ.hom.app x) _ _ _ _ _ _ _ _ _ _ _
      (Published5Lemmas.braiding_inv_comp_tensorμ_comp_braiding p.1 p.2 q.1 q.2)
      (Published5Lemmas.braiding_inv_comp_twist hθ p.1 q.1)
    rw [← PrTensorLemmas.regularFunctor_μ_f A.carrier p q] at h
    refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) (Eq.trans ?_
      ((mulOppositeInvAlg_μ_f_eq_comp_braiding (CentralAlg.regular A) p.2 q.2 p.1 q.1).symm.trans
        (Category.id_comp _).symm))))
    · exact (Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.id_comp _)))
    · exact congrArg (· ≫ _) (PrTensorLemmas.regularFunctor_μ_f A.carrier q.swap p.swap).symm
  · exact Published5Lemmas.halfBraiding_regularFunctor_comp_whiskerLeft (C := A.carrier)
      (Published5Lemmas.halfBraiding_regularFunctor_reverse' p.1 p.2 x) (θ.hom.app p.1)

/-- The regular central algebra of a braided tensor category `A` is equivalent to its opposite
exactly when `A` has a twist. -/
theorem exists_isCentralEquivalence_iff (A : BrTensCat k) :
    (∃ (G : (CentralAlg.regular A).carrier ⥤ (mulOppositeAlg (CentralAlg.regular A)).carrier)
        (_ : G.Monoidal)
        (e : ((CentralAlg.regular A).functor ⋙ Center.forget (CentralAlg.regular A).carrier) ⋙ G ≅
          (mulOppositeAlg (CentralAlg.regular A)).functor ⋙
            Center.forget (mulOppositeAlg (CentralAlg.regular A)).carrier),
        IsCentralEquivalence G e) ↔
      ∃ θ : 𝟭 A.carrier ≅ 𝟭 A.carrier, TensorCat.IsTwist θ := by
  refine ⟨fun ⟨G, _, e, h⟩ => ?_, fun ⟨θ, hθ⟩ => ?_⟩
  · refine Published5Lemmas.exists_isTwist (C := A.carrier) (G := G)
      (fun x y => Functor.Monoidal.μIso G x y) (fun f g => μ_natural G f g)
      (fun x y => e.app (x, y)) (fun f g => e.hom.naturality (Prod.mkHom f g))
      (fun x y x' y' => ?_)
    refine Eq.trans ?_ ((h.isMonoidal.tensor (x, y) (x', y')).trans (congrArg (_ ≫ ·) ?_))
    · refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (fun g => μ G _ _ ≫ G.map g ≫ _)
        ((PrTensorLemmas.regularFunctor_μ_f A.carrier (x, y) (x', y')).symm.trans
          (Category.id_comp _).symm)
    · refine (Category.id_comp _).trans
        ((mulOppositeAlg_μ_f_eq_comp_braiding (CentralAlg.regular A) y y' x x').trans ?_)
      exact congrArg (· ≫ _) (PrTensorLemmas.regularFunctor_μ_f A.carrier (y', x') (y, x))
  · obtain ⟨m, e, -, -, h⟩ := isCentralEquivalence_toOpposite A hθ
    exact ⟨toOpposite A, m, e, h⟩

end Regular

end Published5
