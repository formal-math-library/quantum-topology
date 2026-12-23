/-
Tests for the opposite of a central algebra.
-/
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.TensorCat.Centralizer
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.RegularAlgebra
import Canon.Published2.CentralOpposite
import Canon.Published2.CentralRestriction.AlgFunctor

/-!
# Tests for the opposite of a central algebra

* Inverting half-braidings is an equivalence from `Z(C)` to `Z(C^mop)`, undone by inverting them
  again, and carries the reversed braiding of `Z(C)` to the braiding of `Z(C^mop)`.
* The opposite exchanges the two actions: `B` acts on `C^mop` from the left as it acts on `C` from
  the right.
* The half-braidings are a balancing over `B` and over `A` for the actions of `C` and `C^mop` on `C`
  from the two sides.  The unit and the counit of the adjunction in the source come from them.
* The two opposites are inverse to each other.
* The opposite of the identity 1-morphism of `A` is the identity 1-morphism of `A`.
* The two opposites agree over symmetric `A` and `B`, and differ for the regular central algebra of
  a braided tensor category that is not symmetric.
-/

namespace Published2.CentralOpposite.Test

universe v u

open CategoryTheory MonoidalCategory PrTensor CentralRestriction
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- An equation between structure morphisms, solved for their inverses. -/
private theorem comp_eq_of_comp_eq {D : Type u} [Category.{v} D] {U V W X Y : D} {t : V ⟶ W}
    {m' : W ⟶ X} {b : U ≅ V} {m : U ⟶ Y} {s : Y ⟶ X} {n' : X ⟶ W} {n : Y ⟶ U}
    (h : t ≫ m' = b.inv ≫ m ≫ s) (h' : m' ≫ n' = 𝟙 W) (hn : n ≫ m = 𝟙 Y) :
    s ≫ n' = (n ≫ b.hom) ≫ t := by
  rw [← Category.comp_id t, ← h', reassoc_of% h, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% hn]

section Braids

open MonoidalOpposite

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- Exchanging the two middle factors of four commutes with reversing the order of all four. -/
private theorem tensorμ_comp_reverse (a b c d : D) :
    tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) ≫ (β_ (c ⊗ a) (d ⊗ b)).hom =
      ((β_ a b).hom ⊗ₘ (β_ c d).hom) ≫ (β_ (b ⊗ a) (d ⊗ c)).hom ≫ tensorμ d c b a := by
  have h := congrArg Quiver.Hom.unmop (tensorμ_comp_μ_tensorHom_μ_comp_μ (mopFunctor D) d c b a)
  have e : (tensorμ (mop d) (mop c) (mop b) (mop a)).unmop = tensorμ a b c d := by
    simp only [tensorμ]
    simp
  rw [← e]
  exact h

/-- The same, with the inverse braiding in the exchange and in the first reversal. -/
private theorem tensorμ_reverseBraiding (a b c d : D) :
    ((β_ c d).hom ⊗ₘ (β_ a b).hom) ≫ @tensorμ D _ _ (reverseBraiding D) d c b a ≫
        ((β_ b d).inv ⊗ₘ (β_ a c).inv) =
      (β_ (a ⊗ b) (c ⊗ d)).inv ≫ @tensorμ D _ _ (reverseBraiding D) a b c d ≫
        (β_ (a ⊗ c) (b ⊗ d)).hom := by
  have h : @tensorμ D _ _ (reverseBraiding D) d c b a ≫
      ((β_ b d).inv ⊗ₘ (β_ a c).inv) ≫ (β_ (a ⊗ c) (b ⊗ d)).inv =
        ((β_ c d).inv ⊗ₘ (β_ a b).inv) ≫ (β_ (a ⊗ b) (c ⊗ d)).inv ≫
          @tensorμ D _ _ (reverseBraiding D) a b c d :=
    @tensorμ_comp_reverse D _ _ (reverseBraiding D) d c b a
  have h' := (Iso.comp_inv_eq _).1 ((Category.assoc _ _ _).trans h)
  rw [h', Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]

/-- The half-braiding of the value `a ⊗ b` of the regular central functor, read through the inverse
braiding for the reversed tensor product, is the inverse of that of `b ⊗ a`. -/
private theorem halfBraiding_reverse (a b c : D) {s : (a ⊗ b) ⊗ c ≅ c ⊗ a ⊗ b}
    (hs : s.hom = (α_ a b c).hom ≫ a ◁ (β_ c b).inv ≫ (α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫
      (α_ c a b).hom) {t : (b ⊗ a) ⊗ c ≅ c ⊗ b ⊗ a}
    (ht : t.hom = (α_ b a c).hom ≫ b ◁ (β_ c a).inv ≫ (α_ b c a).inv ≫ (β_ b c).hom ▷ a ≫
      (α_ c b a).hom) :
    ((β_ (a ⊗ b) c).inv ≫ s.hom ≫ (β_ c (a ⊗ b)).hom) ≫ (β_ a b).hom ▷ c =
      c ◁ (β_ a b).hom ≫ t.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, Iso.inv_comp_eq, Category.assoc, hs, ht]
  have h1 : (β_ c (b ⊗ a)).hom ≫ ((α_ b a c).hom ≫ b ◁ (β_ c a).inv ≫ (α_ b c a).inv ≫
      (β_ b c).hom ▷ a ≫ (α_ c b a).hom) =
      (α_ c b a).inv ≫ ((β_ c b).hom ≫ (β_ b c).hom) ▷ a ≫ (α_ c b a).hom := by
    simp [BraidedCategory.braiding_tensor_right_hom]
  have h2 : ((α_ a b c).hom ≫ a ◁ (β_ c b).inv ≫ (α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫
      (α_ c a b).hom) ≫ c ◁ (β_ a b).hom =
      (α_ a b c).hom ≫ (β_ a (b ⊗ c)).hom ≫ (β_ c b).inv ▷ a ≫ (α_ c b a).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp [BraidedCategory.braiding_tensor_right_hom]
  have h3 : (β_ (a ⊗ b) c).hom ≫ c ◁ (β_ a b).hom =
      (α_ a b c).hom ≫ (β_ a (b ⊗ c)).hom ≫ (β_ b c).hom ▷ a ≫ (α_ c b a).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  rw [← BraidedCategory.braiding_naturality_right_assoc, h1, ← Category.assoc, h2, h3]
  simp

/-- A morphism is the identity when its tensor product with the double braiding of the unit object
is. -/
private theorem eq_id_of_tensorHom_unit {a : D} {f : a ⟶ a}
    (h : f ⊗ₘ ((β_ (𝟙_ D) (𝟙_ D)).hom ≫ (β_ (𝟙_ D) (𝟙_ D)).hom) = 𝟙 _) : f = 𝟙 a := by
  have h1 : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ := by simp [← unitors_equal]
  have h2 : f = (ρ_ a).inv ≫ a ◁ (λ_ (𝟙_ D)).inv ≫ f ▷ (𝟙_ D ⊗ 𝟙_ D) ≫ a ◁ (λ_ (𝟙_ D)).hom ≫
      (ρ_ a).hom := by simp
  rw [h1, Category.comp_id, tensorHom_id] at h
  rw [h2, h]
  simp

end Braids

variable {k : Type u} [Field k]

section Centre

variable (C : TensCat k)

/-- Inverting the half-braidings twice changes nothing. -/
theorem centre_comp_centre : centre C ⋙ centre C.mulOpposite = 𝟭 (Center C.carrier) :=
  rfl

/-- The Drinfeld centres of `C` and of `C^mop` are equivalent by inverting the half-braidings. -/
theorem isEquivalence_centre : (centre C).IsEquivalence :=
  Functor.IsEquivalence.mk' (centre C.mulOpposite) (Iso.refl _) (Iso.refl _)

/-- The functor from `Z(C)` to `Z(C^mop)`, with the tensorators given by the braiding of `Z(C)`, is
braided for the reversed braiding of `Z(C)`. -/
theorem μ_comp_centre_map_braiding (Z W : Center C.carrier) :
    letI := centreMonoidal (𝟭 (Center C.carrier)) Center.braidedCategoryCenter
    μ (𝟭 _ ⋙ centre C) Z W ≫ (centre C).map (Center.braiding W Z).inv =
      (β_ ((centre C).obj Z) ((centre C).obj W)).hom ≫ μ (𝟭 _ ⋙ centre C) W Z := by
  have h := congrArg Center.Hom.f <|
    show (𝟙 (W ⊗ Z) ≫ (Center.braiding W Z).hom) ≫ (Center.braiding W Z).inv =
      (Center.braiding Z W).inv ≫ 𝟙 (Z ⊗ W) ≫ (Center.braiding Z W).hom by
      rw [Category.id_comp, Category.id_comp, Iso.hom_inv_id, Iso.inv_hom_id]
  rw [Center.comp_f (Center.braiding Z W).inv, braiding_inv_f Z W] at h
  exact Center.ext _ _ h

end Centre

section Opposite

variable {A B : BrTensCat k} (C : CentralAlg A B)

/-- The left action of `B` on the opposite of `C` is its right action on `C`. -/
theorem opposite_leftAction (b : B.carrier) (c : C.carrier) :
    (opposite C).leftAction.actionObj b c = C.rightAction.actionObj c b :=
  rfl

/-- The right action of `A` on the opposite of `C` is its left action on `C`. -/
theorem opposite_rightAction (a : A.carrier) (c : C.carrier) :
    (opposite C).rightAction.actionObj c a = C.leftAction.actionObj a c :=
  rfl

/-- A monoidal structure on a central functor is determined by its unit constraint and its
tensorators. -/
private theorem monoidal_ext {T : TensCat k} {F : A.carrier × B.bop.carrier ⥤ Center T.carrier}
    {m m' : F.Monoidal} (hε : m.ε = m'.ε) (hμ : ∀ p q, m.μ p q = m'.μ p q) : m = m' :=
  Functor.Monoidal.toLaxMonoidal_injective _
    (Functor.LaxMonoidal.ext hε (funext fun p => funext fun q => hμ p q))

/-- A central algebra with the underlying tensor category, the central functor and the monoidal
structure of `C` is `C`. -/
private theorem mk_eq (m : C.functor.Monoidal) (hm : m = C.monoidal)
    (hb : @TensorCat.IsProdBraided _ _ _ _ _ _ _ _ _ _ _ _ C.functor m)
    (hc : IsCocontinuousBilinear k (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier))) :
    @CentralAlg.mk k _ A B C.toTensCat C.functor m hb hc = C := by
  subst hm
  rfl

/-- A change of the order of a tensor product and its inverse cancel. -/
private theorem μ_comp_map_hom_comp_map_inv {p q r : A.carrier × B.bop.carrier} (e : p ⊗ q ≅ r) :
    ((μ C.functor p q ≫ C.functor.map e.hom) ≫ C.functor.map e.inv).f = (μ C.functor p q).f := by
  rw [Category.assoc, ← C.functor.map_comp, Iso.hom_inv_id, C.functor.map_id, Category.comp_id]

/-- The inverse opposite of the opposite of a central algebra is the central algebra itself. -/
theorem inverseOpposite_opposite : inverseOpposite (opposite C) = C := by
  refine mk_eq C (inverseOpposite (opposite C)).monoidal (monoidal_ext ?_ fun p q => ?_) _ _
  · exact Center.ext _ _ rfl
  · have h := μ_comp_map_hom_comp_map_inv C
      ((prodBraiding A.braided B.braided).braiding q p).symm
    exact Center.ext _ _ h

/-- The opposite of the inverse opposite of a central algebra is the central algebra itself. -/
theorem opposite_inverseOpposite : opposite (inverseOpposite C) = C := by
  refine mk_eq C (opposite (inverseOpposite C)).monoidal (monoidal_ext ?_ fun p q => ?_) _ _
  · exact Center.ext _ _ rfl
  · have h := μ_comp_map_hom_comp_map_inv C ((prodBraiding A.braided B.braided).braiding p q)
    exact Center.ext _ _ h

/-- The two opposites of a central algebra agree exactly when its central functor sends all double
braidings to identities. -/
theorem inverseOpposite_eq_opposite_iff : inverseOpposite C = opposite C ↔
    ∀ p q : A.carrier × B.carrier, C.functor.map (Prod.mkHom ((β_ p.1 q.1).hom ≫ (β_ q.1 p.1).hom)
      ((β_ p.2 q.2).hom ≫ (β_ q.2 p.2).hom)) = 𝟙 (C.functor.obj (p ⊗ q)) := by
  let b := prodBraiding A.braided B.braided
  have hb (p q : A.carrier × B.bop.carrier) : C.functor.map (b.braiding q p).hom =
      C.functor.map (b.braiding p q).inv ↔
        C.functor.map ((b.braiding p q).hom ≫ (b.braiding q p).hom) = 𝟙 _ := by
    rw [C.functor.map_comp, ← cancel_epi (C.functor.map (b.braiding p q).hom), ← C.functor.map_comp,
      ← C.functor.map_comp, Iso.hom_inv_id, C.functor.map_id, C.functor.map_comp]
  constructor
  · intro h p q
    have h1 : (inverseOpposite C).monoidal = (opposite C).monoidal :=
      eq_of_heq (CentralAlg.mk.inj h).2.2
    have h2 : μ C.functor q p ≫ C.functor.map (b.braiding q p).hom =
        μ C.functor q p ≫ C.functor.map (b.braiding p q).inv :=
      Center.ext _ _
        (congrArg (fun m : (centralFunctor C).Monoidal => (m.μ p.swap q.swap).f) h1)
    exact (hb p q).1 ((cancel_epi _).1 h2)
  · intro h
    refine mk_eq (opposite C) (inverseOpposite C).monoidal (monoidal_ext rfl fun p q => ?_) _ _
    apply Center.ext
    have h1 := (hb p.swap q.swap).2 (h p.swap q.swap)
    exact congrArg (fun f => (μ C.functor q.swap p.swap ≫ f).f) h1

/-- Over braided tensor categories with symmetric braidings the two opposites agree. -/
theorem inverseOpposite_eq_opposite (hA : ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _)
    (hB : ∀ x y : B.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 _) :
    inverseOpposite C = opposite C := by
  refine (inverseOpposite_eq_opposite_iff C).2 fun p q => ?_
  rw [hA, hB]
  exact C.functor.map_id _

end Opposite

section Sides

variable {A B : BrTensCat k} (C : CentralAlg A B)

/-- The tensorators of the opposite in formulas. -/
theorem opposite_μ (a a' : A.carrier) (b b' : B.carrier) :
    (μ (opposite C).functor (b, a) (b', a')).f =
      (μ C.functor (a', b') (a, b) ≫
        C.functor.map (Prod.mkHom (β_ a a').inv (β_ b b').inv)).f :=
  rfl

attribute [local instance] sectLMonoidal sectRMonoidal

/-- The braiding of the unit object with itself is its own inverse. -/
private theorem braiding_unit_inv (A : BrTensCat k) :
    (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).inv = (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).hom := by
  rw [braiding_tensorUnit_left, braiding_inv_tensorUnit_left, unitors_equal, unitors_inv_equal]

/-- On the objects of `B` the tensorator of the opposite is that of `C` after the half-braiding. -/
private theorem opposite_left_μ (b b' : B.carrier) :
    (μ (opposite C).left b b').f =
      ((C.right.obj b').2.β (C.right.obj b).1).hom ≫ (μ C.right b b').f := by
  have h0 : μ C.functor (𝟙_ A.carrier, b') (𝟙_ A.carrier, b) ≫
    C.functor.map (Prod.mkHom (β_ (𝟙_ A.carrier) (𝟙_ A.carrier)).hom (β_ b b').inv) = _ :=
      C.isProdBraided (𝟙_ A.carrier) (𝟙_ A.carrier) b' b
  have h1 := congrArg Center.Hom.f (comp_μ (Prod.sectL B.carrier (𝟙_ A.bop.carrier))
    (opposite C).functor b b')
  have h2 := congrArg Center.Hom.f (comp_μ (Prod.sectR (𝟙_ A.carrier) B.bop.carrier)
    C.functor b b')
  have h3 := opposite_μ C (𝟙_ A.carrier) (𝟙_ A.carrier) b b'
  rw [braiding_unit_inv, h0] at h3
  have h4 := congrArg
    (· ≫ (C.functor.map (μ (Prod.sectR (𝟙_ A.carrier) B.bop.carrier) b b')).f) h3
  exact (h1.trans h4).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2.symm))

/-- On the objects of `A` the tensorator of the opposite is that of `C` after the inverse
half-braiding. -/
private theorem opposite_right_μ (a a' : A.carrier) :
    (μ (opposite C).right a a').f =
      ((C.left.obj a).2.β (C.left.obj a').1).inv ≫ (μ C.left a a').f := by
  have h0 : μ C.functor (a, 𝟙_ B.carrier) (a', 𝟙_ B.carrier) ≫
    C.functor.map (Prod.mkHom (β_ a a').hom (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).inv) =
      (β_ (C.functor.obj (a, 𝟙_ B.carrier)) (C.functor.obj (a', 𝟙_ B.carrier))).hom ≫
        μ C.functor (a', 𝟙_ B.carrier) (a, 𝟙_ B.carrier) :=
      C.isProdBraided a a' (𝟙_ B.carrier) (𝟙_ B.carrier)
  have h1 := congrArg Center.Hom.f (comp_μ (Prod.sectR (𝟙_ B.carrier) A.bop.carrier)
    (opposite C).functor a a')
  have h2 := congrArg Center.Hom.f (comp_μ (Prod.sectL A.carrier (𝟙_ B.bop.carrier))
    C.functor a a')
  have h3 : μ C.functor (a', 𝟙_ B.carrier) (a, 𝟙_ B.carrier) ≫
      C.functor.map (Prod.mkHom (β_ a a').inv (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).inv) =
    (β_ (C.functor.obj (a, 𝟙_ B.carrier)) (C.functor.obj (a', 𝟙_ B.carrier))).inv ≫
      μ C.functor (a, 𝟙_ B.carrier) (a', 𝟙_ B.carrier) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h0, ← C.functor.map_comp]
    nth_rw 2 [braiding_unit_inv]
    have e : Prod.mkHom (β_ a a').hom (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).inv ≫
        Prod.mkHom (β_ a a').inv (β_ (𝟙_ B.carrier) (𝟙_ B.carrier)).hom =
          𝟙 (a ⊗ a', 𝟙_ B.carrier ⊗ 𝟙_ B.carrier) := by ext <;> simp
    exact (congrArg (fun t => _ ≫ C.functor.map t) e).trans (by simp)
  have h4 := (opposite_μ C a a' (𝟙_ B.carrier) (𝟙_ B.carrier)).trans
    (congrArg Center.Hom.f h3)
  have h5 := braiding_inv_f (C.functor.obj (a, 𝟙_ B.carrier)) (C.functor.obj (a', 𝟙_ B.carrier))
  have h6 := congrArg
    (· ≫ (C.functor.map (μ (Prod.sectL A.carrier (𝟙_ B.bop.carrier)) a a')).f)
      (h4.trans (congrArg (· ≫ (μ C.functor (a, 𝟙_ B.carrier) (a', 𝟙_ B.carrier)).f) h5))
  exact (h1.trans h6).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2.symm))

/-- **Balanced over `B`.** An object of `B` passes from the right of an object `c` of `C` to its
left by the inverse half-braiding. For `b ⊗ b'` this is the passage of `b'` and then of `b`, with
the tensorator of `C` on the right and that of the opposite on the left. -/
theorem opposite_balanced_right (b b' : B.carrier) (c : C.carrier) :
    (c ◁ (μ C.right b b').f) ≫ ((C.right.obj (b ⊗ b')).2.β c).inv =
      (α_ c (C.right.obj b).1 (C.right.obj b').1).inv ≫
        ((C.right.obj b').2.β (c ⊗ (C.right.obj b).1)).inv ≫
          ((C.right.obj b').1 ◁ ((C.right.obj b).2.β c).inv) ≫
            (α_ (C.right.obj b').1 (C.right.obj b).1 c).inv ≫
              MonoidalCategoryStruct.whiskerRight (C := C.carrier)
                (μ (opposite C).left b b').f c :=
  (whiskerLeft_f_β_inv_right (μ C.right b b') c).trans
    (congrArg (fun t => _ ≫ _ ≫ _ ≫ _ ≫
      MonoidalCategoryStruct.whiskerRight (C := C.carrier) t c) (opposite_left_μ C b b').symm)

/-- **Balanced over `A`.** An object of `A` passes from the right of an object `c` of `C` to its
left by the inverse half-braiding. For `a ⊗ a'` this is the passage of `a'` and then of `a`, with
the tensorator of the opposite on the right and that of `C` on the left. -/
theorem opposite_balanced_left (a a' : A.carrier) (c : C.carrier) :
    MonoidalCategoryStruct.whiskerLeft (C := C.carrier) c (μ (opposite C).right a a').f ≫
        ((C.left.obj (a ⊗ a')).2.β c).inv =
      (α_ c (C.left.obj a').1 (C.left.obj a).1).inv ≫
        (((C.left.obj a').2.β c).inv ▷ (C.left.obj a).1) ≫
          ((C.left.obj a).2.β ((C.left.obj a').1 ⊗ c)).inv ≫
            (α_ (C.left.obj a).1 (C.left.obj a').1 c).inv ≫ ((μ C.left a a').f ▷ c) :=
  (congrArg (fun t => MonoidalCategoryStruct.whiskerLeft (C := C.carrier) c t ≫
    ((C.left.obj (a ⊗ a')).2.β c).inv) (opposite_right_μ C a a')).trans
      (whiskerLeft_f_β_inv_left (μ C.left a a') c)

end Sides

section Regular

variable (A : BrTensCat k)

/-- The identity functor from `A` to `A^mop` is monoidal, with the inverse of the braiding as
structure morphism `y ⊗ x ≅ x ⊗ y`. -/
@[instance_reducible]
private noncomputable def toMulOppositeMonoidal : A.toTensCat.toMulOpposite.Monoidal :=
  letI b : BraidedCategory A.carrier := reverseBraiding A.carrier
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ A.carrier)
      μIso := fun x y => b.braiding y x
      μIso_hom_natural_left := fun f y => b.braiding_naturality_right y f
      μIso_hom_natural_right := fun y f => b.braiding_naturality_left f y
      associativity := fun x y z => braiding_reverse_associativity (D := A.carrier) x y z
      left_unitality := fun (x : A.carrier) => by
        have h : (ρ_ x).hom = x ◁ 𝟙 (𝟙_ A.carrier) ≫ (b.braiding x (𝟙_ _)).hom ≫ (λ_ x).hom := by
          rw [braiding_leftUnitor, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact h
      right_unitality := fun (x : A.carrier) => by
        have h : (λ_ x).hom = 𝟙 (𝟙_ A.carrier) ▷ x ≫ (b.braiding (𝟙_ _) x).hom ≫ (ρ_ x).hom := by
          rw [braiding_rightUnitor, id_whiskerRight, Category.id_comp]
        exact h }

/-- The tensorators of the regular central algebra and of its opposite agree through the
braiding. -/
private theorem regular_μ (p q : A.carrier × A.carrier) :
    ((β_ q.1 q.2).hom ⊗ₘ (β_ p.1 p.2).hom) ≫
        ((μ (opposite (CentralAlg.regular A)).functor p q).f :
          (q.2 ⊗ q.1) ⊗ (p.2 ⊗ p.1) ⟶ (p.2 ⊗ q.2) ⊗ (p.1 ⊗ q.1)) =
      (β_ (p.1 ⊗ p.2) (q.1 ⊗ q.2)).inv ≫ (μ (CentralAlg.regular A).functor p q).f ≫
        (β_ (p.1 ⊗ q.1) (p.2 ⊗ q.2)).hom := by
  have e1 : (μ (CentralAlg.regular A).functor p q).f =
      @tensorμ A.carrier _ _ (reverseBraiding A.carrier) p.1 p.2 q.1 q.2 :=
    PrTensorLemmas.regularFunctor_μ_f A.carrier p q
  have e2 : (μ (opposite (CentralAlg.regular A)).functor p q).f =
      @tensorμ A.carrier _ _ (reverseBraiding A.carrier) q.2 q.1 p.2 p.1 ≫
        ((β_ p.2 q.2).inv ⊗ₘ (β_ p.1 q.1).inv) :=
    congrArg (· ≫ ((β_ p.2 q.2).inv ⊗ₘ (β_ p.1 q.1).inv))
      (PrTensorLemmas.regularFunctor_μ_f A.carrier q.swap p.swap)
  rw [e1, e2]
  exact tensorμ_reverseBraiding p.1 p.2 q.1 q.2

/-- The identity functor from `A` to `A^mop` as a monoidal functor of central algebras from the
regular central algebra of `A` to its opposite. -/
private noncomputable def regularOpposite :
    CentralAlgFunctor (CentralAlg.regular A) (opposite (CentralAlg.regular A)) where
  functor := A.toTensCat.toMulOpposite
  isCocontinuousLinear := isCocontinuousLinear_id (M := A.carrier) k
  monoidal := toMulOppositeMonoidal A
  iso := NatIso.ofComponents (fun p => A.braided.braiding p.1 p.2)
    fun f => BraidedCategory.braiding_naturality f.1 f.2
  iso_tensor p q := by
    have h1 := congrArg Center.Hom.f
      (Functor.Monoidal.μ_δ (opposite (CentralAlg.regular A)).functor p q)
    have h2 := congrArg Center.Hom.f (Functor.Monoidal.δ_μ (CentralAlg.regular A).functor p q)
    exact comp_eq_of_comp_eq (D := A.carrier) (regular_μ A p q) h1 h2
  iso_halfBraiding p c := halfBraiding_reverse (D := A.carrier) p.1 p.2 c rfl rfl

/-- The opposite of the identity 1-morphism of `A` is the identity 1-morphism of `A`: the regular
central algebra of `A` is equivalent to its opposite. -/
theorem exists_isEquivalence_regular_opposite :
    ∃ H : CentralAlgFunctor (CentralAlg.regular A) (opposite (CentralAlg.regular A)),
      H.functor.IsEquivalence :=
  ⟨regularOpposite A, inferInstanceAs (𝟭 A.carrier).IsEquivalence⟩

/-- The two opposites of the regular central algebra of a braided tensor category that is not
symmetric differ. -/
theorem inverseOpposite_regular_ne {x y : A.carrier} (h : (β_ x y).hom ≫ (β_ y x).hom ≠ 𝟙 _) :
    inverseOpposite (CentralAlg.regular A) ≠ opposite (CentralAlg.regular A) := by
  intro e
  have h1 := congrArg Center.Hom.f
    ((inverseOpposite_eq_opposite_iff _).1 e (x, 𝟙_ A.carrier) (y, 𝟙_ A.carrier))
  exact h (eq_id_of_tensorHom_unit (D := A.carrier) h1)

variable (k) in
/-- Over a field in which `2` is invertible some central algebra has two different opposites. -/
theorem exists_inverseOpposite_ne [NeZero (2 : k)] :
    ∃ (A : BrTensCat k) (C : CentralAlg A A), inverseOpposite C ≠ opposite C := by
  obtain ⟨A, x, y, h⟩ := BrTensCat.exists_braiding_comp_braiding_ne_id k
  exact ⟨A, CentralAlg.regular A, inverseOpposite_regular_ne A h⟩

end Regular

end Published2.CentralOpposite.Test
