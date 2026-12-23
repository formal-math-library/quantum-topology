/-
Products of tensor categories compose loops of the vector spaces.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.BraidedDualizability.BilinearBalancing
import Canon.Lemmas.BraidedDualizability.RelativeProductUnit
import Canon.Lemmas.PrTensor.CentralLeftAction
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.VectSide
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Centring

/-!
# Composites of loops from products

Let `T` exhibit the tensor category of a loop `E` of the vector spaces as a Deligne–Kelly product
of those of the loops `C` and `D`. Balanced over the vector spaces by the unitors at `k`, it
exhibits `E` as the composite of `C` and `D`: each law is an equality at `k`.

The actions through central functors are matched only up to unfolding, so some declarations set
`backward.isDefEq.respectTransparency` to false.

* `BraidedDualizability.AdjointOne.vectBalanced`: a bilinear functor balanced over the vector
  spaces.
* `BraidedDualizability.AdjointOne.loopBalanced`: the balanced functor.
* `BraidedDualizability.AdjointOne.loopComposite`: the composite.
-/

noncomputable section

universe u

namespace BraidedDualizability.AdjointOne

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction endofunctorMonoidalCategory
  sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {C D E : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
  (T : TensCat.Product C.toTensCat D.toTensCat E.toTensCat)

section Uncurry

/-- Uncurrying gives back the functor on pairs. -/
theorem uncurry_curry_map {p q : C.carrier × D.carrier} (φ : p ⟶ q) :
    (Functor.uncurry.obj (Functor.curry.obj T.functor)).map φ = T.functor.map φ := by
  change T.functor.map (φ.1 ×ₘ 𝟙 p.2) ≫ T.functor.map (𝟙 q.1 ×ₘ φ.2) = _
  rw [← T.functor.map_comp]
  exact congrArg T.functor.map (Prod.hom_ext (Category.comp_id φ.1) (Category.id_comp φ.2))

/-- The product, as a functor of two variables, is monoidal with the same constraints. -/
@[instance_reducible]
def loopMonoidal : (Functor.uncurry.obj (Functor.curry.obj T.functor)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso T.functor
      μIso := fun p q => Functor.Monoidal.μIso T.functor p q
      μIso_hom_natural_left := fun φ r => by
        rw [uncurry_curry_map, uncurry_curry_map]
        exact μ_natural_left T.functor φ r
      μIso_hom_natural_right := fun r φ => by
        rw [uncurry_curry_map, uncurry_curry_map]
        exact μ_natural_right T.functor r φ
      associativity := fun p q r => by
        rw [uncurry_curry_map]
        exact associativity T.functor p q r
      left_unitality := fun p => by
        rw [uncurry_curry_map]
        exact left_unitality T.functor p
      right_unitality := fun p => by
        rw [uncurry_curry_map]
        exact right_unitality T.functor p }

end Uncurry

/-- The right action of the vector spaces on a loop is cocontinuous linear at each object. -/
theorem isCocontinuousLinear_loopRight (c : C.carrier) :
    IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.carrier).flip.obj c) :=
  C.isCocontinuousLinear_right_forget.comp k
    (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c)

/-- The left action of the vector spaces on a loop is cocontinuous linear at each object. -/
theorem isCocontinuousLinear_loopLeft (d : D.carrier) :
    IsCocontinuousLinear k
      ((MonoidalLeftAction.curriedAction (BrTensCat.vect k).carrier D.carrier).flip.obj d) :=
  (PrTensorLemmas.isCocontinuousLinear_left_forget D).comp k
    (D.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 d)

section Balanced

variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (BrTensCat.vect k).carrier M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (BrTensCat.vect k).carrier N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] {F : M ⥤ N ⥤ L}
  (hM : ∀ x : M, IsCocontinuousLinear k
    ((MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier M).flip.obj x))
  (hN : ∀ y : N, IsCocontinuousLinear k
    ((MonoidalLeftAction.curriedAction (BrTensCat.vect k).carrier N).flip.obj y))
  (hF : IsCocontinuousBilinear k F)

include hM hN hF in
/-- A cocontinuous bilinear functor has a balancing over the vector spaces. -/
theorem exists_vectBalancing :
    ∃ b : ∀ (x : M) (a : (BrTensCat.vect k).carrier) (y : N),
        (F.obj (x ⊙ᵣ a)).obj y ≅ (F.obj x).obj (a ⊙ₗ y),
      (∀ {x x' : M} {a a' : (BrTensCat.vect k).carrier} {y y' : N} (f : x ⟶ x')
          (g : a ⟶ a') (h : y ⟶ y'),
        (F.map (f ⊙ᵣₘ g)).app y ≫ (F.obj (x' ⊙ᵣ a')).map h ≫ (b x' a' y').hom =
          (b x a y).hom ≫ (F.map f).app (a ⊙ₗ y) ≫ (F.obj x').map (g ⊙ₗₘ h)) ∧
      (∀ (x : M) (a a' : (BrTensCat.vect k).carrier) (y : N),
        (F.map (αᵣ x a a').hom).app y ≫ (b (x ⊙ᵣ a) a' y).hom ≫ (b x a (a' ⊙ₗ y)).hom =
          (b x (a ⊗ a') y).hom ≫ (F.obj x).map (αₗ a a' y).hom) ∧
      ∀ (x : M) (y : N),
        (b x (𝟙_ _) y).hom ≫ (F.obj x).map (λₗ y).hom = (F.map (ρᵣ x).hom).app y := by
  let : MonoidalRightAction (ModuleCat.{u} k) M :=
    ‹MonoidalRightAction (BrTensCat.vect k).carrier M›
  let : MonoidalLeftAction (ModuleCat.{u} k) N :=
    ‹MonoidalLeftAction (BrTensCat.vect k).carrier N›
  obtain ⟨B, hB⟩ := exists_balancedFunctor_of_bilinear (k := k) (M := M) (N := N) hM hN hF
  obtain ⟨F', _, b, hn, hp, ht⟩ := B
  obtain rfl : F' = F := hB
  exact ⟨b, fun f g h => hn f g h, hp, ht⟩

/-- The functor, balanced over the vector spaces. -/
def vectBalanced : TensorCat.BalancedFunctor k (BrTensCat.vect k).carrier M N L where
  functor := F
  isRightExactBilinear := hF.isRightExactBilinear
  balancing := (exists_vectBalancing hM hN hF).choose
  balancing_naturality := (exists_vectBalancing hM hN hF).choose_spec.1
  pentagon := (exists_vectBalancing hM hN hF).choose_spec.2.1
  triangle := (exists_vectBalancing hM hN hF).choose_spec.2.2

set_option backward.isDefEq.respectTransparency false in
/-- The balancing at the unit is that of the unitors. -/
theorem vectBalanced_unit (x : M) (y : N) :
    ((vectBalanced hM hN hF).balancing x (𝟙_ _) y).hom =
      (F.map (ρᵣ x).hom).app y ≫ (F.obj x).map (λₗ y).inv := by
  rw [← cancel_mono ((F.obj x).mapIso (λₗ y)).hom, Category.assoc, Functor.mapIso_hom,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (vectBalanced hM hN hF).triangle x y

/-- The balancing is natural in the vector space. -/
theorem vectBalanced_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a') (x : M) (y : N) :
    (F.map (x ⊴ᵣ t)).app y ≫ ((vectBalanced hM hN hF).balancing x a' y).hom =
      ((vectBalanced hM hN hF).balancing x a y).hom ≫ (F.obj x).map (t ⊵ₗ y) := by
  have h := (exists_vectBalancing hM hN hF).choose_spec.1 (𝟙 x) t (𝟙 y)
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A morphism passing a point of a vector space to the first variable, then the balancing. -/
theorem vectBalanced_point {a : (BrTensCat.vect k).carrier}
    {t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a} {w w' x : M} {y y' : N} {v : w ⟶ w'}
    {P : w' ⟶ x ⊙ᵣ a} {P₁ : w ⟶ x ⊙ᵣ 𝟙_ _} (hP : v ≫ P = P₁ ≫ x ⊴ᵣ t) (g : a ⊙ₗ y ⟶ y') :
    (F.map v).app y ≫ (F.map P).app y ≫ ((vectBalanced hM hN hF).balancing x a y).hom ≫
        (F.obj x).map g =
      (F.map (P₁ ≫ (ρᵣ x).hom)).app y ≫ (F.obj x).map ((λₗ y).inv ≫ t ⊵ₗ y ≫ g) := by
  rw [← NatTrans.comp_app_assoc, ← F.map_comp, hP, F.map_comp, NatTrans.comp_app, Category.assoc,
    reassoc_of% (vectBalanced_naturality hM hN hF t x y), vectBalanced_unit, F.map_comp,
    NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]

include hM in
/-- A Deligne–Kelly product, balanced over the vector spaces, is a relative one. -/
theorem isRelativeDeligneKellyProduct_vectBalanced (h : IsDeligneKellyProduct k F) :
    IsRelativeDeligneKellyProduct k (vectBalanced hM hN hF) :=
  isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _ h hM fun hG _ _ h' =>
    natTrans_ext_at_tensorUnit (k := k) hG h'

end Balanced

/-- The balanced functor of a product. -/
def loopBalanced :
    TensorCat.BalancedFunctor k (BrTensCat.vect k).carrier C.carrier D.carrier E.carrier :=
  vectBalanced isCocontinuousLinear_loopRight isCocontinuousLinear_loopLeft
    T.isDeligneKellyProduct.isCocontinuousBilinear

/-- The balancing at the unit is that of the unitors. -/
theorem loopBalanced_unit (c : C.carrier) (d : D.carrier) :
    ((loopBalanced T).balancing c (𝟙_ _) d).hom =
      T.functor.map ((ρᵣ c).hom ×ₘ (λₗ d).inv) :=
  (vectBalanced_unit _ _ _ c d).trans ((T.functor.map_comp _ _).symm.trans
    (congrArg T.functor.map (Prod.hom_ext (Category.comp_id _) (Category.id_comp _))))

/-- It is a relative Deligne–Kelly product. -/
theorem isRelativeDeligneKellyProduct_loopBalanced :
    IsRelativeDeligneKellyProduct k (loopBalanced T) :=
  isRelativeDeligneKellyProduct_vectBalanced _ _ _ T.isDeligneKellyProduct

section Crossings

/-- The crossing of a value of the central functor of `C` past `c₂`, inside a tensor product. -/
abbrev crossRight (a : (BrTensCat.vect k).carrier) (c₁ c₂ : C.carrier) :
    (c₁ ⊙ᵣ a) ⊗ c₂ ⟶ (c₁ ⊗ c₂) ⊙ᵣ a :=
  (α_ c₁ (C.right.obj a).1 c₂).hom ≫ c₁ ◁ ((C.right.obj a).2.β c₂).hom ≫
    (α_ c₁ c₂ (C.right.obj a).1).inv

set_option backward.isDefEq.respectTransparency false in
/-- The crossing is natural in the value. -/
theorem crossRight_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a')
    (c₁ c₂ : C.carrier) :
    (c₁ ⊴ᵣ t) ▷ c₂ ≫ crossRight a' c₁ c₂ = crossRight a c₁ c₂ ≫ (c₁ ⊗ c₂) ⊴ᵣ t := by
  change (c₁ ◁ (C.right.map t).f) ▷ c₂ ≫ _ = _ ≫ (c₁ ⊗ c₂) ◁ (C.right.map t).f
  simp only [crossRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, (C.right.map t).comm,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- The unitor of the right action by the vector spaces, out of the tensor product. -/
abbrev rightUnit' (c : C.carrier) :
    c ⊗ (C.right.obj (𝟙_ (BrTensCat.vect k).carrier)).1 ⟶ c :=
  (ρᵣ c : c ⊙ᵣ (𝟙_ (BrTensCat.vect k).carrier) ≅ c).hom

/-- The unitor of the left action by the vector spaces, out of the tensor product. -/
abbrev leftUnit' (d : D.carrier) :
    (D.left.obj (𝟙_ (BrTensCat.vect k).carrier)).1 ⊗ d ⟶ d :=
  (λₗ d : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ d ≅ d).hom

set_option backward.isDefEq.respectTransparency false in
/-- The unitor of the right action by the vector spaces. -/
theorem loopRight_unitor (c : C.carrier) :
    rightUnit' c =
      c ◁ (η C.right).f ≫ (ρ_ c).hom := by
  change _ ≫ _ = _
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The unitor of the left action by the vector spaces. -/
theorem loopLeft_unitor (d : D.carrier) :
    leftUnit' d =
      (η D.left).f ▷ d ≫ (λ_ d).hom := by
  change _ ≫ _ = _
  simp
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- At the unit the crossing is that of the unit object. -/
theorem crossRight_unit (c₁ c₂ : C.carrier) :
    crossRight (𝟙_ _) c₁ c₂ ≫ rightUnit' (c₁ ⊗ c₂) = rightUnit' c₁ ▷ c₂ := by
  rw [loopRight_unitor, loopRight_unitor]
  simp only [crossRight, Category.assoc]
  rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← (η C.right).comm c₂]
  change _ ≫ c₁ ◁ ((η C.right).f ▷ c₂ ≫ (λ_ c₂).hom ≫ (ρ_ c₂).inv) ≫ _ = _
  monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The right action at the unit, past the associator. -/
theorem associator_inv_unitor_right (c₁ c₂ : C.carrier) :
    (α_ c₁ c₂ _).inv ≫ rightUnit' (c₁ ⊗ c₂) = c₁ ◁ rightUnit' c₂ := by
  rw [loopRight_unitor, loopRight_unitor, ← associator_inv_naturality_right_assoc]
  monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The left action at the unit, past the associator. -/
theorem associator_unitor_left (d₁ d₂ : D.carrier) :
    (α_ _ d₁ d₂).hom ≫ leftUnit' (d₁ ⊗ d₂) = leftUnit' d₁ ▷ d₂ := by
  rw [loopLeft_unitor, loopLeft_unitor, ← associator_naturality_left_assoc]
  monoidal

set_option backward.isDefEq.respectTransparency false in
/-- The left action at the unit, past a crossing. -/
theorem crossLeft_unit (d₁ d₂ : D.carrier) :
    ((D.left.obj (𝟙_ _)).2.β d₁).hom ▷ d₂ ≫ (α_ d₁ (D.left.obj (𝟙_ _)).1 d₂).hom ≫
        d₁ ◁ leftUnit' d₂ =
      (α_ _ d₁ d₂).hom ≫ leftUnit' (d₁ ⊗ d₂) := by
  rw [associator_unitor_left, loopLeft_unitor, loopLeft_unitor, MonoidalCategory.whiskerLeft_comp,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← (η D.left).comm d₁]
  change ((η D.left).f ▷ d₁ ≫ (λ_ d₁).hom ≫ (ρ_ d₁).inv) ▷ d₂ ≫ _ = _
  monoidal

/-- The crossing of a value of the central functor of `D` past `d₁`, inside a tensor product. -/
abbrev crossLeft (a : (BrTensCat.vect k).carrier) (d₁ d₂ : D.carrier) :
    a ⊙ₗ (d₁ ⊗ d₂) ⟶ d₁ ⊗ (a ⊙ₗ d₂) :=
  (α_ (D.left.obj a).1 d₁ d₂).inv ≫ ((D.left.obj a).2.β d₁).hom ▷ d₂ ≫
    (α_ d₁ (D.left.obj a).1 d₂).hom

set_option backward.isDefEq.respectTransparency false in
/-- The crossing is natural in the value. -/
theorem crossLeft_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a')
    (d₁ d₂ : D.carrier) :
    (t ⊵ₗ (d₁ ⊗ d₂)) ≫ crossLeft a' d₁ d₂ = crossLeft a d₁ d₂ ≫ d₁ ◁ (t ⊵ₗ d₂) := by
  change (D.left.map t).f ▷ (d₁ ⊗ d₂) ≫ _ = _ ≫ d₁ ◁ (D.left.map t).f ▷ d₂
  simp only [crossLeft, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, (D.left.map t).comm,
    comp_whiskerRight_assoc, associator_naturality_middle]

set_option backward.isDefEq.respectTransparency false in
/-- At the unit the crossing is that of the unit object. -/
theorem crossLeft_unit' (d₁ d₂ : D.carrier) :
    crossLeft (𝟙_ _) d₁ d₂ ≫ d₁ ◁ leftUnit' d₂ = leftUnit' (d₁ ⊗ d₂) := by
  refine (cancel_epi (α_ (D.left.obj (𝟙_ _)).1 d₁ d₂).hom).1 ?_
  refine Eq.trans ?_ (crossLeft_unit d₁ d₂)
  simp only [crossLeft, Category.assoc, Iso.hom_inv_id_assoc]

end Crossings

/-- The balancing is natural in the vector space. -/
theorem loopBalanced_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a') (c : C.carrier)
    (d : D.carrier) :
    T.functor.map ((c ⊴ᵣ t) ×ₘ 𝟙 d) ≫ ((loopBalanced T).balancing c a' d).hom =
      ((loopBalanced T).balancing c a d).hom ≫ T.functor.map (𝟙 c ×ₘ (t ⊵ₗ d)) :=
  vectBalanced_naturality isCocontinuousLinear_loopRight isCocontinuousLinear_loopLeft
    T.isDeligneKellyProduct.isCocontinuousBilinear t c d

set_option backward.isDefEq.respectTransparency false in
/-- Moving a vector space from the first factor of the first pair. -/
theorem loopBalanced_tensor_left (c₁ c₂ : C.carrier) (a : (BrTensCat.vect k).carrier)
    (d₁ d₂ : D.carrier) :
    ((loopBalanced T).balancing c₁ a d₁).hom ▷ T.functor.obj (c₂, d₂) ≫
        μ T.functor (c₁, a ⊙ₗ d₁) (c₂, d₂) =
      μ T.functor (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        T.functor.map (crossRight a c₁ c₂ ×ₘ 𝟙 (d₁ ⊗ d₂)) ≫
          ((loopBalanced T).balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            T.functor.map (𝟙 (c₁ ⊗ c₂) ×ₘ (α_ (D.left.obj a).1 d₁ d₂).inv) := by
  have hG := isCocontinuousLinear_iff.1
    (((isCocontinuousLinear_loopRight c₁).comp k
      (T.isDeligneKellyProduct.isCocontinuousBilinear.2 d₁)).comp k
        (E.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (T.functor.obj (c₂, d₂))))
  refine Canon.CocontinuousModule.hom_ext_of_points hG (V := a) fun
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) => ?_
  change T.functor.map ((c₁ ⊴ᵣ t) ×ₘ 𝟙 d₁) ▷ T.functor.obj (c₂, d₂) ≫ _ =
    T.functor.map ((c₁ ⊴ᵣ t) ×ₘ 𝟙 d₁) ▷ T.functor.obj (c₂, d₂) ≫ _
  have e : ((c₁ ⊴ᵣ t) ×ₘ 𝟙 d₁ : (c₁ ⊙ᵣ 𝟙_ _, d₁) ⟶ (c₁ ⊙ᵣ a, d₁)) ▷ (c₂, d₂) ≫
      (crossRight a c₁ c₂ ×ₘ 𝟙 (d₁ ⊗ d₂)) =
        (crossRight (𝟙_ _) c₁ c₂ ×ₘ 𝟙 (d₁ ⊗ d₂)) ≫
          (((c₁ ⊗ c₂) ⊴ᵣ t) ×ₘ 𝟙 (d₁ ⊗ d₂)) :=
    Prod.hom_ext (crossRight_naturality t c₁ c₂)
      (congrArg (· ≫ _) (id_whiskerRight d₁ d₂))
  rw [μ_natural_left_assoc, ← T.functor.map_comp_assoc, e, T.functor.map_comp_assoc,
    reassoc_of% (loopBalanced_naturality T t (c₁ ⊗ c₂) (d₁ ⊗ d₂)), loopBalanced_unit,
    ← comp_whiskerRight_assoc, loopBalanced_naturality, loopBalanced_unit, ← T.functor.map_comp,
    μ_natural_left, ← T.functor.map_comp, ← T.functor.map_comp, ← T.functor.map_comp]
  refine congrArg (μ T.functor (c₁ ⊙ᵣ 𝟙_ (BrTensCat.vect k).carrier, d₁) (c₂, d₂) ≫
    T.functor.map ·) (Prod.hom_ext ?_ ?_)
  · change ((ρᵣ c₁).hom ≫ 𝟙 c₁) ▷ c₂ = crossRight _ c₁ c₂ ≫ (ρᵣ (c₁ ⊗ c₂)).hom ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
    exact (crossRight_unit c₁ c₂).symm
  · change ((λₗ d₁).inv ≫ t ⊵ₗ d₁) ▷ d₂ =
      𝟙 (d₁ ⊗ d₂) ≫ (λₗ (d₁ ⊗ d₂)).inv ≫ (t ⊵ₗ (d₁ ⊗ d₂) : _ ⟶ _) ≫
        (α_ (D.left.obj a).1 d₁ d₂).inv
    rw [Category.id_comp, comp_whiskerRight, Iso.eq_inv_comp]
    change _ = (D.left.map t).f ▷ (d₁ ⊗ d₂) ≫ _
    rw [associator_inv_naturality_left]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((D.left.map t).f ▷ d₁) ▷ d₂) ?_)
    refine (cancel_epi (α_ (D.left.obj (𝟙_ _)).1 d₁ d₂).hom).1 ?_
    refine Eq.trans ?_ (Iso.hom_inv_id _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (associator_unitor_left d₁ d₂)).trans ((comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ d₂) (Iso.hom_inv_id _)).trans (id_whiskerRight _ _))))

set_option backward.isDefEq.respectTransparency false in
/-- Moving a vector space from the first factor of the second pair. -/
theorem loopBalanced_tensor_right (c₁ c₂ : C.carrier) (a : (BrTensCat.vect k).carrier)
    (d₁ d₂ : D.carrier) :
    T.functor.obj (c₁, d₁) ◁ ((loopBalanced T).balancing c₂ a d₂).hom ≫
        μ T.functor (c₁, d₁) (c₂, a ⊙ₗ d₂) =
      μ T.functor (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
        T.functor.map ((α_ c₁ c₂ (C.right.obj a).1).inv ×ₘ 𝟙 (d₁ ⊗ d₂)) ≫
          ((loopBalanced T).balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            T.functor.map (𝟙 (c₁ ⊗ c₂) ×ₘ crossLeft a d₁ d₂) := by
  have hG := isCocontinuousLinear_iff.1
    (((isCocontinuousLinear_loopRight c₂).comp k
      (T.isDeligneKellyProduct.isCocontinuousBilinear.2 d₂)).comp k
        (E.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 (T.functor.obj (c₁, d₁))))
  refine Canon.CocontinuousModule.hom_ext_of_points hG (V := a) fun
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) => ?_
  change T.functor.obj (c₁, d₁) ◁ T.functor.map ((c₂ ⊴ᵣ t) ×ₘ 𝟙 d₂) ≫ _ =
    T.functor.obj (c₁, d₁) ◁ T.functor.map ((c₂ ⊴ᵣ t) ×ₘ 𝟙 d₂) ≫ _
  have e : (c₁, d₁) ◁ ((c₂ ⊴ᵣ t) ×ₘ 𝟙 d₂ : (c₂ ⊙ᵣ 𝟙_ _, d₂) ⟶ (c₂ ⊙ᵣ a, d₂)) ≫
      ((α_ c₁ c₂ (C.right.obj a).1).inv ×ₘ 𝟙 (d₁ ⊗ d₂)) =
        ((α_ c₁ c₂ (C.right.obj (𝟙_ _)).1).inv ×ₘ 𝟙 (d₁ ⊗ d₂)) ≫
          (((c₁ ⊗ c₂) ⊴ᵣ t) ×ₘ 𝟙 (d₁ ⊗ d₂)) :=
    Prod.hom_ext (associator_inv_naturality_right c₁ c₂ (C.right.map t).f)
      (congrArg (· ≫ _) (whiskerLeft_id d₁ d₂))
  rw [μ_natural_right_assoc, ← T.functor.map_comp_assoc, e, T.functor.map_comp_assoc,
    reassoc_of% (loopBalanced_naturality T t (c₁ ⊗ c₂) (d₁ ⊗ d₂)), loopBalanced_unit,
    ← MonoidalCategory.whiskerLeft_comp_assoc, loopBalanced_naturality, loopBalanced_unit,
    ← T.functor.map_comp, μ_natural_right, ← T.functor.map_comp, ← T.functor.map_comp,
    ← T.functor.map_comp]
  refine congrArg (μ T.functor (c₁, d₁) (c₂ ⊙ᵣ 𝟙_ (BrTensCat.vect k).carrier, d₂) ≫
    T.functor.map ·) (Prod.hom_ext ?_ ?_)
  · change c₁ ◁ (rightUnit' c₂ ≫ 𝟙 c₂) =
      (α_ c₁ c₂ (C.right.obj (𝟙_ _)).1).inv ≫ rightUnit' (c₁ ⊗ c₂) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
    exact (associator_inv_unitor_right c₁ c₂).symm
  · change d₁ ◁ ((λₗ d₂).inv ≫ t ⊵ₗ d₂) =
      𝟙 (d₁ ⊗ d₂) ≫ (λₗ (d₁ ⊗ d₂)).inv ≫ (t ⊵ₗ (d₁ ⊗ d₂) : _ ⟶ _) ≫ crossLeft a d₁ d₂
    rw [Category.id_comp, MonoidalCategory.whiskerLeft_comp, Iso.eq_inv_comp,
      crossLeft_naturality]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d₁ ◁ (t ⊵ₗ d₂)) ?_)
    refine (cancel_mono (whiskerLeftIso d₁ (λₗ d₂)).hom).1 ?_
    refine Eq.trans ?_ (crossLeft_unit' d₁ d₂).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (whiskerLeft_inv_hom d₁ (λₗ d₂))).trans (Category.comp_id _))

section CentralIso

attribute [local instance] loopMonoidal

/-- The pair of central objects of the outer factors, sent to the product. -/
abbrev outerFunctor : Pairs k ⥤ E.carrier :=
  ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
    Functor.uncurry.obj (Functor.curry.obj T.functor)

/-- It is cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_outerFunctor :
    IsCocontinuousBilinear k (Functor.curry.obj (outerFunctor T)) :=
  IsCocontinuousBilinear.of_iso
    (T := (C.left ⋙ Center.forget C.carrier) ⋙ Functor.curry.obj T.functor ⋙
      (Functor.whiskeringLeft _ _ _).obj (D.right ⋙ Center.forget D.carrier))
    (NatIso.ofComponents
      (fun a => NatIso.ofComponents (fun b => Iso.refl _) fun {b b'} g => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (uncurry_curry_map T _).symm
        exact congrArg T.functor.map (Prod.hom_ext (by
          change 𝟙 _ = (C.left.map (𝟙 a)).f
          rw [CategoryTheory.Functor.map_id, Center.id_f]) rfl))
      fun {a a'} f => by
        ext b
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        refine Eq.trans ?_ (uncurry_curry_map T _).symm
        exact congrArg T.functor.map (Prod.hom_ext rfl (by
          change 𝟙 _ = (D.right.map (𝟙 b)).f
          rw [CategoryTheory.Functor.map_id, Center.id_f])))
    ⟨fun a => D.isCocontinuousLinear_right_forget.comp k
        (T.isDeligneKellyProduct.isCocontinuousBilinear.1 (C.left.obj a).1),
      fun b => (PrTensorLemmas.isCocontinuousLinear_left_forget C).comp k
        (T.isDeligneKellyProduct.isCocontinuousBilinear.2 (D.right.obj b).1)⟩

variable {W : TensCat k}

/-- Tensoring a functor on pairs on the right keeps it cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_tensorRight {F : Pairs k ⥤ W.carrier}
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) (X : W.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (F ⋙ tensorRight X)) :=
  ⟨fun a => (hF.1 a).comp k (W.isPrTensor.isCocontinuousBilinear_curriedTensor.2 X),
    fun b => (hF.2 b).comp k (W.isPrTensor.isCocontinuousBilinear_curriedTensor.2 X)⟩

/-- Tensoring a functor on pairs on the left keeps it cocontinuous linear in each variable. -/
theorem isCocontinuousBilinear_tensorLeft {F : Pairs k ⥤ W.carrier}
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) (X : W.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (F ⋙ tensorLeft X)) :=
  ⟨fun a => (hF.1 a).comp k (W.isPrTensor.isCocontinuousBilinear_curriedTensor.1 X),
    fun b => (hF.2 b).comp k (W.isPrTensor.isCocontinuousBilinear_curriedTensor.1 X)⟩

/-- A transformation of monoidal functors on pairs of vector spaces that respects the units is
monoidal. -/
theorem isMonoidal_of_unit {F G : Pairs k ⥤ W.carrier} [F.Monoidal] [G.Monoidal]
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) (θ : F ⟶ G)
    (h : θ.app (𝟙_ (Pairs k)) = η F ≫ ε G) : NatTrans.IsMonoidal θ := by
  have h₁ : μ F (𝟙_ _) (𝟙_ _) ≫ θ.app (𝟙_ (Pairs k) ⊗ 𝟙_ (Pairs k)) =
      (θ.app (𝟙_ _) ⊗ₘ θ.app (𝟙_ _)) ≫ μ G (𝟙_ _) (𝟙_ _) := by
    have n := θ.naturality (λ_ (𝟙_ (Pairs k))).hom
    rw [← cancel_mono (G.map (λ_ (𝟙_ (Pairs k))).hom), Category.assoc, ← n, h, Category.assoc,
      ← Category.assoc (μ F _ _), ← tensorHom_comp_tensorHom, Category.assoc]
    have e₁ : μ F (𝟙_ _) (𝟙_ _) ≫ F.map (λ_ (𝟙_ (Pairs k))).hom =
        η F ▷ _ ≫ (λ_ _).hom := by
      rw [← cancel_epi (ε F ▷ F.obj (𝟙_ _)), ← Functor.LaxMonoidal.left_unitality,
        ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp]
    rw [reassoc_of% e₁, tensorHom_def' (ε G), Category.assoc, Category.assoc,
      ← Functor.LaxMonoidal.left_unitality, leftUnitor_naturality, tensorHom_def_assoc,
      leftUnitor_naturality_assoc]
  have h₂ : ∀ q : Pairs k, μ F (𝟙_ _) q ≫ θ.app (𝟙_ _ ⊗ q) =
      (θ.app (𝟙_ _) ⊗ₘ θ.app q) ≫ μ G (𝟙_ _) q := fun q => by
    let a : F ⋙ tensorLeft (F.obj (𝟙_ _)) ⟶ tensorLeft (𝟙_ (Pairs k)) ⋙ G :=
      { app := fun q => μ F (𝟙_ _) q ≫ θ.app (𝟙_ _ ⊗ q)
        naturality := fun q q' f => by
          change F.obj (𝟙_ _) ◁ F.map f ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (𝟙_ _ ◁ f)
          rw [μ_natural_right_assoc, Category.assoc, θ.naturality] }
    let b : F ⋙ tensorLeft (F.obj (𝟙_ _)) ⟶ tensorLeft (𝟙_ (Pairs k)) ⋙ G :=
      { app := fun q => (θ.app (𝟙_ _) ⊗ₘ θ.app q) ≫ μ G (𝟙_ _) q
        naturality := fun q q' f => by
          change F.obj (𝟙_ _) ◁ F.map f ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (𝟙_ _ ◁ f)
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, θ.naturality, Category.id_comp,
            Category.assoc, ← μ_natural_right, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
            Category.comp_id] }
    exact congrArg (fun t => t.app q)
      (pairUnit_ext (isCocontinuousBilinear_tensorLeft hF _) (α := a) (β := b) h₁)
  refine ⟨by rw [h, Functor.Monoidal.ε_η_assoc], fun p q => ?_⟩
  let a : F ⋙ tensorRight (F.obj q) ⟶ tensorRight q ⋙ G :=
    { app := fun p => μ F p q ≫ θ.app (p ⊗ q)
      naturality := fun p p' f => by
        change F.map f ▷ F.obj q ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (f ▷ q)
        rw [μ_natural_left_assoc, Category.assoc, θ.naturality] }
  let b : F ⋙ tensorRight (F.obj q) ⟶ tensorRight q ⋙ G :=
    { app := fun p => (θ.app p ⊗ₘ θ.app q) ≫ μ G p q
      naturality := fun p p' f => by
        change F.map f ▷ F.obj q ≫ _ ≫ _ = (_ ≫ _) ≫ G.map (f ▷ q)
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, θ.naturality, Category.id_comp,
          Category.assoc, ← μ_natural_left, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id] }
  exact congrArg (fun t => t.app p)
    (pairUnit_ext (isCocontinuousBilinear_tensorRight hF _) (α := a) (β := b) (h₂ q))

/-- The central objects of the outer factors are those of the product. -/
theorem exists_outerCentralIso :
    ∃ θ : outerFunctor T ≅ E.functor ⋙ Center.forget E.carrier,
      θ.hom.app (𝟙_ (Pairs k)) =
        η (outerFunctor T) ≫ ε (E.functor ⋙ Center.forget E.carrier) :=
  have := E.toTensCat.isPrTensor.locallyPresentable
  exists_iso_pairs (isCocontinuousBilinear_outerFunctor T) E.isCocontinuousBilinear
    ((Functor.Monoidal.εIso (outerFunctor T)).symm ≪≫
      Functor.Monoidal.εIso (E.functor ⋙ Center.forget E.carrier))

/-- The counit of the outer functor. -/
theorem η_outerFunctor :
    η (outerFunctor T) =
      T.functor.map ((η C.left).f ×ₘ (η D.right).f) ≫ η T.functor := by
  change (Functor.uncurry.obj (Functor.curry.obj T.functor)).map
    (η ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier))) ≫
      η T.functor = _
  rw [uncurry_curry_map]
  refine congrArg (fun f => T.functor.map f ≫ η T.functor) (Prod.hom_ext ?_ ?_)
  · exact Category.comp_id _
  · exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- Half-braidings of the product are the pairs of those of the factors. -/
theorem halfBraiding_centralIso (θ : outerFunctor T ⟶ E.functor ⋙ Center.forget E.carrier)
    (h : θ.app (𝟙_ (Pairs k)) =
      η (outerFunctor T) ≫ ε (E.functor ⋙ Center.forget E.carrier))
    (p : Pairs k) (c : C.carrier) (d : D.carrier) :
    θ.app p ▷ T.functor.obj (c, d) ≫ ((E.functor.obj p).2.β (T.functor.obj (c, d))).hom =
      μ T.functor ((C.left.obj p.1).1, (D.right.obj p.2).1) (c, d) ≫
        T.functor.map (((C.left.obj p.1).2.β c).hom ×ₘ ((D.right.obj p.2).2.β d).hom) ≫
          δ T.functor (c, d) ((C.left.obj p.1).1, (D.right.obj p.2).1) ≫
            T.functor.obj (c, d) ◁ θ.app p := by
  let X := T.functor.obj (c, d)
  let a : outerFunctor T ⋙ tensorRight X ⟶
      (E.functor ⋙ Center.forget E.carrier) ⋙ tensorLeft X :=
    { app := fun p => θ.app p ▷ X ≫ ((E.functor.obj p).2.β X).hom
      naturality := fun p p' f => by
        change (outerFunctor T).map f ▷ X ≫ _ = (_ ≫ _) ≫ X ◁ (E.functor.map f).f
        rw [← comp_whiskerRight_assoc, θ.naturality, comp_whiskerRight_assoc, Category.assoc]
        exact congrArg (θ.app p ▷ X ≫ ·) ((E.functor.map f).comm X) }
  let b : outerFunctor T ⋙ tensorRight X ⟶
      (E.functor ⋙ Center.forget E.carrier) ⋙ tensorLeft X :=
    { app := fun p => μ T.functor ((C.left.obj p.1).1, (D.right.obj p.2).1) (c, d) ≫
        T.functor.map (((C.left.obj p.1).2.β c).hom ×ₘ ((D.right.obj p.2).2.β d).hom) ≫
          δ T.functor (c, d) ((C.left.obj p.1).1, (D.right.obj p.2).1) ≫ X ◁ θ.app p
      naturality := fun p p' f => by
        change (outerFunctor T).map f ▷ X ≫ _ = (_ ≫ _) ≫ X ◁ (E.functor ⋙ _).map f
        have e : ((C.left.map f.1).f ×ₘ (D.right.map f.2).f) ▷ (c, d) ≫
            (((C.left.obj p'.1).2.β c).hom ×ₘ ((D.right.obj p'.2).2.β d).hom) =
          (((C.left.obj p.1).2.β c).hom ×ₘ ((D.right.obj p.2).2.β d).hom) ≫
            (c, d) ◁ ((C.left.map f.1).f ×ₘ (D.right.map f.2).f) :=
          Prod.hom_ext ((C.left.map f.1).comm c) ((D.right.map f.2).comm d)
        have m : (outerFunctor T).map f =
            T.functor.map ((C.left.map f.1).f ×ₘ (D.right.map f.2).f) := uncurry_curry_map T _
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp, ← θ.naturality, MonoidalCategory.whiskerLeft_comp,
          m, μ_natural_left_assoc, ← T.functor.map_comp_assoc, e, T.functor.map_comp_assoc,
          δ_natural_right_assoc] }
  refine congrArg (fun t => t.app p) (pairUnit_ext (isCocontinuousBilinear_tensorRight
    (isCocontinuousBilinear_outerFunctor T) X) (α := a) (β := b) ?_)
  let uC : (C.left.obj (𝟙_ _)).1 ⟶ 𝟙_ C.carrier := (η C.left).f
  let uD : (D.right.obj (𝟙_ _)).1 ⟶ 𝟙_ D.carrier := (η D.right).f
  have eC : ((C.left.obj (𝟙_ _)).2.β c).hom ≫ c ◁ uC = uC ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv :=
    ((η C.left).comm c).symm
  have eD : ((D.right.obj (𝟙_ _)).2.β d).hom ≫ d ◁ uD = uD ▷ d ≫ (λ_ d).hom ≫ (ρ_ d).inv :=
    ((η D.right).comm d).symm
  have eT : (((C.left.obj (𝟙_ _)).2.β c).hom ×ₘ ((D.right.obj (𝟙_ _)).2.β d).hom) ≫
      (c, d) ◁ (uC ×ₘ uD) = (uC ×ₘ uD) ▷ (c, d) ≫ (λ_ (c, d)).hom ≫ (ρ_ (c, d)).inv :=
    Prod.hom_ext eC eD
  have elu : μ T.functor (𝟙_ _) (c, d) ≫ T.functor.map (λ_ (c, d)).hom =
      η T.functor ▷ X ≫ (λ_ X).hom := by
    rw [← cancel_epi (ε T.functor ▷ X), ← Functor.LaxMonoidal.left_unitality,
      ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp]
  have eru : T.functor.map (ρ_ (c, d)).inv ≫ δ T.functor (c, d) (𝟙_ _) ≫ X ◁ η T.functor =
      (ρ_ X).inv := (Functor.OplaxMonoidal.right_unitality T.functor (c, d)).symm
  change θ.app (𝟙_ (Pairs k)) ▷ X ≫ ((E.functor.obj (𝟙_ (Pairs k))).2.β X).hom =
    μ T.functor ((C.left.obj (𝟙_ _)).1, (D.right.obj (𝟙_ _)).1) (c, d) ≫
      T.functor.map (((C.left.obj (𝟙_ _)).2.β c).hom ×ₘ ((D.right.obj (𝟙_ _)).2.β d).hom) ≫
        δ T.functor (c, d) ((C.left.obj (𝟙_ _)).1, (D.right.obj (𝟙_ _)).1) ≫
          X ◁ θ.app (𝟙_ (Pairs k))
  have hε : ε (E.functor ⋙ Center.forget E.carrier) = (ε E.functor).f := Category.id_comp _
  have hc : (ε E.functor).f ▷ X ≫ ((E.functor.obj (𝟙_ (Pairs k))).2.β X).hom =
      ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ (ε E.functor).f := (ε E.functor).comm X
  rw [h, η_outerFunctor, hε]
  change (((T.functor.map (uC ×ₘ uD) ≫ η T.functor) ≫ (ε E.functor).f) ▷ X) ≫ _ =
    _ ≫ _ ≫ _ ≫ X ◁ ((T.functor.map (uC ×ₘ uD) ≫ η T.functor) ≫ (ε E.functor).f)
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hc, δ_natural_right_assoc, ← T.functor.map_comp_assoc, eT, T.functor.map_comp_assoc,
    ← μ_natural_left_assoc, T.functor.map_comp_assoc, Category.assoc]
  erw [reassoc_of% elu, reassoc_of% eru]

/-- A loop of the vector spaces whose tensor category is a product is the composite. -/
def loopComposite : CentralAlg.Composite C D E :=
  { balanced := loopBalanced T
    isRelativeDeligneKellyProduct := isRelativeDeligneKellyProduct_loopBalanced T
    monoidal := loopMonoidal T
    balancing_tensor_left := fun c₁ c₂ a d₁ d₂ => by
      erw [uncurry_curry_map, uncurry_curry_map]
      exact loopBalanced_tensor_left T c₁ c₂ a d₁ d₂
    balancing_tensor_right := fun c₁ c₂ a d₁ d₂ => by
      erw [uncurry_curry_map, uncurry_curry_map]
      exact loopBalanced_tensor_right T c₁ c₂ a d₁ d₂
    centralIso := (exists_outerCentralIso T).choose
    centralIso_isMonoidal :=
      isMonoidal_of_unit (isCocontinuousBilinear_outerFunctor T) _
        (exists_outerCentralIso T).choose_spec
    centralIso_halfBraiding := fun p c d => by
      erw [uncurry_curry_map]
      exact halfBraiding_centralIso T _ (exists_outerCentralIso T).choose_spec p c d }

end CentralIso

end BraidedDualizability.AdjointOne

end
