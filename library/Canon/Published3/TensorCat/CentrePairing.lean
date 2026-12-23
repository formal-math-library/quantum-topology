import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.Links3.TensorCat.ProductCentre
import Canon.Lemmas.PrTensor.ImageHalfBraiding

/-!
# From the Drinfeld centres of two tensor categories to the centre of their product

Let the tensor category `E` be a Deligne–Kelly product `C ⊠ D` of tensor categories.  An object
`z` of the Drinfeld centre of `C` and an object `w` of that of `D` give the object `z ⊠ w` of the
Drinfeld centre of `E`: with `c ⊠ d` it is braided by the half-braidings of `z` with `c` and of
`w` with `d`.

## Main definition

* `Published3.centrePairing T`: the braided functor `Z(C) × Z(D) ⥤ Z(C ⊠ D)`, for a presentation
  `T` of the product.
-/

universe u v₁ v₂ u₁ u₂

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The componentwise braiding of the pairs of objects of two braided categories. -/
@[instance_reducible]
def pairBraiding (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
    (B : Type u₂) [Category.{v₂} B] [MonoidalCategory B] [BraidedCategory B] :
    BraidedCategory (A × B) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

attribute [local instance] pairBraiding

variable {k : Type u} [Field k] {C D E : TensCat k} (T : TensCat.Product C D E)

/-- The half-braiding of `z ⊠ w` in `C ⊠ D`, for central objects `z` of `C` and `w` of `D`: the
one that is the pair of the half-braidings of `z` and `w` on the objects `c ⊠ d`. -/
def boxHalfBraiding (Z : Center C.carrier × Center D.carrier) :
    HalfBraiding (T.functor.obj (Z.1.1, Z.2.1)) :=
  (T.exists_halfBraiding (TensorCat.prodHalfBraiding Z.1.2 Z.2.2)).choose

theorem boxHalfBraiding_app (Z : Center C.carrier × Center D.carrier)
    (y : C.carrier × D.carrier) :
    (boxHalfBraiding T Z).β (T.functor.obj y) =
      TensorCat.imageHalfBraiding T.functor (TensorCat.prodHalfBraiding Z.1.2 Z.2.2) y :=
  (T.exists_halfBraiding (TensorCat.prodHalfBraiding Z.1.2 Z.2.2)).choose_spec y

/-- The functor `(z, w) ↦ z ⊠ w` of central objects. -/
def boxFunctor : Center C.carrier × Center D.carrier ⥤ Center E.carrier :=
  Center.liftFunctor ((Center.forget C.carrier).prod (Center.forget D.carrier) ⋙ T.functor)
    (boxHalfBraiding T) fun {Z W} f q => T.comm_of_app _ _ _ (fun y => by
      rw [boxHalfBraiding_app, boxHalfBraiding_app]
      exact TensorCat.imageHalfBraiding_comm T.functor _ _
        (Prod.mkHom f.1.f f.2.f) (fun x => Prod.hom_ext (f.1.comm x.1) (f.2.comm x.2)) y) q

private abbrev pairCentre (Z : Center C.carrier × Center D.carrier) :
    Center (C.carrier × D.carrier) :=
  ⟨(Z.1.1, Z.2.1), TensorCat.prodHalfBraiding Z.1.2 Z.2.2⟩

private theorem boxHalfBraiding_μ (Z W : Center C.carrier × Center D.carrier) (q : E.carrier) :
    μ T.functor (Z.1.1, Z.2.1) (W.1.1, W.2.1) ▷ q ≫ ((boxHalfBraiding T (Z ⊗ W)).β q).hom =
      ((⟨_, boxHalfBraiding T Z⟩ ⊗ ⟨_, boxHalfBraiding T W⟩ : Center E.carrier).2.β q).hom ≫
        q ◁ μ T.functor (Z.1.1, Z.2.1) (W.1.1, W.2.1) := by
  refine T.comm_of_app _ (boxHalfBraiding T (Z ⊗ W)) _ (fun y => ?_) q
  have h := TensorCat.imageHalfBraiding_tensor' T.functor (pairCentre Z) (pairCentre W) y
  have e : (TensorCat.imageHalfBraiding T.functor (pairCentre Z ⊗ pairCentre W).2 y).hom =
      ((boxHalfBraiding T (Z ⊗ W)).β (T.functor.obj y)).hom := by
    rw [boxHalfBraiding_app]
    rfl
  rw [e] at h
  refine h.trans ?_
  rw [← boxHalfBraiding_app T, ← boxHalfBraiding_app T]
  rfl

private theorem boxHalfBraiding_ε (q : E.carrier) :
    ε T.functor ▷ q ≫ ((boxHalfBraiding T (𝟙_ _)).β q).hom =
      ((𝟙_ (Center E.carrier)).2.β q).hom ≫ q ◁ ε T.functor := by
  refine T.comm_of_app _ (boxHalfBraiding T (𝟙_ _)) _ (fun y => ?_) q
  have h := TensorCat.imageHalfBraiding_unit T.functor y
  have e : (TensorCat.imageHalfBraiding T.functor (𝟙_ (Center (C.carrier × D.carrier))).2 y).hom =
      ((boxHalfBraiding T (𝟙_ _)).β (T.functor.obj y)).hom := by
    rw [boxHalfBraiding_app]
    rfl
  rw [e] at h
  exact h

private theorem ε_forget :
    ε ((Center.forget C.carrier).prod (Center.forget D.carrier) ⋙ T.functor) = ε T.functor :=
  (congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _)

private theorem μ_forget (Z W : Center C.carrier × Center D.carrier) :
    μ ((Center.forget C.carrier).prod (Center.forget D.carrier) ⋙ T.functor) Z W =
      μ T.functor (Z.1.1, Z.2.1) (W.1.1, W.2.1) :=
  (congrArg (μ T.functor _ _ ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _)

/-- The functor `(z, w) ↦ z ⊠ w` of central objects is monoidal, with the structure of `T`. -/
instance boxFunctorMonoidal : (boxFunctor T).Monoidal :=
  Center.liftFunctorMonoidal _ _ (fun f q => ((boxFunctor T).map f).comm q)
    (fun q => by rw [ε_forget]; exact boxHalfBraiding_ε T q)
    (fun Z W q => by rw [μ_forget]; exact boxHalfBraiding_μ T Z W q)

/-- The monoidal structure of `(z, w) ↦ z ⊠ w` on central objects is that of `T`. -/
theorem boxFunctor_μ (Z W : Center C.carrier × Center D.carrier) :
    (μ (boxFunctor T) Z W).f = μ T.functor (Z.1.1, Z.2.1) (W.1.1, W.2.1) :=
  μ_forget T Z W

/-- The functor `(z, w) ↦ z ⊠ w` of central objects is braided. -/
instance boxFunctorBraided : (boxFunctor T).Braided where
  braided Z W := by
    apply Center.ext
    have h : μ T.functor (Z.1.1, Z.2.1) (W.1.1, W.2.1) ≫
          T.functor.map (Prod.mkHom (Z.1.2.β W.1.1).hom (Z.2.2.β W.2.1).hom) =
        ((boxHalfBraiding T Z).β (T.functor.obj (W.1.1, W.2.1))).hom ≫
          μ T.functor (W.1.1, W.2.1) (Z.1.1, Z.2.1) := by
      rw [boxHalfBraiding_app, TensorCat.imageHalfBraiding_hom, Category.assoc, Category.assoc,
        Functor.Monoidal.δ_μ, Category.comp_id]
      rfl
    exact (congrArg (· ≫ _) (boxFunctor_μ T Z W)).trans
      (h.trans (congrArg (_ ≫ ·) (boxFunctor_μ T W Z)).symm)

/-- The braided tensor functor `(z, w) ↦ z ⊠ w` from the Drinfeld centres of the tensor categories
`C` and `D` to the **Drinfeld centre of their Deligne–Kelly product** `C ⊠ D`.  It is braided for
the componentwise braiding of pairs.

Convention: the functor is given on pairs of objects; on the product `Z(C) ⊠ Z(D)` of the source it is the functor that these pairs induce; that the latter is an equivalence is no part of the definition.
See more: brochier-jordan-snyder-dualizability p.43 -/
def centrePairing : BraidedFunctor (Center C.carrier × Center D.carrier) (Center E.carrier) where
  toFunctor := boxFunctor T

end Published3
