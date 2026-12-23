/-
The embedding of the Drinfeld centre of a finite tensor category in that of a Deligne product.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.Links2.DeligneCentre
import Canon.Lemmas.PrTensor.ImageHalfBraiding

/-!
# The centre of a factor in the centre of a Deligne product

Let `C ⊠ D` be the Deligne product of two finite tensor categories.  For an object `X` of the
Drinfeld centre of `C`, the object `X ⊠ 𝟙` has a half-braiding, that of `X` in the first factor.
This is a braided monoidal functor `Z(C) ⥤ Z(C ⊠ D)`.

## Main definitions

* `Published2.DeligneCentre.halfBraiding T X`: the half-braiding of `X ⊠ 𝟙`.
* `Published2.DeligneCentre.embedding T`: the braided monoidal functor `Z(C) ⥤ Z(C ⊠ D)`.
-/

noncomputable section

namespace Published2.DeligneCentre

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k}
  (T : FinTensorCat.Product C D E)

/-- The half-braiding on `X ⊠ 𝟙` with prescribed values at the objects `U ⊠ V` exists. -/
private theorem exists_halfBraiding_unit (X : DrinfeldCenter C.carrier) :
    ∃ b : HalfBraiding (T.functor.obj ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier)),
      ∀ U V, (b.β (T.functor.obj (U, V))).hom =
        μ T.functor ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) (U, V) ≫
          T.functor.map (Prod.mkHom (X.halfBraiding U).hom ((λ_ V).hom ≫ (ρ_ V).inv)) ≫
            δ T.functor (U, V) ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) := by
  let b : HalfBraiding ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) :=
    { β := fun p => Iso.prod (X.halfBraiding p.1) (λ_ p.2 ≪≫ (ρ_ p.2).symm)
      monoidal := fun p q => Prod.ext (X.2.monoidal p.1 q.1) (by simp)
      naturality := fun f => Prod.ext (X.2.naturality f.1) (by simp) }
  obtain ⟨c, hc⟩ := exists_halfBraiding T b
  exact ⟨c, fun U V => hc (U, V)⟩

/-- The **half-braiding of `X ⊠ 𝟙`** in a Deligne product `C ⊠ D` of finite tensor categories, for
an object `X` of the Drinfeld centre of `C`.  It is the only half-braiding whose value at the object
`U ⊠ V` is the half-braiding of `X` at `U` in the first factor and `𝟙 ⊗ V ≅ V ≅ V ⊗ 𝟙` in the
second.

See more: kong-zheng-center-functor-fully p.16 -/
def halfBraiding (X : DrinfeldCenter C.carrier) :
    HalfBraiding (T.functor.obj ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier)) :=
  (exists_halfBraiding_unit T X).choose

private theorem halfBraiding_apply (X : DrinfeldCenter C.carrier) (p : C.carrier × D.carrier) :
    ((halfBraiding T X).β (T.functor.obj p)).hom =
      μ T.functor ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) p ≫
        T.functor.map (Prod.mkHom (X.halfBraiding p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv)) ≫
          δ T.functor p ((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier) :=
  (exists_halfBraiding_unit T X).choose_spec p.1 p.2

/-- The monoidal functor `X ↦ X ⊠ 𝟙` from the Drinfeld centre of `C` to `C ⊠ D`. -/
abbrev boxUnit : DrinfeldCenter C.carrier ⥤ E.carrier :=
  (DrinfeldCenter.forget C.carrier).prod' (𝟙_ (DrinfeldCenter C.carrier ⥤ D.carrier)) ⋙ T.functor

/-- The pair `(X, 𝟙)` as an object of the Drinfeld centre of `C × D`. -/
private abbrev pair (D : FinTensorCat.{w, v, u} k) (X : DrinfeldCenter C.carrier) :
    Center (C.carrier × D.carrier) :=
  ⟨((DrinfeldCenter.forget _).obj X, 𝟙_ D.carrier),
    prodHalfBraiding X.2 (𝟙_ (Center D.carrier)).2⟩

private theorem halfBraiding_eq_image (X : DrinfeldCenter C.carrier) (p : C.carrier × D.carrier) :
    ((halfBraiding T X).β (T.functor.obj p)).hom =
      (imageHalfBraiding T.functor (pair D X).2 p).hom :=
  halfBraiding_apply T X p

private theorem map_comm {X Y : DrinfeldCenter C.carrier} (f : X ⟶ Y) (U : E.carrier) :
    (boxUnit T).map f ▷ U ≫ ((halfBraiding T Y).β U).hom =
      ((halfBraiding T X).β U).hom ≫ U ◁ (boxUnit T).map f := by
  refine comm_of_forall T (fun p => ?_) U
  rw [halfBraiding_eq_image, halfBraiding_eq_image]
  exact imageHalfBraiding_comm T.functor (pair D X).2 (pair D Y).2
    (Prod.mkHom ((DrinfeldCenter.forget _).map f) (𝟙 (𝟙_ D.carrier)))
    (fun q => Prod.ext (DrinfeldCenter.halfBraiding_comm f q.1)
      (Center.Hom.comm (𝟙 (𝟙_ (Center D.carrier))) q.2)) p

private theorem unit_comm (U : E.carrier) :
    ε (boxUnit T) ▷ U ≫ ((halfBraiding T (𝟙_ _)).β U).hom =
      ((𝟙_ (Center E.carrier)).2.β U).hom ≫ U ◁ ε (boxUnit T) := by
  refine comm_of_forall T (fun p => ?_) U
  have h : ε ((DrinfeldCenter.forget C.carrier).prod'
      (𝟙_ (DrinfeldCenter C.carrier ⥤ D.carrier))) = 𝟙 _ :=
    Prod.ext (Functor.prod'_ε_fst _ _) (Functor.prod'_ε_snd _ _)
  have e : ε (boxUnit T) = ε T.functor := by
    rw [Functor.LaxMonoidal.comp_ε, h]
    exact (congrArg (ε T.functor ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _)
  rw [halfBraiding_eq_image, e]
  exact imageHalfBraiding_unit T.functor p

private theorem μ_boxUnit (X Y : DrinfeldCenter C.carrier) :
    μ (boxUnit T) X Y =
      μ T.functor ((DrinfeldCenter.forget _).obj X, 𝟙_ _) ((DrinfeldCenter.forget _).obj Y, 𝟙_ _) ≫
        T.functor.map (Prod.mkHom (𝟙 _) (λ_ _).hom) := by
  rw [Functor.LaxMonoidal.comp_μ]
  congr 2
  exact Prod.ext (Functor.prod'_μ_fst _ _ _ _) (Functor.prod'_μ_snd _ _ _ _)

private theorem tensor_comm (X Y : DrinfeldCenter C.carrier) (U : E.carrier) :
    μ (boxUnit T) X Y ▷ U ≫ ((halfBraiding T (X ⊗ Y)).β U).hom =
      ((⟨_, halfBraiding T X⟩ ⊗ ⟨_, halfBraiding T Y⟩ : Center E.carrier).2.β U).hom ≫
        U ◁ μ (boxUnit T) X Y := by
  refine comm_of_forall T (fun p => ?_) U
  rw [μ_boxUnit]
  refine comp_comm (b := (imageHalfBraiding T.functor (pair D X ⊗ pair D Y).2 p).hom) ?_ ?_
  · refine (imageHalfBraiding_tensor' T.functor (pair D X) (pair D Y) p).trans ?_
    rw [← halfBraiding_eq_image, ← halfBraiding_eq_image]
    rfl
  · rw [halfBraiding_eq_image]
    refine imageHalfBraiding_comm T.functor (pair D X ⊗ pair D Y).2 (pair D (X ⊗ Y)).2
      (Prod.mkHom (𝟙 _) (λ_ _).hom) (fun q => Prod.ext ?_ ?_) p
    · exact DrinfeldCenter.halfBraiding_comm (𝟙 (X ⊗ Y)) q.1
    · exact Center.Hom.comm (λ_ (𝟙_ (Center D.carrier))).hom q.2

private theorem braiding_comm (X Y : DrinfeldCenter C.carrier) :
    μ (boxUnit T) X Y ≫ (boxUnit T).map (β_ X Y).hom =
      ((halfBraiding T X).β ((boxUnit T).obj Y)).hom ≫ μ (boxUnit T) Y X := by
  have h := halfBraiding_apply T X ((DrinfeldCenter.forget _).obj Y, 𝟙_ D.carrier)
  refine Eq.trans ?_ (congrArg (· ≫ _) h).symm
  rw [μ_boxUnit, μ_boxUnit]
  refine μ_map_comm T.functor
    (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) ?_)
  change (λ_ _).hom ≫ 𝟙 _ = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (λ_ _).hom
  simp [unitors_equal]

/-- The **embedding of the Drinfeld centre** of `C` in the Drinfeld centre of a Deligne product
`C ⊠ D` of finite tensor categories: the braided monoidal functor that sends `X` to `X ⊠ 𝟙` with its
half-braiding.

See more: kong-zheng-center-functor-fully p.16 -/
def embedding : BraidedFunctor (DrinfeldCenter C.carrier) (DrinfeldCenter E.carrier) where
  toFunctor := Center.liftFunctor (boxUnit T) (halfBraiding T) (map_comm T)
  braided := Center.liftFunctorBraided (boxUnit T) (halfBraiding T) (map_comm T) (unit_comm T)
    (tensor_comm T) (braiding_comm T)

end Published2.DeligneCentre
