import Canon.Published3.Category.LinearTensor
import Canon.Lemmas.FurtherNotions.DeligneKellyGroupoid
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Tests for the universal property of the linear product of two linear categories.
-/

namespace Published3.LinearTensor

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- Value.  The canonical functor sends a pair of morphisms `f` and `g` to `f ⊗ g`, its value being
the composite of the values in one variable. -/
theorem pair_map_app_comp_map {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((pair k C D).map f).app Y ≫ ((pair k C D).obj X').map g =
      (f ⊗ₜ[k] g : (⟨X, Y⟩ : LinearTensor k C D) ⟶ ⟨X', Y'⟩) := by
  change LinearTensor.compₗ ⟨X, Y⟩ ⟨X', Y⟩ ⟨X', Y'⟩ (f ⊗ₜ 𝟙 Y) (𝟙 X' ⊗ₜ g) = _
  simp [LinearTensor.compₗ]

instance additive_pair_obj (X : C) : ((pair k C D).obj X).Additive where
  map_add {_ _} f g := TensorProduct.tmul_add (𝟙 X) f g

instance linear_pair_obj (X : C) : ((pair k C D).obj X).Linear k where
  map_smul f r := TensorProduct.tmul_smul r (𝟙 X) f

instance additive_pair_flip_obj (Y : D) : ((pair k C D).flip.obj Y).Additive where
  map_add {_ _} f g := TensorProduct.add_tmul f g (𝟙 Y)

instance linear_pair_flip_obj (Y : D) : ((pair k C D).flip.obj Y).Linear k where
  map_smul f r := (TensorProduct.smul_tmul' r f (𝟙 Y)).symm

variable (k C D) in
/-- The functor of two variables given by a functor on the linear product. -/
noncomputable abbrev restrict {E : Type u₃} [Category.{v₃} E] (G : LinearTensor k C D ⥤ E) : C ⥤ D ⥤ E :=
  pair k C D ⋙ (Functor.whiskeringRight D _ E).obj G

variable {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- Property.  A natural transformation between functors on the linear product is the one given by
its components. -/
theorem natTrans_app {F G : LinearTensor k C D ⥤ E} [F.Additive] [G.Additive] (τ : F ⟶ G) :
    natTrans (fun X => τ.app X) (fun _ _ => τ.naturality _) = τ := by
  ext X
  rfl

variable [Linear k E]

instance additive_restrict_obj (G : LinearTensor k C D ⥤ E) [G.Additive] (X : C) :
    ((restrict k C D G).obj X).Additive :=
  inferInstanceAs ((pair k C D).obj X ⋙ G).Additive

instance linear_restrict_obj (G : LinearTensor k C D ⥤ E) [G.Additive] [G.Linear k] (X : C) :
    ((restrict k C D G).obj X).Linear k :=
  inferInstanceAs (((pair k C D).obj X ⋙ G).Linear k)

instance additive_restrict_flip_obj (G : LinearTensor k C D ⥤ E) [G.Additive] (Y : D) :
    ((restrict k C D G).flip.obj Y).Additive :=
  inferInstanceAs ((pair k C D).flip.obj Y ⋙ G).Additive

instance linear_restrict_flip_obj (G : LinearTensor k C D ⥤ E) [G.Additive] [G.Linear k] (Y : D) :
    ((restrict k C D G).flip.obj Y).Linear k :=
  inferInstanceAs (((pair k C D).flip.obj Y ⋙ G).Linear k)

/-- Property.  The linear functor given by a bilinear functor `F` restricts to `F`. -/
theorem restrict_lift (F : C ⥤ D ⥤ E) [∀ X, (F.obj X).Additive] [∀ X, (F.obj X).Linear k]
    [∀ Y, (F.flip.obj Y).Additive] [∀ Y, (F.flip.obj Y).Linear k] :
    restrict k C D (lift F) = F := by
  have h (X : C) : (restrict k C D (lift F)).obj X = F.obj X :=
    Functor.hext (fun _ => rfl) fun Y Y' g =>
      heq_of_eq ((liftHom_tmul F (X := ⟨X, Y⟩) (Y := ⟨X, Y'⟩) (𝟙 X) g).trans (by simp))
  refine CategoryTheory.Functor.ext h fun X X' f => ?_
  ext Y
  refine (liftHom_tmul F (X := ⟨X, Y⟩) (Y := ⟨X', Y⟩) f (𝟙 Y)).trans ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact (congrArg ((F.map f).app Y ≫ ·) ((F.obj X').map_id Y)).trans (Category.id_comp _).symm

/-- Property.  Every linear functor on the linear product is the one given by its restriction to a
functor of two variables. -/
theorem lift_restrict (G : LinearTensor k C D ⥤ E) [G.Additive] [G.Linear k] :
    lift (restrict k C D G) = G :=
  Functor.hext (fun _ => rfl) fun X Y t => heq_of_eq (by
    refine TensorProduct.induction_on t ?_ (fun f g => ?_) fun t t' ht ht' => ?_
    · exact (lift (restrict k C D G)).map_zero _ _ |>.trans (G.map_zero _ _).symm
    · exact (G.map_comp _ _).symm.trans (congrArg G.map (pair_map_app_comp_map f g))
    · exact (lift (restrict k C D G)).map_add.trans
        ((congrArg₂ (· + ·) ht ht').trans G.map_add.symm))

/-- Property.  The canonical functor is the one used for the Deligne–Kelly product. -/
theorem pair_eq_linearTensorPair (k : Type u₁) [Field k] (M : Type (u₁ + 1)) [Category.{u₁} M]
    [Preadditive M] [Linear k M] (N : Type (u₁ + 1)) [Category.{u₁} N] [Preadditive N]
    [Linear k N] : pair k M N = FurtherNotions.DeligneKelly.linearTensorPair k M N :=
  rfl

/-- Example.  The tensor product of vector spaces is bilinear, and the linear functor that it gives
sends the pair of `ℚ²` and `ℚ³` to a space of dimension `6`. -/
theorem finrank_lift_curriedTensor :
    Module.finrank ℚ ((lift (k := ℚ) (curriedTensor (ModuleCat.{0} ℚ))).obj
      ⟨ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)⟩) = 6 := by
  change Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 6
  simp

/-- Non-example.  The functor `(X, Y) ↦ X` of two variables is not linear in the second one, and it
does not come from an additive functor on the linear product. -/
theorem not_exists_restrict_iso_const :
    ¬ ∃ G : LinearTensor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ, G.Additive ∧
      Nonempty (restrict ℚ _ _ G ≅ Functor.const (ModuleCat.{0} ℚ)) := by
  rintro ⟨G, _, ⟨e⟩⟩
  let Z : ModuleCat.{0} ℚ := ModuleCat.of ℚ PUnit
  let X : LinearTensor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) := ⟨ModuleCat.of ℚ ℚ, Z⟩
  have hZ : 𝟙 Z = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hX : 𝟙 X = 0 := (congrArg (𝟙 X.fst ⊗ₜ[ℚ] ·) hZ).trans (TensorProduct.tmul_zero _ _)
  have hG : 𝟙 (G.obj X) = 0 := by rw [← G.map_id, hX, G.map_zero]
  let i : G.obj X ≅ ModuleCat.of ℚ ℚ := (e.app (ModuleCat.of ℚ ℚ)).app Z
  have h : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    rw [← i.inv_hom_id, ← Category.id_comp i.hom, hG, Limits.zero_comp, Limits.comp_zero]
  exact one_ne_zero (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h)

end Published3.LinearTensor
