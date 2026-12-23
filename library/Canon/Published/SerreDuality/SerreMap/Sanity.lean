/-
Sanity checks for the Serre functor on morphisms.
-/
import Canon.Published.SerreDuality.SerreMap
import Canon.Published.SerreDuality.SerreTrace.Witnesses.VectorSpaces

/-!
# Sanity checks for the Serre functor on morphisms

* The morphism `S f` is determined by its defining equation, `S` respects identities and
  composition, and the value `S P` is unique up to isomorphism.
* A functor `S` with isomorphisms `Hom(P, Y)* ≅ Hom(Y, S P)` natural in both objects gives a Serre
  trace for every object, and its values on morphisms are the ones described here; conversely,
  Serre traces for all objects give such a functor.
* The Serre functor of vector spaces sends a linear map between finite-dimensional spaces to itself.
-/

namespace Published.SerreDuality

open CategoryTheory

section General

variable {k C : Type*} [CommRing k] [Category* C] [Preadditive C] [Linear k C]

/-- Property. The defining equation of the Serre functor on morphisms. -/
theorem apply_comp_serreMap {P P' Z Z' : C} (t : Module.Dual k (P ⟶ Z))
    {t' : Module.Dual k (P' ⟶ Z')} (ht' : IsSerreTrace t') (f : P ⟶ P') (h : P' ⟶ Z) :
    t' (h ≫ serreMap t ht' f) = t (f ≫ h) :=
  LinearMap.congr_fun ((Equiv.ofBijective _ (ht' Z)).apply_symm_apply _) h

/-- Property. The defining equation determines the Serre functor on morphisms. -/
theorem eq_serreMap {P P' Z Z' : C} (t : Module.Dual k (P ⟶ Z)) {t' : Module.Dual k (P' ⟶ Z')}
    (ht' : IsSerreTrace t') (f : P ⟶ P') {s : Z ⟶ Z'}
    (hs : ∀ h : P' ⟶ Z, t' (h ≫ s) = t (f ≫ h)) : s = serreMap t ht' f :=
  (ht' Z).1 (LinearMap.ext fun h => (hs h).trans (apply_comp_serreMap t ht' f h).symm)

/-- Property. The Serre functor respects identities. -/
theorem serreMap_id {P Z : C} {t : Module.Dual k (P ⟶ Z)} (ht : IsSerreTrace t) :
    serreMap t ht (𝟙 P) = 𝟙 Z :=
  (eq_serreMap t ht _ fun h => by simp).symm

/-- Property. The Serre functor respects composition. -/
theorem serreMap_comp {P P' P'' Z Z' Z'' : C} (t : Module.Dual k (P ⟶ Z))
    {t' : Module.Dual k (P' ⟶ Z')} {t'' : Module.Dual k (P'' ⟶ Z'')} (ht' : IsSerreTrace t')
    (ht'' : IsSerreTrace t'') (f : P ⟶ P') (g : P' ⟶ P'') :
    serreMap t ht'' (f ≫ g) = serreMap t ht' f ≫ serreMap t' ht'' g :=
  (eq_serreMap t ht'' _ fun h => by
    rw [← Category.assoc, apply_comp_serreMap, ← Category.assoc, apply_comp_serreMap,
      Category.assoc]).symm

/-- Property. The value of the Serre functor at an object is unique up to isomorphism. -/
theorem isIso_serreMap_id {P Z Z' : C} {t : Module.Dual k (P ⟶ Z)} {t' : Module.Dual k (P ⟶ Z')}
    (ht : IsSerreTrace t) (ht' : IsSerreTrace t') : IsIso (serreMap t ht' (𝟙 P)) :=
  ⟨serreMap t' ht (𝟙 P), by rw [← serreMap_comp, Category.comp_id, serreMap_id],
    by rw [← serreMap_comp, Category.comp_id, serreMap_id]⟩

/-- Property. Let a functor `S` come with isomorphisms `Hom(P, Y)* ≅ Hom(Y, S P)` natural in both
objects.  The functional on `Hom(P, S P)` that corresponds to the identity of `S P` is a Serre
trace, and the values of `S` on morphisms are the ones given by these Serre traces. -/
theorem isSerreTrace_of_serreFunctor (S : C ⥤ C)
    (γ : ∀ P Y : C, Module.Dual k (P ⟶ Y) ≃ (Y ⟶ S.obj P))
    (hY : ∀ {P Y Y' : C} (g : Y ⟶ Y') (φ : Module.Dual k (P ⟶ Y')),
      γ P Y (φ ∘ₗ Linear.rightComp k P g) = g ≫ γ P Y' φ)
    (hP : ∀ {P P' Y : C} (f : P ⟶ P') (φ : Module.Dual k (P ⟶ Y)),
      γ P' Y (φ ∘ₗ Linear.leftComp k Y f) = γ P Y φ ≫ S.map f) :
    ∃ ht : ∀ P : C, IsSerreTrace ((γ P (S.obj P)).symm (𝟙 (S.obj P))),
      ∀ {P P' : C} (f : P ⟶ P'),
        S.map f = serreMap ((γ P (S.obj P)).symm (𝟙 (S.obj P))) (ht P') f := by
  have key : ∀ (P Y : C) (g : Y ⟶ S.obj P),
      (γ P (S.obj P)).symm (𝟙 (S.obj P)) ∘ₗ Linear.rightComp k P g = (γ P Y).symm g := by
    intro P Y g
    rw [Equiv.eq_symm_apply, hY, Equiv.apply_symm_apply, Category.comp_id]
  refine ⟨fun P Y => ?_, fun {P P'} f => eq_serreMap _ _ _ fun h => ?_⟩
  · rw [show (fun g : Y ⟶ S.obj P => (γ P (S.obj P)).symm (𝟙 (S.obj P)) ∘ₗ
      Linear.rightComp k P g) = (γ P Y).symm from funext fun g => key P Y g]
    exact (γ P Y).symm.bijective
  · have h1 : (γ P (S.obj P)).symm (𝟙 (S.obj P)) ∘ₗ Linear.leftComp k (S.obj P) f =
        (γ P' (S.obj P)).symm (S.map f) := by
      rw [Equiv.eq_symm_apply, hP, Equiv.apply_symm_apply, Category.id_comp]
    exact LinearMap.congr_fun ((key P' (S.obj P) (S.map f)).trans h1.symm) h

/-- The functor given by a Serre trace for every object. -/
noncomputable def serreFunctor (Z : C → C) (t : ∀ P : C, Module.Dual k (P ⟶ Z P))
    (ht : ∀ P : C, IsSerreTrace (t P)) : C ⥤ C where
  obj := Z
  map {P P'} f := serreMap (t P) (ht P') f
  map_id P := serreMap_id (ht P)
  map_comp f g := serreMap_comp _ _ _ f g

/-- Property. For the functor `S` given by a Serre trace for every object, the bijections
`Hom(Y, S P) ≅ Hom(P, Y)*` are natural in both objects. -/
theorem serreFunctor_natural (Z : C → C) (t : ∀ P : C, Module.Dual k (P ⟶ Z P))
    (ht : ∀ P : C, IsSerreTrace (t P)) {P P' Y Y' : C} (f : P ⟶ P') (u : Y ⟶ Y') (g : Y' ⟶ Z P)
    (h : P' ⟶ Y) :
    t P' (h ≫ u ≫ g ≫ (serreFunctor Z t ht).map f) = t P ((f ≫ h ≫ u) ≫ g) := by
  have := apply_comp_serreMap (t P) (ht P') f (h ≫ u ≫ g)
  simpa [serreFunctor] using this

end General

section VectorSpaces

universe u

variable {k : Type u} [Field k]

/-- Example. For these Serre traces the Serre functor sends every linear map between
finite-dimensional vector spaces to itself. -/
theorem serreMap_trace {P P' : ModuleCat.{u} k} [Module.Finite k P] [Module.Finite k P']
    (f : P ⟶ P') : serreMap (LinearMap.trace k P ∘ₗ
      (ModuleCat.homLinearEquiv (S := k)).toLinearMap : Module.Dual k (P ⟶ P))
        (isSerreTrace_trace P') f = f :=
  (eq_serreMap _ _ f fun h => LinearMap.trace_comp_comm' h.hom f.hom).symm

/-- Value. The Serre functor of the rational vector spaces sends the identity of the line to the
identity; the Serre trace of the line evaluates linear maps at `1`. -/
theorem serreMap_id_rat (ht : IsSerreTrace (LinearMap.applyₗ (1 : ℚ) ∘ₗ
    (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap :
      Module.Dual ℚ (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ))) :
    serreMap (LinearMap.applyₗ (1 : ℚ) ∘ₗ (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap) ht
      (𝟙 (ModuleCat.of ℚ ℚ)) = 𝟙 (ModuleCat.of ℚ ℚ) :=
  serreMap_id ht

end VectorSpaces

end Published.SerreDuality
