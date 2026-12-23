/-
Monoidal functors to a categorical group from their values on triangles.
-/
import Canon.Lemmas.CategoricalGroup.MonoidalOfTensorator

/-!
# Monoidal functors from values on triangles

A simplex of the nerve of a monoidal category `K` has a morphism `X ⊗ Y ⟶ Z` on each triangle.  Let
each such morphism have a value `o X ⊗ o Y ⟶ o Z` in a categorical group `K'`.

* `FurtherTheory.FourthInvariant.IsAssociative N`: the values on the triangles of a tetrahedron form
  a tetrahedron.
* `FurtherTheory.FourthInvariant.triangleFunctor`: then there is a monoidal functor with these values.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u v' u'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] {K' : Type u'} [Category.{v'} K']
  [MonoidalCategory K'] [IsCategoricalGroup K'] {o : K → K'}

/-- The values `N` of the triangles of a tetrahedron form a tetrahedron. -/
def IsAssociative (N : ∀ ⦃X Y Z : K⦄, (X ⊗ Y ⟶ Z) → (o X ⊗ o Y ⟶ o Z)) : Prop :=
  ∀ ⦃X Y Z XY YZ T : K⦄ (p : X ⊗ Y ⟶ XY) (q : Y ⊗ Z ⟶ YZ) (p' : XY ⊗ Z ⟶ T) (q' : X ⊗ YZ ⟶ T),
    p ▷ Z ≫ p' = (α_ X Y Z).hom ≫ X ◁ q ≫ q' →
      N p ▷ o Z ≫ N p' = (α_ (o X) (o Y) (o Z)).hom ≫ o X ◁ N q ≫ N q'

/-- The morphism by which the values of two triangles with a unit edge differ. -/
def edgeMap (N : ∀ ⦃X Y Z : K⦄, (X ⊗ Y ⟶ Z) → (o X ⊗ o Y ⟶ o Z)) {X Y : K} (f : X ⟶ Y) :
    o X ⟶ o Y :=
  inv (N (λ_ X).hom) ≫ N ((λ_ X).hom ≫ f)

variable {N : ∀ ⦃X Y Z : K⦄, (X ⊗ Y ⟶ Z) → (o X ⊗ o Y ⟶ o Z)} (hN : IsAssociative N)

include hN in
/-- The values of any two triangles with the same edges differ in this way. -/
theorem comp_edgeMap {X Y Z W : K} (e : X ⊗ Y ⟶ Z) (f : Z ⟶ W) :
    N e ≫ edgeMap N f = N (e ≫ f) := by
  have h₁ := hN (λ_ X).hom e (e ≫ f) ((λ_ Z).hom ≫ f) (by simp)
  have h₂ := hN (λ_ X).hom e e (λ_ Z).hom (by simp)
  rw [← cancel_epi (N (λ_ X).hom ▷ o Y), h₁, edgeMap, reassoc_of% h₂, IsIso.hom_inv_id_assoc]

/-- The functor with these values. -/
def edgeFunctor : K ⥤ K' where
  obj := o
  map f := edgeMap N f
  map_id X := by simp [edgeMap]
  map_comp f g := by rw [edgeMap, edgeMap, ← Category.assoc, ← comp_edgeMap hN, Category.assoc]

/-- The values of identities are a tensorator. -/
theorem exists_coreMonoidal_edgeFunctor : ∃ Φ : (edgeFunctor hN).CoreMonoidal,
    Φ.μIso = fun X Y => @asIso _ _ _ _ (N (𝟙 (X ⊗ Y))) (IsGroupoid.all_isIso _) := by
  refine IsCategoricalGroup.exists_coreMonoidal _ _ (fun {X Y} f Z => ?_) (fun {X Y} Z f => ?_)
    fun X Y Z => ?_
  · have h₁ := hN ((λ_ X).hom ≫ f) (𝟙 (X ⊗ Z)) (𝟙 (Y ⊗ Z)) ((λ_ _).hom ≫ f ▷ Z) (by simp)
    have h₂ := hN (λ_ X).hom (𝟙 (X ⊗ Z)) (𝟙 _) (λ_ _).hom (by simp)
    rw [← comp_edgeMap hN, comp_whiskerRight, Category.assoc, ← comp_edgeMap hN,
      ← reassoc_of% h₂, cancel_epi] at h₁
    exact h₁
  · have h₁ := hN (ρ_ Z).hom ((λ_ X).hom ≫ f) (Z ◁ f) (𝟙 (Z ⊗ Y)) (by simp)
    have h₂ := hN (ρ_ Z).hom (λ_ X).hom (𝟙 _) (𝟙 (Z ⊗ X)) (by simp)
    rw [← Category.assoc, cancel_mono] at h₂
    rw [h₂, ← comp_edgeMap hN, MonoidalCategory.whiskerLeft_comp] at h₁
    simp only [Category.assoc, cancel_epi] at h₁
    have h₃ := comp_edgeMap hN (𝟙 (Z ⊗ X)) (Z ◁ f)
    rw [Category.id_comp, h₁] at h₃
    exact h₃.symm
  · have h₁ := hN (𝟙 (X ⊗ Y)) (𝟙 (Y ⊗ Z)) (α_ X Y Z).hom (𝟙 _) (by simp)
    have h₂ := comp_edgeMap hN (𝟙 _) (α_ X Y Z).hom
    rw [Category.id_comp] at h₂
    rw [← h₂] at h₁
    exact h₁

/-- **The monoidal functor with given values on triangles.** -/
def triangleFunctor : MonoidalFunctor K K' where
  toFunctor := edgeFunctor hN
  monoidal := (exists_coreMonoidal_edgeFunctor hN).choose.toMonoidal

/-- Its tensorator followed by its value is the given one. -/
theorem μ_triangleFunctor {X Y Z : K} (e : X ⊗ Y ⟶ Z) :
    μ (triangleFunctor hN).toFunctor X Y ≫ (triangleFunctor hN).map e = N e := by
  have h : μ (triangleFunctor hN).toFunctor X Y = N (𝟙 (X ⊗ Y)) :=
    congrArg (fun m => (m X Y).hom) (exists_coreMonoidal_edgeFunctor hN).choose_spec
  rw [h]
  exact (comp_edgeMap hN _ e).trans (by rw [Category.id_comp])

/-- It is faithful when different morphisms have different values. -/
theorem faithful_triangleFunctor
    (h : ∀ ⦃X Y Z : K⦄ ⦃e e' : X ⊗ Y ⟶ Z⦄, N e = N e' → e = e') :
    (triangleFunctor hN).Faithful where
  map_injective {X Y f g} e := by
    rw [← cancel_epi (λ_ X).hom]
    refine h ?_
    rw [← comp_edgeMap hN, ← comp_edgeMap hN]
    exact congrArg _ e

end FurtherTheory.FourthInvariant

end
