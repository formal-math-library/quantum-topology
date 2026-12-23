/-
Tests for the tetrahedra of the nerve of a bicategory.
-/
import Canon.Published3.HigherCat.NerveTetrahedron
import Canon.TensorCat.Picard.CategoricalGroupNerve
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Lax
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Tests for the tetrahedra of the nerve of a bicategory

The simplices of the nerve are the lax functors from a finite ordered set, and the equation of the
tetrahedra is what makes a family of triangles one of them.  Three triangles of a tetrahedron
determine the fourth if the right one is invertible.  For a categorical group, the bicategory has
one object and the equation is that of the simplices of its nerve.
-/

section

universe w v u

open CategoryTheory Bicategory

namespace Published3.DuskinNerve.Test

variable {B : Type u} [Bicategory.{w, v} B]

/-- **Lax functors.**  The structure maps of a lax functor at three composable morphisms bound a
tetrahedron. -/
theorem isTetrahedron_laxFunctor {A : Type*} [Bicategory A] (F : A ⥤ᴸ B) {a b c d : A} (f : a ⟶ b)
    (g : b ⟶ c) (h : c ⟶ d) :
    IsTetrahedron (F.mapComp f g) (F.mapComp g h) (F.mapComp (f ≫ g) h ≫ F.map₂ (α_ f g h).hom)
      (F.mapComp f (g ≫ h)) :=
  F.map₂_associator f g h

/-- **Simplices.**  Triangles on the vertices of an ordered set, unital at repeated vertices, form a
lax functor from this set exactly when any four vertices give a tetrahedron. -/
theorem exists_laxFunctor_iff {ι : Type*} [Preorder ι] (X : ι → B)
    (f : ∀ {i j}, i ≤ j → (X i ⟶ X j))
    (θ : ∀ {i j l} (p : i ≤ j) (q : j ≤ l), f p ≫ f q ⟶ f (p.trans q))
    (u : ∀ i, 𝟙 (X i) ⟶ f (le_refl i))
    (hl : ∀ {i j} (p : i ≤ j), u i ▷ f p ≫ θ (le_refl i) p = (λ_ (f p)).hom)
    (hr : ∀ {i j} (p : i ≤ j), f p ◁ u j ≫ θ p (le_refl j) = (ρ_ (f p)).hom) :
    (∃ F : LocallyDiscrete ι ⥤ᴸ B, (∀ i, F.obj ⟨i⟩ = X i) ∧
      (∀ {i j} (p : i ≤ j), F.map (homOfLE p).toLoc ≍ f p) ∧
      ∀ {i j l} (p : i ≤ j) (q : j ≤ l),
        F.mapComp (homOfLE p).toLoc (homOfLE q).toLoc ≍ θ p q) ↔
    ∀ {i j l m} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      IsTetrahedron (θ p q) (θ q r) (θ (p.trans q) r) (θ p (q.trans r)) := by
  constructor
  · rintro ⟨F, hX, hf, hθ⟩ i j l m p q r
    obtain rfl : (fun i => F.obj ⟨i⟩) = X := funext hX
    obtain rfl : (fun {i j} (p : i ≤ j) => F.map (homOfLE p).toLoc) = @f :=
      funext fun i => funext fun j => funext fun p => eq_of_heq (hf p)
    have h1 {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
        θ p q = F.mapComp (homOfLE p).toLoc (homOfLE q).toLoc := (eq_of_heq (hθ p q)).symm
    have h2 : (α_ (homOfLE p).toLoc (homOfLE q).toLoc (homOfLE r).toLoc).hom = 𝟙 _ :=
      Subsingleton.elim _ _
    have h3 := F.map₂_associator (homOfLE p).toLoc (homOfLE q).toLoc (homOfLE r).toLoc
    rw [IsTetrahedron, h1, h1, h1, h1]
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg F.map₂ h2).trans (F.map₂_id _))).trans
      (Category.comp_id _)).symm).trans h3
  · intro h
    let F : LocallyDiscrete ι ⥤ᴸ B :=
      { obj i := X i.as
        map φ := f (leOfHom φ.as)
        map₂ _ := 𝟙 _
        mapId i := u i.as
        mapComp φ ψ := θ (leOfHom φ.as) (leOfHom ψ.as)
        map₂_associator φ ψ χ := by
          rw [Category.comp_id]
          exact h (leOfHom φ.as) (leOfHom ψ.as) (leOfHom χ.as)
        map₂_leftUnitor _ := ((Iso.inv_comp_eq _).2 ((hl _).trans (Category.comp_id _).symm)).symm
        map₂_rightUnitor _ :=
          ((Iso.inv_comp_eq _).2 ((hr _).trans (Category.comp_id _).symm)).symm }
    exact ⟨F, fun _ => rfl, fun _ => .rfl, fun _ _ => .rfl⟩

section Horn

variable {X₀ X₁ X₂ X₃ : B} {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂} {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂}
  {f₁₃ : X₁ ⟶ X₃} {f₀₃ : X₀ ⟶ X₃} (θ₀₁₂ : f₀₁ ≫ f₁₂ ⟶ f₀₂) (θ₁₂₃ : f₁₂ ≫ f₂₃ ⟶ f₁₃)

/-- **Horns.**  If the triangle `012` is invertible, the triangle `023` is determined by the other
three. -/
theorem existsUnique_one [IsIso θ₀₁₂] (θ₀₁₃ : f₀₁ ≫ f₁₃ ⟶ f₀₃) :
    ∃! θ₀₂₃ : f₀₂ ≫ f₂₃ ⟶ f₀₃, IsTetrahedron θ₀₁₂ θ₁₂₃ θ₀₂₃ θ₀₁₃ :=
  ⟨inv (θ₀₁₂ ▷ f₂₃) ≫ (α_ f₀₁ f₁₂ f₂₃).hom ≫ f₀₁ ◁ θ₁₂₃ ≫ θ₀₁₃, IsIso.hom_inv_id_assoc _ _,
    fun _ h => (IsIso.eq_inv_comp _).2 h⟩

/-- **Horns.**  If the triangle `123` is invertible, the triangle `013` is determined by the other
three. -/
theorem existsUnique_two [IsIso θ₁₂₃] (θ₀₂₃ : f₀₂ ≫ f₂₃ ⟶ f₀₃) :
    ∃! θ₀₁₃ : f₀₁ ≫ f₁₃ ⟶ f₀₃, IsTetrahedron θ₀₁₂ θ₁₂₃ θ₀₂₃ θ₀₁₃ :=
  ⟨inv (f₀₁ ◁ θ₁₂₃) ≫ (α_ f₀₁ f₁₂ f₂₃).inv ≫ θ₀₁₂ ▷ f₂₃ ≫ θ₀₂₃, by simp [IsTetrahedron],
    fun _ h => (IsIso.eq_inv_comp _).2 ((Iso.eq_inv_comp _).2 h.symm)⟩

end Horn

/-- **Cocycles.**  If all edges are identities, the triangles are given by endomorphisms of the
identity, and the equation is the one of a 2-cocycle. -/
theorem isTetrahedron_units_iff (X : B) (x₀₁₂ x₁₂₃ x₀₂₃ x₀₁₃ : 𝟙 X ⟶ 𝟙 X) :
    IsTetrahedron ((λ_ (𝟙 X)).hom ≫ x₀₁₂) ((λ_ (𝟙 X)).hom ≫ x₁₂₃) ((λ_ (𝟙 X)).hom ≫ x₀₂₃)
      ((λ_ (𝟙 X)).hom ≫ x₀₁₃) ↔ x₀₁₂ ≫ x₀₂₃ = x₁₂₃ ≫ x₀₁₃ := by
  have h1 (x y : 𝟙 X ⟶ 𝟙 X) : ((λ_ (𝟙 X)).hom ≫ x) ▷ 𝟙 X ≫ (λ_ (𝟙 X)).hom ≫ y =
      (λ_ (𝟙 X)).hom ▷ 𝟙 X ≫ (λ_ (𝟙 X)).hom ≫ x ≫ y := by
    simp [unitors_equal]
  have h2 (x y : 𝟙 X ⟶ 𝟙 X) : (α_ _ _ _).hom ≫ 𝟙 X ◁ ((λ_ (𝟙 X)).hom ≫ x) ≫ (λ_ (𝟙 X)).hom ≫ y =
      (λ_ (𝟙 X)).hom ▷ 𝟙 X ≫ (λ_ (𝟙 X)).hom ≫ x ≫ y := by
    simp
  rw [IsTetrahedron, h1, h2, cancel_epi, cancel_epi]

/-- **No tetrahedron.**  In the bicategory with one object whose morphisms are the rational vector
spaces, the equation fails for the number `2` on one triangle and `1` on the others. -/
theorem not_isTetrahedron :
    let X : MonoidalSingleObj (ModuleCat.{0} ℚ) := .star _
    let x : 𝟙 X ⟶ 𝟙 X := (2 : ℚ) • 𝟙 (MonoidalCategoryStruct.tensorUnit (ModuleCat ℚ))
    ¬ IsTetrahedron ((λ_ (𝟙 X)).hom ≫ x) (λ_ (𝟙 X)).hom (λ_ (𝟙 X)).hom (λ_ (𝟙 X)).hom := by
  intro X x h
  have h1 := (isTetrahedron_units_iff X x (𝟙 _) (𝟙 _) (𝟙 _)).1 (by simpa using h)
  have h2 : (2 : ℚ) • (1 : ℚ) = 1 := congrArg (fun f => (ModuleCat.Hom.hom f) (1 : ℚ)) h1
  norm_num at h2

/-- **Categorical groups.**  Any four vertices of a simplex of the nerve of a categorical group give
a tetrahedron in the bicategory with one object. -/
theorem isTetrahedron_simplex {K : Type u} [Category.{v} K] [MonoidalCategory K]
    [IsCategoricalGroup K] {ι : Type} [Preorder ι] (x : FurtherTheory.FourthInvariant.Simplex K ι)
    {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    let X : MonoidalSingleObj K := .star K
    IsTetrahedron (B := MonoidalSingleObj K) (X₀ := X) (X₁ := X) (X₂ := X) (X₃ := X)
      (x.triangle p q) (x.triangle q r) (x.triangle (p.trans q) r) (x.triangle p (q.trans r)) :=
  x.triangle_assoc p q r

end Published3.DuskinNerve.Test

end
