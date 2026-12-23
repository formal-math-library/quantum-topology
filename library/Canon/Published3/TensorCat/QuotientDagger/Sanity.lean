/-
Tests for the dagger of a quotient.
-/
import Canon.Lemmas.Links3.TensorCat.TemperleyLiebOne
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TensorCat.Unitary
import Canon.Published3.TensorCat.QuotientDagger
import Canon.TensorCat.NegligibleIdeal

/-!
# Tests for the dagger of a quotient

* The quotient functor takes adjoints to adjoints, and the dagger of the quotient is the only one
  for which it does.
* If the dagger of the category respects tensor products and the associators and unitors are
  unitary, the same holds for the quotient.
* The negligible morphisms are stable under a dagger that respects tensor products and conjugates
  the trace.
* An example: in the Temperley–Lieb category at loop value one, modulo the negligible morphisms,
  every diagram is unitary.  The quotient is neither zero nor the category itself.
-/

namespace Published3.QuotientDaggerSanity

open CategoryTheory MonoidalCategory TensorCat

section General

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [DaggerCategory C] {J : TensorIdeal ℂ C}
  {hJ : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ J.hom X Y → DaggerCategory.dagger f ∈ J.hom Y X}

/-- The quotient functor takes adjoints to adjoints. -/
theorem quotientDagger_map {X Y : C} (f : X ⟶ Y) :
    (quotientDagger J hJ).dagger (J.quotientFunctor.map f) =
      J.quotientFunctor.map (DaggerCategory.dagger f) :=
  rfl

/-- The dagger of the quotient is the only one for which the quotient functor takes adjoints to
adjoints. -/
theorem dagger_eq_quotientDagger (D : DaggerCategory J.Quotient)
    (h : ∀ {X Y : C} (f : X ⟶ Y), D.dagger (J.quotientFunctor.map f) =
      J.quotientFunctor.map (DaggerCategory.dagger f)) {X Y : J.Quotient} (f : X ⟶ Y) :
    D.dagger f = (quotientDagger J hJ).dagger f := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨f⟩ := f
  exact h f

/-- If the dagger of the category respects tensor products and the associators and unitors are
unitary, then the same holds for the quotient. -/
theorem quotientDagger_monoidal
    (ht : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), DaggerCategory.dagger (f ⊗ₘ g) =
      DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g)
    (hα : ∀ X Y Z : C, DaggerCategory.dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
    (hl : ∀ X : C, DaggerCategory.dagger (λ_ X).hom = (λ_ X).inv)
    (hr : ∀ X : C, DaggerCategory.dagger (ρ_ X).hom = (ρ_ X).inv) :
    (∀ {W X Y Z : J.Quotient} (f : W ⟶ X) (g : Y ⟶ Z),
      (quotientDagger J hJ).dagger (f ⊗ₘ g) =
        (quotientDagger J hJ).dagger f ⊗ₘ (quotientDagger J hJ).dagger g) ∧
    (∀ X Y Z : J.Quotient, (quotientDagger J hJ).dagger (α_ X Y Z).hom = (α_ X Y Z).inv) ∧
    (∀ X : J.Quotient, (quotientDagger J hJ).dagger (λ_ X).hom = (λ_ X).inv) ∧
    ∀ X : J.Quotient, (quotientDagger J hJ).dagger (ρ_ X).hom = (ρ_ X).inv := by
  refine ⟨?_, fun X Y Z => congrArg J.quotientFunctor.map (hα X.as Y.as Z.as),
    fun X => congrArg J.quotientFunctor.map (hl X.as),
    fun X => congrArg J.quotientFunctor.map (hr X.as)⟩
  rintro ⟨W⟩ ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩ ⟨g⟩
  exact (congrArg (quotientDagger J hJ).dagger (J.quotientFunctor_map_tensorHom f g).symm).trans
    ((congrArg J.quotientFunctor.map (ht f g)).trans (J.quotientFunctor_map_tensorHom _ _))

/-- The negligible morphisms are stable under a dagger that respects tensor products and conjugates
the trace. -/
theorem dagger_mem_ofTrace {tr : ∀ X : C, (X ⟶ X) →ₗ[ℂ] ℂ}
    {hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)}
    (ht : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), DaggerCategory.dagger (f ⊗ₘ g) =
      DaggerCategory.dagger f ⊗ₘ DaggerCategory.dagger g)
    (htr : ∀ {X : C} (f : X ⟶ X), tr X (DaggerCategory.dagger f) = star (tr X f)) {X Y : C}
    {f : X ⟶ Y} (hf : f ∈ (TensorIdeal.ofTrace tr hcyc).hom X Y) :
    DaggerCategory.dagger f ∈ (TensorIdeal.ofTrace tr hcyc).hom Y X := by
  intro W Z g
  have e : (W ◁ DaggerCategory.dagger f) ▷ Z = DaggerCategory.dagger ((W ◁ f) ▷ Z) := by
    rw [← id_tensorHom, ← tensorHom_id, ← id_tensorHom, ← tensorHom_id, ht, ht,
      DaggerCategory.dagger_id, DaggerCategory.dagger_id]
  rw [e, ← DaggerCategory.dagger_dagger g, ← DaggerCategory.dagger_comp, htr, hcyc, hf W Z,
    star_zero]

end General

section TemperleyLieb

open TemperleyLiebB

attribute [local instance] TemperleyLiebOne.dagger

/-- In the Temperley–Lieb category at loop value one the adjoint of a diagram is its reflection.
Modulo the negligible morphisms no object is zero and every diagram `u` is unitary, `u† u = 1`. -/
theorem quotientDagger_diagram {m n : ℕ} (D : Diagram m n) :
    let F := (TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor
    let u : F.obj (TLCat.obj ℂ 1 m) ⟶ F.obj (TLCat.obj ℂ 1 n) := F.map (Finsupp.single D 1)
    𝟙 (F.obj (TLCat.obj ℂ 1 m)) ≠ 0 ∧
      u ≫ (quotientDagger _ TemperleyLiebOne.dagger_mem_negligible).dagger u = 𝟙 _ :=
  ⟨TemperleyLiebOne.id_ne_zero m, TemperleyLiebOne.map_comp_map_reflect D⟩

/-- This quotient is not the category itself: the generator on two strands is not the identity, but
its class is. -/
theorem exists_ne_id_map_eq_id :
    ∃ e : TLCat.obj ℂ 1 2 ⟶ TLCat.obj ℂ 1 2,
      e ≠ 𝟙 _ ∧ (TensorIdeal.negligible ℂ (TLCat ℂ 1)).quotientFunctor.map e = 𝟙 _ :=
  ⟨Finsupp.single (Diagram.cupCap 0 Nat.one_lt_two) 1,
    fun h => Diagram.cupCap_ne_id 0 Nat.one_lt_two (Finsupp.single_left_injective one_ne_zero h),
    (TemperleyLiebOne.map_eq_map (y := Finsupp.single (Diagram.id 2) 1)
      ((TemperleyLiebOne.total_single _ _).trans (TemperleyLiebOne.total_single _ _).symm)).trans
      (CategoryTheory.Functor.map_id _ _)⟩

end TemperleyLieb

end Published3.QuotientDaggerSanity
