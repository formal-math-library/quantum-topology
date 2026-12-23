import Canon.Lemmas.Published5.TowerBimodule
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Tests for the realisation of a tensor category by bimodules over a tower algebra
-/

namespace Published5.TowerBimoduleSanity

open CategoryTheory MonoidalCategory MulOpposite towerBimodule

open scoped TensorProduct

universe w v u

section

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : ℕ → C) (U V : C)

/-- A morphism `f` from `P n` to `P n ⊗ U` and the morphism `X n ⊗ f` have the same class. -/
theorem whiskerLeft (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    of k X U (n + 1) (X n ◁ f ≫ (α_ (X n) (towerObj X n) U).inv : X n ⊗ towerObj X n ⟶ _) =
      of k X U n f :=
  of_whiskerLeft n f

/-- The two actions of the tower algebra. -/
theorem smul (n : ℕ) (a b : End (towerObj X n)) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    (TowerAlgebra.of k X n a ⊗ₜ[k] op (TowerAlgebra.of k X n b)) • of k X U n f =
      of k X U n (b ≫ f ≫ a ▷ U) :=
  smul_of n a b f

/-- The bimodule of the unit object is the tower algebra, on which it acts by multiplication from
both sides. -/
theorem exists_equiv_unit : ∃ e : TowerAlgebra k X ≃+ towerBimodule k X (𝟙_ C),
    ∀ a b x, e (a * x * b) = (a ⊗ₜ[k] op b) • e x :=
  ⟨.ofBijective (AddMonoidHom.mk' (unitMap k X) unitMap_add) unitMap_bijective,
    fun a b x => unitMap_mul_mul a x b⟩

/-- The value of the functor on morphisms. -/
theorem map (g : U ⟶ V) (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    ((towerRealization k X).map g).hom (of k X U n f) = of k X V n (f ≫ towerObj X n ◁ g) :=
  map_of g n f

/-- The functor is additive. -/
theorem additive : (towerRealization k X).Additive where
  map_add {U V f g} := hom_ext fun n x => by
    change of k X V n (x ≫ towerObj X n ◁ (f + g)) =
      of k X V n (x ≫ towerObj X n ◁ f) + of k X V n (x ≫ towerObj X n ◁ g)
    simp

/-- If each space `Hom (P n, P n ⊗ U)` is zero, then so is the bimodule of `U`. -/
theorem subsingleton (h : ∀ n, Subsingleton (towerObj X n ⟶ towerObj X n ⊗ U)) :
    Subsingleton (towerBimodule k X U) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨n, ⟨x, rfl⟩, y, rfl⟩ := ((eventually x).and (eventually y)).exists
  rw [(h n).elim x y]

end

/-- If tensoring with the further objects is faithful, then the morphisms from `P n` to `P n ⊗ U`
embed in the bimodule of `U`. -/
theorem of_injective (k : Type) [CommRing k] {C : Type 1} [LargeCategory C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : ℕ → C) (U : C)
    (n : ℕ) (h : ∀ m ≥ n, (tensorLeft (X m)).Faithful) : Function.Injective (of k X U n) :=
  injective_of n h

end Published5.TowerBimoduleSanity
