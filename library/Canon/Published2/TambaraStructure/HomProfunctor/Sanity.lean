import Canon.Published2.TambaraStructure.HomProfunctor
import Mathlib.Algebra.Group.Nat.TypeTags
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for the Tambara module of a lax module functor

* The structures of a Tambara module on `Hom(-, F -)` are the structures of a lax module functor on
  `F`.
* The `Hom` of a module category is a Tambara module: `x` sends a morphism `f` to `x ⊙ f`.
* The doubling of the natural numbers, on which they act by addition, is no module functor, and its
  profunctor is no Tambara module.
-/

namespace Published2.TambaraStructure.HomProfunctorTest

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The lax module functor of the Tambara module of a lax module functor is that functor. -/
theorem toLaxLeftLinear_ofLaxLeftLinear (F : N ⥤ M) [h : F.LaxLeftLinear C] :
    toLaxLeftLinear (ofLaxLeftLinear (C := C) F) = h := by
  have e (x : C) (b : N) : x ⊴ₗ 𝟙 (F.obj b) ≫ h.μₗ x b = h.μₗ x b := by simp
  obtain ⟨μ, _, _, _, _⟩ := h
  unfold toLaxLeftLinear
  congr 1
  exact funext fun x => funext (e x)

/-- The Tambara module of the lax module functor of a Tambara module is that Tambara module. -/
theorem ofLaxLeftLinear_toLaxLeftLinear {F : N ⥤ M} (T : TambaraStructure C (homProfunctor F)) :
    @ofLaxLeftLinear C _ _ M _ _ N _ _ F (toLaxLeftLinear T) = T := by
  ext x a b f
  exact (T.act_map_left x f (𝟙 (F.obj b))).symm.trans (congrArg (T.act x) (Category.comp_id f))

/-- The morphisms of a module category are a Tambara module: `x` sends `f` to `x ⊙ f`. -/
theorem exists_act_eq : ∃ T : TambaraStructure C (homProfunctor (𝟭 M)),
    ∀ (x : C) {a b : M} (f : a ⟶ b), T.act x (a := a) (b := b) f = x ⊴ₗ f :=
  ⟨@ofLaxLeftLinear C _ _ M _ _ M _ _ (𝟭 M) { μₗ x b := 𝟙 (x ⊙ₗ b) },
    fun x a b f => Category.comp_id (x ⊴ₗ f)⟩

/-- The doubling `n ↦ 2 n` of the natural numbers, as a functor of the discrete category. -/
def double : Discrete (Multiplicative ℕ) ⥤ Discrete (Multiplicative ℕ) :=
  Discrete.functor fun n => ⟨n * n⟩

/-- The profunctor of the doubling is no Tambara module for the addition of natural numbers:
`x + 2 b` is not always `2 (x + b)`. -/
theorem isEmpty_double :
    IsEmpty (TambaraStructure (Discrete (Multiplicative ℕ)) (homProfunctor double)) :=
  ⟨fun T => absurd (Discrete.eq_of_hom (T.act ⟨.ofAdd 1⟩ (𝟙 (double.obj ⟨.ofAdd 0⟩)))) (by decide)⟩

end Published2.TambaraStructure.HomProfunctorTest
