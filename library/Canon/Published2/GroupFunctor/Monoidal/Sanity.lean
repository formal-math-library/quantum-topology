/-
Tests of the symmetric monoidal category of the representations of a group functor.
-/
import Canon.Published2.GroupFunctor.Monoidal
import Canon.Published2.GroupFunctor.Tensor.Sanity

/-!
# Tests: the monoidal category of representations

* The associator, the unitors and the braiding on elements.
* The lines of the weights of the multiplicative group are invertible.
* The forgetful functor to the modules is monoidal and braided.
-/

namespace Published2.GroupFunctor.MonoidalTest

universe u

open CategoryTheory TensorProduct MonoidalCategory RepTest

noncomputable section

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (U V W : Rep G)

/-! ### The structure maps on elements -/

theorem associator_apply (x : U) (y : V) (z : W) :
    Rep.Hom.toLinearMap (α_ U V W).hom ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := rfl

theorem leftUnitor_apply (c : k) (x : V) :
    Rep.Hom.toLinearMap (λ_ V).hom (c ⊗ₜ[k] x) = c • x := rfl

theorem rightUnitor_apply (c : k) (x : V) :
    Rep.Hom.toLinearMap (ρ_ V).hom (x ⊗ₜ[k] c) = c • x := rfl

theorem braiding_apply (x : V) (y : W) :
    Rep.Hom.toLinearMap (β_ V W).hom (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := rfl

variable {U V W} in
theorem tensorHom_apply {U' V' : Rep G} (f : U ⟶ U') (g : V ⟶ V') (x : U) (y : V) :
    Rep.Hom.toLinearMap (f ⊗ₘ g) (x ⊗ₜ[k] y) = f.1 x ⊗ₜ[k] g.1 y := rfl

theorem tensorUnit_eq : 𝟙_ (Rep G) = Rep.trivial G k := rfl

/-! ### Invertible lines -/

/-- The line of weight `n` is inverse to the line of weight `-n`. -/
theorem weight_tensor_neg (k : Type u) [CommRing k] (n : ℤ) :
    Nonempty (weightRep k n ⊗ weightRep k (-n) ≅ 𝟙_ (Rep (unitsFunctor k))) := by
  obtain ⟨e⟩ := TensorTest.weights_add k n (-n)
  obtain ⟨e'⟩ := TensorTest.trivial_iso_weight k
  rw [add_neg_cancel] at e
  exact ⟨e ≪≫ e'.symm⟩

/-! ### The forgetful functor -/

/-- The forgetful functor to the modules is monoidal. -/
instance : (Rep.forget G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

/-- The forgetful functor carries the flip of the factors to the flip. -/
instance : (Rep.forget G).Braided where
  braided _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end

end Published2.GroupFunctor.MonoidalTest
