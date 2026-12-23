/-
Tests for the category of right Hilbert bimodules of finite type.
-/
import Canon.Published2.BimoduleForm.Tensor
import Canon.Published2.HilbertBimodule
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Tests for right Hilbert bimodules of finite type

The algebra itself is an example.  A Hilbert bimodule of finite type is finitely generated, so the
infinite sums of copies of the algebra are none.  Every morphism has an adjoint.
-/

namespace Published2.HilbertBimodule.Sanity

universe u

open CategoryTheory Set TensorProduct MulOpposite Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- The algebra `A` with the inner product `⟨a, b⟩ = a⋆ b` is a Hilbert bimodule. -/
theorem exists_regular : ∃ X : HilbertBimodule (A := A) ⊤, X.bimodule = regularBimod ℂ A :=
  ⟨⟨_, trivial, BimoduleForm.unit A⟩, rfl⟩

/-- No Hilbert bimodule of finite type is infinitely generated. -/
theorem isEmpty_not_finite {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] :
    IsEmpty (HilbertBimodule fun X : ModuleCat.{0} (A ⊗[ℂ] Aᵐᵒᵖ) =>
      ¬ Module.Finite (A ⊗[ℂ] Aᵐᵒᵖ) X) := by
  refine ⟨fun X => X.property ?_⟩
  obtain ⟨ι, _, u, hu⟩ := X.form.2.2.2.2.2
  exact Module.finite_def.2 (Submodule.fg_def.2 ⟨range u, finite_range u, eq_top_iff.2 fun x _ =>
    hu x ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩)

/-- The forgetful functor keeps all maps of bimodules and no others. -/
theorem forget_bijective (P : ObjectProperty (ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)))
    (X Y : HilbertBimodule P) :
    Function.Bijective fun f : X ⟶ Y => ((forget P).map f : X.bimodule ⟶ Y.bimodule) :=
  (fullyFaithfulInducedFunctor _).map_bijective X Y

/-- Every morphism has exactly one adjoint. -/
theorem existsUnique_adjoint {P : ObjectProperty (ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ))}
    {X Y : HilbertBimodule P} (f : X ⟶ Y) : ∃! g : Y ⟶ X, ∀ (y : Y.bimodule) (x : X.bimodule),
      X.form (((forget P).map g).hom y) x = Y.form y (((forget P).map f).hom x) := by
  obtain ⟨g, hg, hu⟩ := BimoduleForm.existsUnique_adjoint X.form Y.form ((forget P).map f)
  obtain ⟨g, rfl⟩ := (forget_bijective P Y X).2 g
  exact ⟨g, hg, fun g' hg' => (forget_bijective P Y X).1 (hu _ hg')⟩

end Published2.HilbertBimodule.Sanity
