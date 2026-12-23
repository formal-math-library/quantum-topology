import Canon.Other.Proofs.Lemmas.Category.Unitary.NonnegObject
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Dagger

/-!
# Non-negative form objects

In the quotient by negligible morphisms let `s` be a family of form objects, each with a vector
`top` on which the form has the phase `p`, whose endomorphisms are scalars. A form object is
non-negative for the adjoint as soon as the form times the conjugate phases is non-negative on the
images of these vectors. An adjoint-square of a morphism out of a non-negative object is negligible
only if the morphism is.

## Main statements

* `Canon.FinDimModule.Formed.isNonnegObject_of_top`
* `Canon.FinDimModule.Formed.map_eq_zero_of_nonneg`
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped ComplexOrder

noncomputable section

namespace Canon.FinDimModule.Formed

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H] {P : ObjectProperty (FinDimModule ℂ H)}
  [P.IsMonoidal] [BraidedCategory P.FullSubcategory] [RightRigidCategory P.FullSubcategory]
  [RibbonCategory P.FullSubcategory] {σ : H → H} {Q : FormObject P σ → Prop}
  [IsTensorClosed Q] {U : MonoidalDagger (Formed Q)}
  (hU : ∀ {A B : Formed Q} (f : A.1.obj ⟶ B.1.obj),
    U.dagger (ofHom f) = ofHom (FormObject.dagger f))
  {ι : Type} {s : ι → Formed Q}

include hU

/-- An object is non-negative if the form times the conjugate phases is non-negative on the images
of the vectors carrying the phases. -/
theorem isNonnegObject_of_top (top : ∀ i, (s i).1.obj.obj) (p : ι → ℂ)
    (hp : ∀ i, conj (p i) * p i = 1) (htop : ∀ i, (s i).1.form (top i) (top i) = p i)
    (hend : ∀ i (h : (s i).1.obj ⟶ (s i).1.obj), ∃ c : ℂ, h = c • 𝟙 _) (A : Formed Q)
    (hA : ∀ i (f : (s i).1.obj ⟶ A.1.obj),
      0 ≤ conj (p i) * A.1.form (lin f (top i)) (lin f (top i))) :
    U.IsNonnegObject s A := fun i φ => by
  obtain ⟨f, rfl⟩ := ofHom_surjective (s i) A φ
  obtain ⟨c, hc⟩ := hend i (f ≫ FormObject.dagger f)
  have hv : A.1.form (lin f (top i)) (lin f (top i)) = c * p i := by
    rw [← FormObject.form_dagger, ← htop i, ← smul_eq_mul, ← map_smul]
    exact congrArg _ (LinearMap.congr_fun (congrArg lin hc) (top i))
  have h0 := hA i f
  rw [hv, mul_left_comm, hp, mul_one] at h0
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h0
  refine ⟨c.re, hre, ?_⟩
  rw [show ((c.re : ℝ) : ℂ) = c from Complex.ext rfl him, hU]
  exact InducedCategory.hom_ext <| ((NegligibleQuotient.functor P.FullSubcategory).map_comp f
    (FormObject.dagger f)).symm.trans ((congrArg _ hc).trans (Functor.map_smul ..))

/-- A morphism out of a non-negative form object is negligible if its adjoint-square is. -/
theorem map_eq_zero_of_nonneg (hs : IsSplittingFamily ℂ s) {A B : Formed Q}
    (hA : U.IsNonnegObject s A) (f : A.1.obj ⟶ B.1.obj)
    (h : (NegligibleQuotient.functor P.FullSubcategory).map (FormObject.dagger f ≫ f) = 0) :
    (NegligibleQuotient.functor P.FullSubcategory).map f = 0 :=
  congrArg (fun u : A ⟶ B => u.hom) <| MonoidalDagger.IsNonnegObject.eq_zero_of_dagger_comp_self
    hs hA (f := ofHom f) <| InducedCategory.hom_ext <| by
      rw [hU]
      exact ((NegligibleQuotient.functor P.FullSubcategory).map_comp _ _).symm.trans h

end Canon.FinDimModule.Formed

end
