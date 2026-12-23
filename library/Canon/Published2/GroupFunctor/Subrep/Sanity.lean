/-
Tests of the inclusion of a subrepresentation of a representation of a group functor.
-/
import Canon.Published2.GroupFunctor.Subrep

/-!
# Tests: subrepresentations

* The inclusion of a subrepresentation is injective.
* A morphism whose values lie in a stable submodule factors through the subrepresentation.
-/

namespace Published2.GroupFunctor.SubrepTest

universe u

open CategoryTheory TensorProduct

noncomputable section

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

theorem subrepInclusion_injective {V : Rep G} {N : Submodule k V} (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R)) :
    Function.Injective (Rep.Hom.toLinearMap (Rep.subrepInclusion hN hi)) :=
  N.injective_subtype

/-- A morphism with values in a stable submodule factors through the subrepresentation. -/
theorem exists_comp_subrepInclusion {V W : Rep G} {N : Submodule k V} (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R)) (f : W ⟶ V)
    (hf : ∀ w : W, f.1 w ∈ N) : ∃ f' : W ⟶ Rep.subrep hN hi, f' ≫ Rep.subrepInclusion hN hi = f := by
  refine ⟨⟨f.1.codRestrict N hf, fun R g => LinearMap.ext fun x => hi R ?_⟩, rfl⟩
  have h : ∀ y, N.subtype.baseChange R ((f.1.codRestrict N hf).baseChange R y) =
      f.1.baseChange R y := fun y => by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rfl
  exact ((Rep.subrep_act hN hi R g _).trans (congrArg (V.act R g) (h x))).trans
    ((LinearMap.congr_fun (f.2 R g) x).trans (h _).symm)

end

end Published2.GroupFunctor.SubrepTest
