/-
Tests for the grading of the bimodules over an algebra of degree one.
-/
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Links2.TensorCat.NonzeroTensor
import Canon.Lemmas.TensorCat.VecG.Colimits
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Published2.BimoduleGrading
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# Tests for the grading of a category of bimodules

* The free bimodule on an object of degree `g` has degree `g`; so the bimodules over an algebra of a
  faithfully graded tensor category are faithfully graded.
* The hypothesis is necessary: if the degrees of the underlying objects grade the bimodules over
  `A`, then `A` has degree `1`.
* Example: group-theoretical categories.
-/

namespace Published2.BimoduleGradingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat BimoduleGrading

universe w w' v u

section General

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (γ : TensorCat.Grading G C) {A : Mon C}

/-- The free bimodule `A ⊗ X ⊗ A` has the degree of `X`. -/
theorem degree_free (hA : γ.component 1 A.X) {g : G} {X : C} (hX : γ.component g X) :
    (grading γ A hA).component g (Bimod.free A A X) := by
  have h := γ.tensor_mem hA (γ.tensor_mem hX hA)
  rwa [one_mul, mul_one] at h

/-- The algebra must have degree `1`, if each bimodule has the degree of its underlying object. -/
theorem degree_eq_one (δ : TensorCat.Grading G (BimodCatB A))
    (hδ : ∀ g M, δ.component g M ↔ γ.component g ((BimodCatB.forget A).obj M)) :
    γ.component 1 A.X :=
  (hδ 1 _).1 δ.unit_mem

/-- The bimodules over a non-zero algebra of degree `1` of a faithfully graded tensor category are
faithfully graded. -/
theorem isFaithful (k : Type w') [Field k] [Linear k C] [IsTensor k C] (hγ : γ.IsFaithful)
    (hA : γ.component 1 A.X) (hA0 : ¬ IsZero A.X) : (grading γ A hA).IsFaithful := by
  intro g
  obtain ⟨X, hX, hX0⟩ := hγ g
  let F : BimodCatB A := Bimod.free A A X
  refine ⟨F, degree_free γ hA hX, fun h => ?_⟩
  exact not_isZero_tensor_of_isTensor k hA0 (not_isZero_tensor_of_isTensor k hX0 hA0)
    ((IsZero.iff_id_eq_zero _).2 (congrArg Bimod.Hom.hom (h.eq_of_src (𝟙 F) 0)))

end General

section GroupTheoretical

attribute [local instance] VecG.hasCoequalizers VecG.preservesColimits_tensorLeft
  VecG.preservesColimits_tensorRight VecG.isTensor

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G] {Z : Type w} [Group Z]
  (ω : groupCohomology.mulCocycles₃ G kˣ) {L : Subgroup G} {ψ : L → L → kˣ}
  (hψ : VecG.IsTwistedCochain ω L ψ) {φ : G →* Z}

/-- Example.  Let the homomorphism `φ` from `G` to `Z` be surjective and trivial on the subgroup
`L`. The group-theoretical category of the bimodules in `Vec_G^ω` over the twisted group algebra of
`L` is faithfully graded by `Z`. -/
theorem isFaithful_groupTheoretical (hφ : Function.Surjective φ) (hL : L ≤ φ.ker) :
    (grading (VecG.gradingOfHom φ) (VecG.twistedGroupAlgebra ω L ψ hψ)
      fun a => hL a.2).IsFaithful := by
  refine isFaithful _ k (fun z => ?_) _ fun h => ?_
  · obtain ⟨g, rfl⟩ := hφ z
    exact ⟨VecG.single k ω g, VecG.fibre_single φ g, VecG.not_isZero_single g⟩
  · have h0 := congrArg (fun f => VecG.mat f (1 : L) (1 : L)) ((IsZero.iff_id_eq_zero _).1 h)
    exact one_ne_zero ((VecG.mat_id_apply_self _ _).symm.trans h0)

end GroupTheoretical

end Published2.BimoduleGradingSanity
