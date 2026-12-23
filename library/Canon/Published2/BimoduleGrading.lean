/-
The grading of the bimodules over an algebra in the trivial component.
-/
import Canon.Lemmas.Links2.TensorCat.BimoduleGrading

/-!
# The grading of a category of bimodules

Let `A` be an algebra in the trivial component of a graded monoidal category.  The monoidal category
of `A`-bimodules inherits the grading.

* `Published2.BimoduleGrading.grading`.
-/

namespace Published2.BimoduleGrading

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

/-- **The grading of the bimodules over an algebra of degree one.**  Let `γ` be a grading of the
monoidal category `C` by the group `G` and `A` an algebra in the component of degree `1`.  The
monoidal category of `A`-bimodules, with the tensor product over `A`, is graded by `G`: a bimodule
has the degree `g` if its underlying object has it.

See more: egno-tensor-categories p.307
See more: eno-weakly-group-theoretical p.11 -/
noncomputable def grading {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (γ : TensorCat.Grading G C)
    (A : Mon C) (hA : γ.component 1 A.X) : TensorCat.Grading G (BimodCatB A) :=
  have := BimodCatB.monoidalPreadditiveB A
  have : IsIdempotentComplete C := by
    rw [← Idempotents.isIdempotentComplete_iff_opposite,
      Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
    exact fun _ _ _ => inferInstance
  .ofTensorAdditive (fun g => (γ.component g).inverseImage (BimodCatB.forget A))
    (fun hM hN => tensorBimodule_mem γ hM hN)
    (fun hgh _ _ hM hN f => Bimod.hom_ext _ _ (γ.eq_zero_of_ne hgh hM hN f.hom))
    (fun M => exists_bimodule_decomposition γ hA hA M)
    (fun _ _ _ b hb h => biproductBimodule_mem γ b hb h)

end Published2.BimoduleGrading
