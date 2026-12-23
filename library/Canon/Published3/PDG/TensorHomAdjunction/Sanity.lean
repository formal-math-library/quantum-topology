/-
Tests of the tensor-hom adjunction for p-DG modules.
-/
import Canon.Lemmas.Links3.PDG.BimoduleExamples
import Canon.Published3.PDG.InductionAdjunction
import Canon.Published3.PDG.TensorHomAdjunction

/-!
# Tests of the tensor-hom adjunction for p-DG modules

* The bijection and its inverse on elements, and the counit.
* For the bimodule `A` along a morphism `B → A` it is the adjunction of induction and restriction.
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published3.PDG.TensorHomAdjunctionSanity

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (X : Bimodule A B)

/-- A morphism `f : X ⊗_B N → M` corresponds to `n ↦ (x ↦ f (x ⊗ n))`. -/
theorem homEquiv_apply {N : Mod B} {M : Mod A} (f : X.tensorFunctor.obj N ⟶ M) (n : N.carrier)
    (x : X.carrier) : ((X.adjunction.homEquiv N M f).toLinearMap n).1 x =
      f.toLinearMap ((X.relations N).mkQ (x ⊗ₜ[k] n)) := by
  rw [Bimodule.adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- A morphism `g : N → HOM_A(X, M)` corresponds to `x ⊗ n ↦ (g n)(x)`. -/
theorem homEquiv_symm_apply {N : Mod B} {M : Mod A} (g : N ⟶ X.homFunctor.obj M) (n : N.carrier)
    (x : X.carrier) : ((X.adjunction.homEquiv N M).symm g).toLinearMap
      ((X.relations N).mkQ (x ⊗ₜ[k] n)) = (g.toLinearMap n).1 x := by
  rw [Bimodule.adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The counit `X ⊗_B HOM_A(X, M) → M` is the evaluation `x ⊗ f ↦ f x`. -/
theorem counit_app_apply (M : Mod A) (f : (X.hom M).carrier) (x : X.carrier) :
    (X.adjunction.counit.app M).toLinearMap ((X.relations (X.hom M)).mkQ (x ⊗ₜ[k] f)) = f.1 x := by
  rw [← Adjunction.homEquiv_symm_id]
  exact homEquiv_symm_apply X (𝟙 (X.hom M)) f x

/-- For the bimodule `A` along `φ : B → A` the bijection is that of induction and restriction: the
transpose of `f` for the one takes the value at `1` of its transpose for the other. -/
theorem homEquiv_along_apply (φ : AlgHom B A) (h : φ.toNonUnitalAlgHom 1 = 1) {N : Mod B}
    {M : Mod A} (f : (inductionTensor φ).obj N ⟶ M) (n : N.carrier) :
    (((Bimodule.along φ h).adjunction.homEquiv N M
      (show (Bimodule.along φ h).tensorFunctor.obj N ⟶ M from ⟨f.toLinearMap, f.map_mem, f.map_d⟩)
        ).toLinearMap n).1 (1 : A.carrier) =
      (((inductionAdjunction φ).homEquiv N M f).toLinearMap n).1 := by
  rw [(inductionAdjunction φ).homEquiv_unit]
  exact homEquiv_apply (Bimodule.along φ h) _ n (1 : A.carrier)

end Published3.PDG.TensorHomAdjunctionSanity

end
