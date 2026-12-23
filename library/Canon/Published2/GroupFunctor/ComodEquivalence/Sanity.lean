/-
Tests of the monoidal equivalence of comodules and representations.
-/
import Canon.Comodule.Symmetric
import Canon.Lemmas.Links2.GroupFunctor.LineComodule
import Canon.Published2.GroupFunctor.ComodEquivalence

/-!
# Tests: the equivalence of comodules and representations

* The equivalence keeps the vector spaces and the linear maps, and so do its unit and counit.
* The comparison of tensor products is the identity of vector spaces, and the equivalence is
  braided.
* The morphisms of two representations are the morphisms of the comodules.
* For the multiplicative group the comodule of the variable `T` gives a nontrivial character.
-/

namespace Published2.GroupFunctor.ComodEquivalenceTest

universe u

open CategoryTheory TensorProduct MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

theorem unit_apply (M : Comod.{u, u, u} k H) (m : M) :
    Comod.Hom.toLinearMap ((Rep.comodEquivalence k H).unit.app M) m = m := rfl

theorem counit_apply (V : Rep (AffineGroup.points k H)) (v : V) :
    Rep.Hom.toLinearMap ((Rep.comodEquivalence k H).counit.app V) v = v := rfl

theorem functor_map_apply {M N : Comod.{u, u, u} k H} (f : M ⟶ N) (m : M) :
    Rep.Hom.toLinearMap ((Rep.comodEquivalence k H).functor.map f) m = f.1 m := rfl

/-- The comparison of the tensor products is the identity. -/
theorem μ_apply (M N : Comod.{u, u, u} k H) (m : M) (n : N) :
    Rep.Hom.toLinearMap (μ (Rep.ofComod k H) M N) (m ⊗ₜ[k] n) = m ⊗ₜ[k] n := rfl

/-- The comparison of the units is the identity. -/
theorem ε_apply (c : k) : Rep.Hom.toLinearMap (ε (Rep.ofComod k H)) c = c := rfl

/-- The equivalence carries the flip of comodules to the flip of representations. -/
instance : (Rep.ofComod k H).Braided where
  braided _ _ := Rep.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- A linear map is a morphism of representations if and only if it is one of comodules. -/
theorem mem_homSubmodule_iff {M N : Comod.{u, u, u} k H} (f : M →ₗ[k] N) :
    f ∈ Rep.homSubmodule ((Rep.comodEquivalence k H).functor.obj M)
      ((Rep.comodEquivalence k H).functor.obj N) ↔ N.coact ∘ₗ f = f.rTensor H ∘ₗ M.coact := by
  refine ⟨fun hf => ?_, fun hf => ((Rep.ofComod k H).map (X := M) (Y := N) ⟨f, hf⟩).2⟩
  let f' : (Rep.ofComod k H).obj M ⟶ (Rep.ofComod k H).obj N := ⟨f, hf⟩
  refine LinearMap.ext fun m => ?_
  have h := LinearMap.congr_fun ((Rep.toComod k H).map f').2 m
  exact (comm_comodHom_universalPoint N (f m)).symm.trans (h.trans
    (congrArg (f.rTensor H) (comm_comodHom_universalPoint M m)))

/-! ### Characters of the multiplicative group -/

/-- The equivalence sends the comodule of the variable `T` of the Laurent polynomials to the
character of the multiplicative group by which a point acts as its value at `T`. -/
theorem line_act (R : CommAlgCat.{u} k) (g : AffineGroup.Points k (LaurentPolynomial k) R) (c : k) :
    ((Rep.comodEquivalence k _).functor.obj (groupLikeLine _ (isGroupLikeElem_T k))).act R g
      (1 ⊗ₜ c) = g.hom (LaurentPolynomial.T 1) ⊗ₜ[k] c :=
  (comodHom_apply (groupLikeLine _ (isGroupLikeElem_T k)) g c).trans rfl

/-- This character is not trivial. -/
theorem isEmpty_line_iso : IsEmpty ((Rep.comodEquivalence k _).functor.obj
    (groupLikeLine _ (isGroupLikeElem_T k)) ≅ 𝟙_ (Rep (AffineGroup.points k _))) := by
  refine ⟨fun e => ?_⟩
  let H := LaurentPolynomial k
  let f : k →ₗ[k] k := Rep.Hom.toLinearMap e.hom
  have h₁ := LinearMap.congr_fun (e.hom.2 (CommAlgCat.of k H) (universalPoint k H)) (1 ⊗ₜ (1 : k))
  have h₂ := congrArg (f.baseChange H) (line_act (CommAlgCat.of k H) (universalPoint k H) 1)
  have h₃ : (1 : H) ⊗ₜ[k] f 1 = (LaurentPolynomial.T 1 : H) ⊗ₜ f 1 := h₁.trans h₂
  have h₄ := congrArg (TensorProduct.rid k H) h₃
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul] at h₄
  have hf : f 1 ≠ 0 := fun h => one_ne_zero (α := k)
    ((LinearMap.congr_fun (congrArg Rep.Hom.toLinearMap e.hom_inv_id) (1 : k)).symm.trans
      ((congrArg (Rep.Hom.toLinearMap e.inv) h).trans (map_zero _)))
  have h₅ := congrArg LaurentPolynomial.degree (smul_right_injective H hf h₄)
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h₅
  exact absurd h₅ (by decide)

end

end Published2.GroupFunctor.ComodEquivalenceTest
