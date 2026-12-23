/-
Tests for the groupoid of knowledgeable Frobenius algebras.
-/
import Canon.Published3.OpenClosed.KnowledgeableGroupoid
import Canon.Lemmas.OpenClosedTFT.GeneratorValues
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tests for the groupoid of knowledgeable Frobenius algebras

The complex numbers are a knowledgeable Frobenius algebra for every open form `s ≠ 0` with the
closed form `s ^ 2`.  Two of them are isomorphic only if the open forms agree, although the closed
algebras for `s` and `-s` are the same, and each has only the identity as automorphism.

Every homomorphism of Frobenius algebras is bijective, so the groupoid is the whole category.
-/

namespace Published3.OpenClosed.KnowledgeableGroupoidSanity

open CategoryTheory OpenClosedTQFT

/-- The scalars with the open forms `s` and `t` are isomorphic if and only if `s = t`. -/
theorem nonempty_scalarData_iff (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    Nonempty ((knowledgeableGroupoid ℂ).Hom (scalarData s hs) (scalarData t ht)) ↔ s = t := by
  constructor
  · rintro ⟨e⟩
    have h : t * 1 = s * 1 :=
      (congrArg (scalarData t ht).openCounit (map_one e.openEquiv)).symm.trans
        (e.openCounit_openEquiv 1)
    linear_combination -h
  · rintro rfl
    exact ⟨(knowledgeableGroupoid ℂ).id _⟩

/-- The closed algebras of the scalars with the open forms `s` and `-s` are the same. -/
theorem closedAlgebra_scalarData_neg (s : ℂ) (hs : s ≠ 0) :
    (scalarData (-s) (neg_ne_zero.2 hs)).closedAlgebra = (scalarData s hs).closedAlgebra := by
  simp [scalarData]

/-- The scalars have only one automorphism. -/
theorem subsingleton_aut_scalarData (s : ℂ) (hs : s ≠ 0) :
    Subsingleton ((knowledgeableGroupoid ℂ).Hom (scalarData s hs) (scalarData s hs)) := by
  constructor
  rintro ⟨c, o, -, -, -⟩ ⟨c', o', -, -, -⟩
  have hu : ∀ f g : ℂ ≃ₐ[ℂ] ℂ, f = g := fun f g => AlgEquiv.ext fun z =>
    (f.commutes z).trans (g.commutes z).symm
  obtain rfl : c = c' := hu c c'
  obtain rfl : o = o' := hu o o'
  rfl

open scoped TensorProduct in
/-- A homomorphism of Frobenius algebras is bijective.  Here `s` and `t` are the coproducts of the
units, the elements dual to the forms `ε` and `δ`. -/
theorem bijective_of_frobenius {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] {ε : A →ₗ[k] k} {δ : B →ₗ[k] k} {s : A ⊗[k] A} {t : B ⊗[k] B}
    (hs : ∀ a, TensorProduct.lid k A ((ε ∘ₗ LinearMap.mulLeft k a).rTensor A s) = a)
    (ht : ∀ b, TensorProduct.lid k B ((δ ∘ₗ LinearMap.mulLeft k b).rTensor B t) = b)
    {f : A →ₐ[k] B} (hf : ∀ a, δ (f a) = ε a)
    (hst : TensorProduct.map f.toLinearMap f.toLinearMap s = t) : Function.Bijective f := by
  constructor
  · intro a b h
    rw [← hs a, ← hs b]
    congr 3
    ext c
    simp [← hf, h]
  · intro b
    have key (r : A ⊗[k] A) :
        f (TensorProduct.lid k A
          ((δ ∘ₗ LinearMap.mulLeft k b ∘ₗ f.toLinearMap).rTensor A r)) =
        TensorProduct.lid k B ((δ ∘ₗ LinearMap.mulLeft k b).rTensor B
          (TensorProduct.map f.toLinearMap f.toLinearMap r)) := by
      induction r with
      | zero => simp
      | tmul x y => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    exact ⟨_, (key s).trans (by rw [hst, ht])⟩

end Published3.OpenClosed.KnowledgeableGroupoidSanity
