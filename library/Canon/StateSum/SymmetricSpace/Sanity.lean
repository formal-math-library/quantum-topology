/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RankModel
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.TriangleRotation
import Canon.StateSum.Spherical
import Canon.StateSum.SurfaceStateSpace
import Canon.StateSum.SymmetricSpace
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for the symmetric notation `V(a, b, c)`

* Permutations of the triangle.  Let the oriented edges of a triangle with vertices `0, 1, 2`
  carry labels, the label of an edge with the opposite direction being the dual label, and let
  `a, b, c` be the labels of the edges `1 → 2`, `2 → 0`, `0 → 1`.  The state space of the
  triangle is `V(a, b, c)`.  When the vertices are reordered by a permutation `σ`, the state
  space of the reordered triangle is `V` of the triple permuted by `σ` if `σ` is even, and of the
  permuted triple of the dual labels if `σ` is odd (`H_comp_perm`); for the rotation one gets
  `V(b, c, a)` and for the reflections `V(b̂, â, ĉ)`, `V(ĉ, b̂, â)`, `V(â, ĉ, b̂)`.
* Values.  For the model in which the triangle with labels `x, y, z` has a state space of
  dimension `r x y z`, the space `V(a, b, c)` has dimension `r a b̂ c`; with integer labels,
  the dual `x̂ = -x` and a state space of dimension one exactly when `y = x + 2 z + 1`, the
  space `V(1, -6, 2)` has dimension one and `V(1, 6, 2)` is zero.
* The model of a spherical category, the labels being the simple objects and the dual label
  the dual object: `V(a, b, c)` is the space of morphisms `b̂ ⟶ a ⊗ c`, and the pivotal structure
  gives a linear isomorphism `V(a, b, c) ≃ V(b, c, a)`.
-/

namespace StateSum

namespace SymmetricSpaceSanity

open CategoryTheory MonoidalCategory

universe u v w

section Triangle

variable {k : Type u} [Field k] {I : Type v} [InvolutiveStar I] (M : Model.{u, v, w} k I)
  {ℓ : Fin 3 → Fin 3 → I}

/-- **The triangle in symmetric notation.**  Let `ℓ i j` be the label of the edge of a triangle
from the vertex `i` to the vertex `j`, the opposite direction carrying the dual label.  The state
space `H(ℓ 1 2, ℓ 0 2, ℓ 0 1)` of the triangle is `V(a, b, c)` for the labels `a = ℓ 1 2`,
`b = ℓ 2 0`, `c = ℓ 0 1` that one reads going round the triangle. -/
theorem H_eq_symmetricSpace (hℓ : ∀ i j, i ≠ j → ℓ j i = star (ℓ i j)) :
    M.H (ℓ 1 2) (ℓ 0 2) (ℓ 0 1) = M.symmetricSpace (ℓ 1 2) (ℓ 2 0) (ℓ 0 1) := by
  rw [Model.symmetricSpace, ← hℓ 2 0 (by decide)]

/-- **Even and odd permutations.**  Reorder the vertices of the triangle by a permutation `σ`:
the new triangle has the vertices `σ 0, σ 1, σ 2` in this order, and its edges `∂₀`, `∂₁`, `∂₂`
carry the labels `ℓ (σ 1) (σ 2)`, `ℓ (σ 0) (σ 2)`, `ℓ (σ 0) (σ 1)`.  Write `s i` for the label
of the edge opposite to the vertex `i`, read in the direction `i + 1 → i + 2`, so that the
triangle itself has the state space `V(s 0, s 1, s 2)`.  If `σ` is even, the reordered triangle
has the state space `V(s (σ 0), s (σ 1), s (σ 2))`: the three labels are permuted by `σ`.  If
`σ` is odd, it has the state space `V` of the permuted triple of the dual labels. -/
theorem H_comp_perm (hℓ : ∀ i j, i ≠ j → ℓ j i = star (ℓ i j))
    (σ : Equiv.Perm (Fin 3)) :
    M.H (ℓ (σ 1) (σ 2)) (ℓ (σ 0) (σ 2)) (ℓ (σ 0) (σ 1)) =
      if Equiv.Perm.sign σ = 1 then
        M.symmetricSpace (ℓ (σ 0 + 1) (σ 0 + 2)) (ℓ (σ 1 + 1) (σ 1 + 2))
          (ℓ (σ 2 + 1) (σ 2 + 2))
      else
        M.symmetricSpace (star (ℓ (σ 0 + 1) (σ 0 + 2))) (star (ℓ (σ 1 + 1) (σ 1 + 2)))
          (star (ℓ (σ 2 + 1) (σ 2 + 2))) := by
  have heven : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ = 1 →
      τ 1 = τ 0 + 1 ∧ τ 2 = τ 0 + 2 := by decide
  have hodd : ∀ τ : Equiv.Perm (Fin 3), Equiv.Perm.sign τ ≠ 1 →
      τ 1 = τ 0 + 2 ∧ τ 2 = τ 0 + 1 := by decide
  have h3 : ∀ x : Fin 3, x + 1 + 1 = x + 2 ∧ x + 2 + 1 = x ∧ x + 1 + 2 = x ∧ x + 2 + 2 = x + 1 ∧
      x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 2 := by decide
  obtain ⟨e1, e2, e3, e4, n1, n2, n3⟩ := h3 (σ 0)
  by_cases hσ : Equiv.Perm.sign σ = 1
  · obtain ⟨h1, h2⟩ := heven σ hσ
    rw [if_pos hσ, h1, h2, Model.symmetricSpace, e1, e3, e2, e4, hℓ _ _ n2.symm]
  · obtain ⟨h1, h2⟩ := hodd σ hσ
    rw [if_neg hσ, h1, h2, Model.symmetricSpace, e1, e3, e2, e4, star_star, hℓ _ _ n3, hℓ _ _ n2.symm,
      hℓ _ _ n1.symm]

/-- The rotation and the three reflections.  For the triangle with the labels `a`, `b`, `c` on
the edges `1 → 2`, `2 → 0`, `0 → 1`, whose state space is `V(a, b, c)`, the triangle with the
vertices in the order `1, 2, 0` has the state space `V(b, c, a)`, and those with the vertices in
the orders `1, 0, 2`, then `2, 1, 0`, then `0, 2, 1` have the state spaces `V(b̂, â, ĉ)`,
`V(ĉ, b̂, â)` and `V(â, ĉ, b̂)`. -/
theorem H_rotate_reflect
    (hℓ : ∀ i j, i ≠ j → ℓ j i = star (ℓ i j)) {a b c : I} (ha : ℓ 1 2 = a) (hb : ℓ 2 0 = b)
    (hc : ℓ 0 1 = c) :
    M.H (ℓ 2 0) (ℓ 1 0) (ℓ 1 2) = M.symmetricSpace b c a ∧
      M.H (ℓ 0 2) (ℓ 1 2) (ℓ 1 0) = M.symmetricSpace (star b) (star a) (star c) ∧
      M.H (ℓ 1 0) (ℓ 2 0) (ℓ 2 1) = M.symmetricSpace (star c) (star b) (star a) ∧
      M.H (ℓ 2 1) (ℓ 0 1) (ℓ 0 2) = M.symmetricSpace (star a) (star c) (star b) := by
  have h10 : ℓ 1 0 = star c := by rw [hℓ 0 1 (by decide), hc]
  have h02 : ℓ 0 2 = star b := by rw [hℓ 2 0 (by decide), hb]
  have h21 : ℓ 2 1 = star a := by rw [hℓ 1 2 (by decide), ha]
  simp only [Model.symmetricSpace, h10, h02, h21, ha, hb, hc, star_star, and_self]

/-- The space `V(a, b, c)` is the triangle space from which the state space of a labelled surface
is built. -/
theorem symmetricSpace_eq_symmetricTriangleSpace (M : Model.{u, v, u} k I)
    (a b c : I) :
    M.symmetricSpace a b c =
      (symmetricTriangleSpace (fun x y z => ModuleCat.of k (M.H x y z)) a b c : Type u) :=
  rfl

end Triangle

section Values

/-- For the model in which the triangle with labels `x`, `y`, `z` has a state space of dimension
`r x y z`, the space `V(a, b, c)` has the dimension `r a b̂ c`. -/
theorem finrank_symmetricSpace_rankModel (k : Type u) [Field k] {I : Type v}
    [InvolutiveStar I] (r : I → I → I → ℕ) (a b c : I) :
    Module.finrank k ((rankModel k r).symmetricSpace a b c) = r a (star b) c :=
  finrank_rankModel_H k r a (star b) c

/-- Values.  Let the labels be the integers with the dual `x̂ = -x`, and let the triangle with
labels `x`, `y`, `z` have a state space of dimension one when `y = x + 2 z + 1` and zero
otherwise.  Then `V(1, -6, 2) = H(1, 6, 2)` has dimension one, and `V(1, 6, 2) = H(1, -6, 2)` is
zero. -/
theorem finrank_symmetricSpace_rankModel_int :
    letI : InvolutiveStar ℤ := { star := Neg.neg, star_involutive := neg_neg }
    Module.finrank ℚ ((rankModel ℚ fun x y z : ℤ =>
        if y = x + 2 * z + 1 then 1 else 0).symmetricSpace 1 (-6) 2) = 1 ∧
      Module.finrank ℚ ((rankModel ℚ fun x y z : ℤ =>
        if y = x + 2 * z + 1 then 1 else 0).symmetricSpace 1 6 2) = 0 := by
  let _ : InvolutiveStar ℤ := { star := Neg.neg, star_involutive := neg_neg }
  rw [finrank_symmetricSpace_rankModel, finrank_symmetricSpace_rankModel]
  decide

/-- The same values without dimensions: `V(1, -6, 2)` has more than one element, and `V(1, 6, 2)`
has only one. -/
theorem nontrivial_symmetricSpace_rankModel_int :
    letI : InvolutiveStar ℤ := { star := Neg.neg, star_involutive := neg_neg }
    Nontrivial ((rankModel ℚ fun x y z : ℤ =>
        if y = x + 2 * z + 1 then 1 else 0).symmetricSpace 1 (-6) 2) ∧
      Subsingleton ((rankModel ℚ fun x y z : ℤ =>
        if y = x + 2 * z + 1 then 1 else 0).symmetricSpace 1 6 2) :=
  let _ : InvolutiveStar ℤ := { star := Neg.neg, star_involutive := neg_neg }
  ⟨Module.nontrivial_of_finrank_pos (R := ℚ)
      (lt_of_lt_of_eq Nat.zero_lt_one finrank_symmetricSpace_rankModel_int.1.symm),
    Module.finrank_zero_iff.1 finrank_symmetricSpace_rankModel_int.2⟩

end Values

section Category

variable (k : Type u) [Field k] (C : Type v) [Category.{w} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

variable {C}
variable [InvolutiveStar {X : C // IsSimpleObject k X}]
  (e : ∀ x : {X : C // IsSimpleObject k X},
    ((star x : {X : C // IsSimpleObject k X}) : C) ≅ ((x : C)ᘁ : C))

/-- **The model of a spherical category.**  For the state sum model of an additive spherical
category, whose labels are the simple objects and whose triangle with labels `x`, `y`, `z` has
the state space of the morphisms `y ⟶ x ⊗ z`, and for an involution of the labels that sends a
simple object to an object isomorphic to its dual, `V(a, b, c)` is the space of the morphisms
`b̂ ⟶ a ⊗ c`, and it is linearly isomorphic to the space of the morphisms from the dual object
of `b`. -/
noncomputable def symmetricSpaceEquivDual (a b c : {X : C // IsSimpleObject k X}) :
    (categoryModel k C).symmetricSpace a b c ≃ₗ[k] (((b : C)ᘁ : C) ⟶ (a : C) ⊗ (c : C)) :=
  Linear.homCongr k (e b) (Iso.refl _)

/-- **Cyclic symmetry.**  In the model of a spherical category the space `V(a, b, c)` is
isomorphic to `V(b, c, a)`: the pivotal structure rotates a morphism `b̂ ⟶ a ⊗ c` into a morphism
`ĉ ⟶ b ⊗ a`, and the rotation is a linear isomorphism. -/
noncomputable def symmetricSpaceRotate (a b c : {X : C // IsSimpleObject k X}) :
    (categoryModel k C).symmetricSpace a b c ≃ₗ[k]
      (categoryModel k C).symmetricSpace b c a :=
  (symmetricSpaceEquivDual k e a b c).trans
    ((PivotalCategoryB.triangleRotateLinearEquiv k (a : C) (b : C) (c : C)).trans
      (symmetricSpaceEquivDual k e b c a).symm)

/-- The rotation `V(a, b, c) ≃ V(b, c, a)` is, after the identifications of `b̂` and `ĉ` with the
dual objects, the composite of the coevaluation of `b`, the morphism `f : b̂ ⟶ a ⊗ c`, and the
evaluation `c ⊗ ĉ ⟶ 𝟙` of the pivotal structure. -/
theorem symmetricSpaceRotate_apply (a b c : {X : C // IsSimpleObject k X})
    (f : (categoryModel k C).symmetricSpace a b c) :
    symmetricSpaceEquivDual k e b c a (symmetricSpaceRotate k e a b c f) =
      (λ_ ((c : C)ᘁ : C)).inv ≫ η_ (b : C) ((b : C)ᘁ : C) ▷ ((c : C)ᘁ : C) ≫
        (α_ (b : C) ((b : C)ᘁ : C) ((c : C)ᘁ : C)).hom ≫
          (b : C) ◁ (symmetricSpaceEquivDual k e a b c f ▷ ((c : C)ᘁ : C)) ≫
            (b : C) ◁ (α_ (a : C) (c : C) ((c : C)ᘁ : C)).hom ≫
              (b : C) ◁ ((a : C) ◁ ((PivotalCategoryB.pivotalIso (c : C)).hom ▷ ((c : C)ᘁ : C) ≫
                ε_ ((c : C)ᘁ : C) (((c : C)ᘁ : C)ᘁ : C))) ≫ (b : C) ◁ (ρ_ (a : C)).hom := by
  rw [symmetricSpaceRotate, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact PivotalCategoryB.triangleRotateEquiv_apply _

end Category

end SymmetricSpaceSanity

end StateSum
