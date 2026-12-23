/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.TensorCat.AdditiveSpherical
import Canon.TensorCat.TrianglePairing

/-!
# Tests for the canonical pairing of triangle state spaces

* The closed diagram.  The pairing of `f : b̂ ⟶ a ⊗ c` with `g : b ⟶ ĉ ⊗ â` is the value of the
  closed diagram obtained by joining `f` and `g`: the coevaluation `𝟙 ⟶ b ⊗ b̂`, then `g ⊗ f`,
  then the evaluations of `â ⊗ a` and of `ĉ ⊗ c` (`eq_closed_diagram`).
* The two readings of the trace.  The pairing is also the left trace of the endomorphism
  `b̂ ⟶ a ⊗ c ⟶ b̂` of `b̂` (`eq_leftTrace_comp`): both are the trace pairing `Θ` of Barrett and
  Westbury of the dual morphism `ĝ` with `f`.  The identification of the dual of `ĉ ⊗ â` with
  `a ⊗ c` is the pivotal isomorphism of `a ⊗ c` followed by the dual of the canonical
  isomorphism `(a ⊗ c)^ ≅ ĉ ⊗ â` (`dual_eq`).
* Values.  Every left trace is a canonical pairing: an endomorphism `h` of `a ⊗ c`, read as an
  element of `V(a, (a ⊗ c)^, c)`, pairs with the canonical element of `V(ĉ, (a ⊗ c)^^, â)` to
  the left trace of `h` (`pivotalIso_inv_comp_rightDualTensorIso`), and the identity pairs to
  the dimension of `a ⊗ c`.
* Properties.  A morphism may be moved from one argument to the other (`comp_tensorHom`); in a
  linear pivotal category the pairing is bilinear (`exists_bilinear`); in a non-degenerate
  category it is non-degenerate in each argument (`eq_zero_left`, `eq_zero_right`).
* Examples.  For finite-dimensional vector spaces the pairing of an endomorphism `h` of
  `V ⊗ W` with the canonical element is the trace of `h`.  In the pointed category of a group
  with the pivotal structure of a character `κ` the pairing of `f` and `g` is the product of
  their scalars, whatever `κ` is; for the character `n ↦ 2 ^ n` of the integers the right
  trace in place of the left one would give four times this product.
-/

namespace CategoryTheory

namespace PivotalCategoryB

namespace TrianglePairingSanity

open MonoidalCategory TensorCat

universe w v u

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **The other reading of the trace.**  The canonical pairing is also the left trace of the
endomorphism `b̂ ⟶ a ⊗ c ⟶ b̂` of `b̂`, the morphism `f` followed by the dual morphism of `g`. -/
theorem eq_leftTrace_comp {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    trianglePairing f g =
      leftTrace (f ≫ ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫
        (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫ rightAdjointMate g) := by
  rw [← leftTrace_comp_comm]
  simp only [trianglePairing, Category.assoc]

/-- The identification of the dual of `ĉ ⊗ â` with `a ⊗ c` that enters the dual morphism of `g`
is the pivotal isomorphism of `a ⊗ c` followed by the dual of the canonical isomorphism
`(a ⊗ c)^ ≅ ĉ ⊗ â`: the dual morphism of `g` is the pivotal isomorphism of `a ⊗ c` followed
by the dual of `b ⟶ ĉ ⊗ â ≅ (a ⊗ c)^`. -/
theorem dual_eq {a b c : C} (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫ (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫
        rightAdjointMate g =
      (pivotalIso (a ⊗ c)).hom ≫ rightAdjointMate (g ≫ (rightDualTensorIso a c).inv) := by
  rw [← pivotalIso_tensor, doubleDualTensorHom, comp_rightAdjointMate]
  simp

/-- The canonical pairing without the pivotal structure: the coevaluation of `b`, then
`b ⟶ ĉ ⊗ â ≅ (a ⊗ c)^` and `f : b̂ ⟶ a ⊗ c`, then the evaluation of `a ⊗ c`. -/
theorem eq_coevaluation {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    trianglePairing f g =
      η_ b (bᘁ : C) ≫ (g ≫ (rightDualTensorIso a c).inv) ▷ (bᘁ : C) ≫ ((a ⊗ c)ᘁ : C) ◁ f ≫
        ε_ (a ⊗ c) ((a ⊗ c)ᘁ : C) := by
  rw [trianglePairing, reassoc_of% (dual_eq g), leftTrace, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, Category.assoc, coevaluation_comp_rightAdjointMate_assoc]

/-- **The closed diagram.**  The canonical pairing of `f : b̂ ⟶ a ⊗ c` and `g : b ⟶ ĉ ⊗ â` is
the value of the closed diagram obtained by joining `f` and `g`: the coevaluation
`𝟙 ⟶ b ⊗ b̂`, then `g ⊗ f : b ⊗ b̂ ⟶ (ĉ ⊗ â) ⊗ (a ⊗ c)`, then the evaluation `â ⊗ a ⟶ 𝟙` in the
middle, then the evaluation `ĉ ⊗ c ⟶ 𝟙`.  The pivotal structure does not enter. -/
theorem eq_closed_diagram {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    trianglePairing f g =
      η_ b (bᘁ : C) ≫ (g ⊗ₘ f) ≫ (α_ (cᘁ : C) (aᘁ : C) (a ⊗ c)).hom ≫
        (cᘁ : C) ◁ ((α_ (aᘁ : C) a c).inv ≫ ε_ a (aᘁ : C) ▷ c ≫ (λ_ c).hom) ≫
          ε_ c (cᘁ : C) := by
  rw [eq_coevaluation, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation, tensorHom_def]
  monoidal

/-- **Every left trace is a canonical pairing.**  An endomorphism `h` of `a ⊗ c` gives the
element `(a ⊗ c)^^ ≅ a ⊗ c ⟶ a ⊗ c` of `V(a, (a ⊗ c)^, c)`, and its pairing with the canonical
isomorphism `(a ⊗ c)^ ≅ ĉ ⊗ â`, an element of `V(ĉ, (a ⊗ c)^^, â)`, is the left trace of `h`. -/
theorem pivotalIso_inv_comp_rightDualTensorIso {a c : C} (h : a ⊗ c ⟶ a ⊗ c) :
    trianglePairing ((pivotalIso (a ⊗ c)).inv ≫ h) (rightDualTensorIso a c).hom =
      leftTrace h := by
  rw [eq_coevaluation, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, leftTrace]

/-- The pairing of the two canonical elements is the dimension of `a ⊗ c`. -/
theorem pivotalIso_inv_rightDualTensorIso (a c : C) :
    trianglePairing (pivotalIso (a ⊗ c)).inv (rightDualTensorIso a c).hom = dim (a ⊗ c) := by
  rw [← Category.comp_id (pivotalIso (a ⊗ c)).inv, pivotalIso_inv_comp_rightDualTensorIso, dim]

omit [PivotalCategoryB C] in
/-- The nested evaluations of `(ĉ ⊗ â) ⊗ (a ⊗ c)` are compatible with a change of labels. -/
theorem nestedEvaluation_natural {a a' c c' : C} (h : a ⟶ a') (k : c ⟶ c') :
    (rightAdjointMate k ⊗ₘ rightAdjointMate h) ▷ (a ⊗ c) ≫ (α_ (cᘁ : C) (aᘁ : C) (a ⊗ c)).hom ≫
        (cᘁ : C) ◁ ((α_ (aᘁ : C) a c).inv ≫ ε_ a (aᘁ : C) ▷ c ≫ (λ_ c).hom) ≫ ε_ c (cᘁ : C) =
      ((c'ᘁ : C) ⊗ (a'ᘁ : C)) ◁ (h ⊗ₘ k) ≫ (α_ (c'ᘁ : C) (a'ᘁ : C) (a' ⊗ c')).hom ≫
        (c'ᘁ : C) ◁ ((α_ (a'ᘁ : C) a' c').inv ≫ ε_ a' (a'ᘁ : C) ▷ c' ≫ (λ_ c').hom) ≫
          ε_ c' (c'ᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (c'ᘁ : C) ◁ ((rightAdjointMate h ▷ a) ▷ c) ⊗≫
          (rightAdjointMate k ▷ (((aᘁ : C) ⊗ a) ⊗ c) ≫ (cᘁ : C) ◁ (ε_ a (aᘁ : C) ▷ c)) ⊗≫
            ε_ c (cᘁ : C) := by
      rw [tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ (c'ᘁ : C) ◁ ((rightAdjointMate h ▷ a) ▷ c) ⊗≫
          ((c'ᘁ : C) ◁ (ε_ a (aᘁ : C) ▷ c) ≫ rightAdjointMate k ▷ (𝟙_ C ⊗ c)) ⊗≫
            ε_ c (cᘁ : C) := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c'ᘁ : C) ◁ ((rightAdjointMate h ▷ a ≫ ε_ a (aᘁ : C)) ▷ c) ⊗≫
          (rightAdjointMate k ▷ c ≫ ε_ c (cᘁ : C)) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (c'ᘁ : C) ◁ (((a'ᘁ : C) ◁ h ≫ ε_ a' (a'ᘁ : C)) ▷ c) ⊗≫
          ((c'ᘁ : C) ◁ k ≫ ε_ c' (c'ᘁ : C)) := by
      rw [rightAdjointMate_comp_evaluation, rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ (c'ᘁ : C) ◁ (((a'ᘁ : C) ◁ h) ▷ c) ⊗≫
          (c'ᘁ : C) ◁ (ε_ a' (a'ᘁ : C) ▷ c ≫ 𝟙_ C ◁ k) ⊗≫ ε_ c' (c'ᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (c'ᘁ : C) ◁ (((a'ᘁ : C) ◁ h) ▷ c) ⊗≫
          (c'ᘁ : C) ◁ (((a'ᘁ : C) ⊗ a') ◁ k ≫ ε_ a' (a'ᘁ : C) ▷ c') ⊗≫ ε_ c' (c'ᘁ : C) := by
      rw [whisker_exchange]
    _ = _ := by
      rw [tensorHom_def]
      monoidal

/-- **Change of labels.**  Morphisms `h : a ⟶ a'` and `k : c ⟶ c'` may be moved from one
argument to the other: `⟨f ≫ (h ⊗ k), g⟩ = ⟨f, g ≫ (k̂ ⊗ ĥ)⟩`, where `ĥ` and `k̂` are the dual
morphisms. -/
theorem comp_tensorHom {a a' b c c' : C} (f : (bᘁ : C) ⟶ a ⊗ c) (h : a ⟶ a') (k : c ⟶ c')
    (g : b ⟶ (c'ᘁ : C) ⊗ (a'ᘁ : C)) :
    trianglePairing (f ≫ (h ⊗ₘ k)) g =
      trianglePairing f (g ≫ (rightAdjointMate k ⊗ₘ rightAdjointMate h)) := by
  have e1 : g ⊗ₘ (f ≫ (h ⊗ₘ k)) = (g ⊗ₘ f) ≫ ((c'ᘁ : C) ⊗ (a'ᘁ : C)) ◁ (h ⊗ₘ k) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (g ≫ (rightAdjointMate k ⊗ₘ rightAdjointMate h)) ⊗ₘ f =
      (g ⊗ₘ f) ≫ (rightAdjointMate k ⊗ₘ rightAdjointMate h) ▷ (a ⊗ c) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [eq_closed_diagram, eq_closed_diagram, e1, e2, Category.assoc, Category.assoc,
    nestedEvaluation_natural]

/-- Every morphism `a ⊗ c ⟶ b̂` is the dual morphism `ĝ` of exactly one `g : b ⟶ ĉ ⊗ â`. -/
theorem dual_bijective (a b c : C) :
    Function.Bijective fun g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C) =>
      ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫ (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫
        rightAdjointMate g := by
  constructor
  · intro g g' h
    refine rightAdjointMate_injective ?_
    have h' : (((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫
        (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv) ≫ rightAdjointMate g =
        (((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫
          (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv) ≫ rightAdjointMate g' := by
      simpa only [Category.assoc] using h
    exact (cancel_epi _).1 h'
  · intro k
    obtain ⟨g, hg⟩ := rightAdjointMate_surjective
      ((rightDualTensorIso (cᘁ : C) (aᘁ : C)).hom ≫
        ((pivotalIso a).inv ⊗ₘ (pivotalIso c).inv) ≫ k)
    refine ⟨g, ?_⟩
    simp only [hg, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
      tensorHom_id, id_whiskerRight, Category.id_comp]

end Pivotal

section NonDegenerate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C]

/-- **Non-degeneracy.**  In a non-degenerate category a morphism `f : b̂ ⟶ a ⊗ c` whose
canonical pairing with every `g : b ⟶ ĉ ⊗ â` vanishes is zero. -/
theorem eq_zero_left (hC : IsNonDegenerate C) {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (h : ∀ g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C), trianglePairing f g = 0) : f = 0 := by
  refine (hC (a ⊗ c) (bᘁ : C)).2 f fun k => ?_
  obtain ⟨g, rfl⟩ := (dual_bijective a b c).2 k
  simpa only [trianglePairing, Category.assoc] using h g

/-- **Non-degeneracy.**  In a non-degenerate category a morphism `g : b ⟶ ĉ ⊗ â` whose
canonical pairing with every `f : b̂ ⟶ a ⊗ c` vanishes is zero. -/
theorem eq_zero_right (hC : IsNonDegenerate C) {a b c : C} (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C))
    (h : ∀ f : (bᘁ : C) ⟶ a ⊗ c, trianglePairing f g = 0) : g = 0 := by
  have h0 : ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫
      (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫ rightAdjointMate g = 0 :=
    (hC (a ⊗ c) (bᘁ : C)).1 _ fun f => by
      simpa only [trianglePairing, Category.assoc] using h f
  have h1 : rightAdjointMate (0 : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) = 0 := by
    simp [rightAdjointMate]
  refine (dual_bijective a b c).1 ?_
  simp only [h0, h1, Limits.comp_zero]

end NonDegenerate

section Linear

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

/-- **Bilinearity.**  In a linear pivotal category the canonical pairing is bilinear: it is a
bilinear form on `V(a, b, c) × V(ĉ, b̂, â)`. -/
theorem exists_bilinear (a b c : C) :
    ∃ B : ((bᘁ : C) ⟶ a ⊗ c) →ₗ[R] (b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) →ₗ[R] End (𝟙_ C),
      ∀ f g, B f g = trianglePairing f g :=
  ⟨LinearMap.mk₂ R (fun f g => trianglePairing f g)
    (fun f f' g => by
      simp only [trianglePairing, Preadditive.comp_add, leftTrace_add])
    (fun r f g => by
      simp only [trianglePairing, Linear.comp_smul, leftTrace_smul])
    (fun f g g' => by
      simp only [trianglePairing, rightAdjointMate_add, Preadditive.comp_add,
        Preadditive.add_comp, leftTrace_add])
    (fun r f g => by
      simp only [trianglePairing, rightAdjointMate_smul, Linear.comp_smul, Linear.smul_comp,
        leftTrace_smul]), fun _ _ => rfl⟩

end Linear

section Examples

/-- Example. For finite-dimensional vector spaces `V` and `W`, the canonical pairing of an
endomorphism `h` of `V ⊗ W`, read as an element of `V(V, (V ⊗ W)^, W)`, with the canonical
element is the trace of the linear map `h`. -/
theorem fgModuleCat (K : Type u) [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]
    {V W : FGModuleCat.{u} K} (h : V ⊗ W ⟶ V ⊗ W) :
    trianglePairing ((pivotalIso (V ⊗ W)).inv ≫ h) (rightDualTensorIso V W).hom =
      LinearMap.trace K (V ⊗ W : FGModuleCat.{u} K) h.hom.hom •
        𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  rw [pivotalIso_inv_comp_rightDualTensorIso, fgModuleCat_pivotal_leftTrace]

/-- Example. In the pointed category of an abelian group over a field, whose morphisms are
scalars, with the pivotal structure of a character `κ`, the canonical pairing of `f` and `g`
is the product of their scalars, whatever the character is. -/
theorem scalar_pointed {G : Type u} {k : Type v} [AddCommGroup G] [Field k]
    (c : Bicharacter G k) (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v) {x y z : Pointed c}
    (f : (yᘁ : Pointed c) ⟶ x ⊗ z) (g : y ⟶ (zᘁ : Pointed c) ⊗ (xᘁ : Pointed c)) :
    let _ := Pointed.pivotalOfCharacter (b := c) κ hκ
    Pointed.scalar (trianglePairing f g) = Pointed.scalar f * Pointed.scalar g := by
  intro _
  rw [trianglePairing, Pointed.scalar_leftTrace]
  simp only [Pointed.scalar_comp, Pointed.scalar_tensorHom, Pointed.scalar_pivotalIso_hom,
    Pointed.scalar_rightDualTensorIso_inv, Pointed.scalar_rightAdjointMate]
  have hd : (x ⊗ z).deg = x.deg + z.deg := rfl
  rw [hd, hκ, one_mul, ← Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul, mul_comm]

/-- Example. The trace of the pairing is the left one, which matters when the category is not
spherical. In the pointed category of the integers over the rational numbers, with the pivotal
structure of the character `n ↦ 2 ^ n`, take labels `a`, `b`, `c` of degrees `1`, `-1`, `0`.
The canonical pairing of morphisms `b̂ ⟶ a ⊗ c` and `b ⟶ ĉ ⊗ â` with scalar `1` is `1`; the
right trace of the same endomorphism of `a ⊗ c` is `4`. -/
theorem scalar_twoPow :
    let _ := Pointed.pivotalOfCharacter (b := Pointed.trivialBicharacter ℚ ℤ)
      Pointed.twoPowCharacter Pointed.twoPowCharacter_add
    ∀ (f : ((⟨-1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))ᘁ :
          Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⟶
        (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗
          (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)))
      (g : (⟨-1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⟶
        ((⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))ᘁ :
          Pointed (Pointed.trivialBicharacter ℚ ℤ)) ⊗
          ((⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ ℤ))ᘁ :
            Pointed (Pointed.trivialBicharacter ℚ ℤ))),
      Pointed.scalar f = 1 → Pointed.scalar g = 1 →
        Pointed.scalar (trianglePairing f g) = 1 ∧
          Pointed.scalar (rightTrace (((pivotalIso _).hom ⊗ₘ (pivotalIso _).hom) ≫
            (rightDualTensorIso _ _).inv ≫ rightAdjointMate g ≫ f)) = 4 := by
  intro _ f g hf hg
  refine ⟨by rw [scalar_pointed, hf, hg, one_mul], ?_⟩
  rw [Pointed.scalar_rightTrace]
  simp only [Pointed.scalar_comp, Pointed.scalar_tensorHom, Pointed.scalar_pivotalIso_hom,
    Pointed.scalar_rightDualTensorIso_inv, Pointed.scalar_rightAdjointMate, hf, hg,
    Pointed.deg_tensorObj]
  simp [Pointed.twoPowCharacter]
  norm_num

end Examples

end TrianglePairingSanity

end PivotalCategoryB

end CategoryTheory
