/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.Spherical
import Canon.StateSum.SphericalTrace.Sanity
import Canon.Lemmas.FurtherTheory.DefectTQFT.PermThreeRep
import Canon.Lemmas.StateSum.TracePairing
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Tests for the state sum model of a spherical category

The model `StateSum.categoryModel k C` of an additive spherical category is tested on the
defining property of its two partition functions, on its stated default, on Lemma 3.2 of the
source, and on the pointed categories of abelian groups.

* The defining property (`pos_tmul_eq_sum_iff`, `neg_tmul_eq_sum_iff`): when the two trace
  pairings that the definition inverts are perfect, a tensor is the value of the partition
  function exactly when its pairing with every pure tensor is the trace of the source.  In a
  non-degenerate category, the setting of the source, all trace pairings are perfect
  (`pos_tmul_eq_sum_iff_of_isNonDegenerate`, `neg_tmul_eq_sum_iff_of_isNonDegenerate`).
* The default (`pos_eq_zero_of_not_perfect`, `neg_eq_zero_of_not_perfect`): when one of the two
  trace pairings is not perfect, the partition function is zero.
* Lemma 3.2 of the source (`pos_comp_inducedHom`, `neg_comp_inducedHom`): in a non-degenerate
  category the partition functions commute with the isomorphisms of the state spaces that
  isomorphisms of the six labels induce.
* Pointed categories (`finrank_H_pointed`, `pos_pointed`, `neg_pointed`): the state spaces have
  dimension one or zero, and both partition functions multiply by the scalar of a pivotal
  isomorphism, the inverse of a dimension.  For the sign character of `ZMod 2`, a
  non-degenerate additive spherical category with an object of dimension `-1`, this gives the
  values `pos_sign`, `neg_sign` and a tetrahedron on which the two orientations differ
  (`pos_sign_unit`, `neg_sign_unit`).
* The unit object as a label (`pos_unitLabel`, `neg_unitLabel`): in a non-degenerate category,
  when the label `a` is the unit object, the partition functions divide by the dimension of one
  label, `e` for the positive and `b` for the negative tetrahedron.  For the two-dimensional
  representation of the symmetric group on three letters they halve
  (`exists_pos_permThreeRep`, `exists_neg_permThreeRep`).
-/

namespace StateSum

namespace CategoryModelSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB
open scoped TensorProduct

universe w v u

/-! ### The defining property, the default and Lemma 3.2 of the source -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The trace pairing of the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` is perfect: every
linear form on `Y ⟶ X` is `y ↦ tr (x ≫ y)` for exactly one morphism `x : X ⟶ Y`, where `tr` is
the trace of the category. -/
def PerfectPairing (X Y : C) : Prop :=
  ∀ φ : Module.Dual k (Y ⟶ X), ∃! x : X ⟶ Y, ∀ y : Y ⟶ X, sphericalTrace k X (x ≫ y) = φ y

/-- The isomorphism of Definition 3.1 of the source, as a linear map: isomorphisms
`φa : a ≅ a'`, `φb : b ≅ b'` and `φc : c ≅ c'` induce the map `x ↦ φb⁻¹ ≫ x ≫ (φa ⊗ φc)` from the
morphisms `b ⟶ a ⊗ c` to the morphisms `b' ⟶ a' ⊗ c'`. -/
def inducedHom {a b c a' b' c' : C} (φa : a ≅ a') (φb : b ≅ b') (φc : c ≅ c') :
    (b ⟶ a ⊗ c) →ₗ[k] (b' ⟶ a' ⊗ c') where
  toFun x := φb.inv ≫ x ≫ (φa.hom ⊗ₘ φc.hom)
  map_add' x y := by simp [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r x := by simp [Linear.smul_comp, Linear.comp_smul]

/-- The trace `tr (β ≫ (1 ⊗ δ) ≫ (α ⊗ 1) ≫ γ)` that the source assigns to the positively oriented
tetrahedron, with the associator in the middle. -/
noncomputable def posTrace {a b c d e f : C} (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : d ⊗ c ⟶ e)
    (γ : e ⊗ a ⟶ f) : k :=
  sphericalTrace k f (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ)

/-- The trace `tr (γ ≫ (α ⊗ 1) ≫ (1 ⊗ δ) ≫ β)` that the source assigns to the negatively oriented
tetrahedron, with the associator in the middle. -/
noncomputable def negTrace {a b c d e f : C} (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a) (β : d ⊗ b ⟶ f)
    (δ : c ⊗ a ⟶ b) : k :=
  sphericalTrace k f (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β)

/-- In a non-degenerate category, the setting of the source, every trace pairing is perfect, so
that the default of the definition is never used there. -/
theorem perfectPairing_of_isNonDegenerate (hC : IsNonDegenerate C) (X Y : C) :
    PerfectPairing k X Y := by
  have : Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom X Y
  have hl : Function.Injective ((Linear.comp X Y X).compr₂ (sphericalTrace k X)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact (hC X Y).1 f fun g => (sphericalTrace_eq_zero_iff k (f ≫ g)).1
      (congrArg (fun φ : (Y ⟶ X) →ₗ[k] k => φ g) hf)
  have hr : Function.Injective ((Linear.comp X Y X).compr₂ (sphericalTrace k X)).flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    exact (hC X Y).2 g fun f => (sphericalTrace_eq_zero_iff k (f ≫ g)).1
      (congrArg (fun φ : (X ⟶ Y) →ₗ[k] k => φ f) hg)
  exact (bijective_compr₂_comp_iff (sphericalTrace k) X Y).1
    (LinearMap.IsPerfPair.of_injective hl hr).bijective_left

/-- The defining property of the partition function of the positive tetrahedron.  When the
trace pairings of `e ⟶ d ⊗ c` and of `f ⟶ e ⊗ a` are perfect, the image of `β ⊗ δ` is the sum of
the tensors `α₀ i ⊗ γ₀ i` exactly when its pairing with every `α ⊗ γ` is the trace
`tr (β ≫ (1 ⊗ δ) ≫ (α ⊗ 1) ≫ γ)` of the source, `posTrace`. -/
theorem pos_tmul_eq_sum_iff (a b c d e f : {X : C // IsSimpleObject k X})
    (h₁ : PerfectPairing k e.1 (d.1 ⊗ c.1)) (h₂ : PerfectPairing k f.1 (e.1 ⊗ a.1))
    (β : f.1 ⟶ d.1 ⊗ b.1) (δ : b.1 ⟶ c.1 ⊗ a.1) {ι : Type*} (s : Finset ι)
    (α₀ : ι → (e.1 ⟶ d.1 ⊗ c.1)) (γ₀ : ι → (f.1 ⟶ e.1 ⊗ a.1)) :
    (categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ) = ∑ i ∈ s, α₀ i ⊗ₜ[k] γ₀ i ↔
      ∀ (α : d.1 ⊗ c.1 ⟶ e.1) (γ : e.1 ⊗ a.1 ⟶ f.1),
        ∑ i ∈ s, sphericalTrace k e.1 (α₀ i ≫ α) * sphericalTrace k f.1 (γ₀ i ≫ γ) =
          posTrace k β δ α γ := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  have hb₁ := (bijective_compr₂_comp_iff (sphericalTrace k) e.1 (d.1 ⊗ c.1)).2 h₁
  have hb₂ := (bijective_compr₂_comp_iff (sphericalTrace k) f.1 (e.1 ⊗ a.1)).2 h₂
  have hbij : Function.Bijective (tracePairing₂ (sphericalTrace k) e.1
      (d.1 ⊗ c.1) f.1 (e.1 ⊗ a.1)) :=
    dualDistrib_map_bijective _ _ hb₁ hb₂
  change inverseOrZero (tracePairing₂ (sphericalTrace k) e.1 (d.1 ⊗ c.1) f.1
      (e.1 ⊗ a.1))
    (posForm (sphericalTrace k) a.1 b.1 c.1 d.1 e.1 f.1 (β ⊗ₜ[k] δ)) = _ ↔ _
  unfold inverseOrZero
  rw [dif_pos hbij, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, eq_comm]
  change (TensorProduct.dualDistrib k _ _ ∘ₗ TensorProduct.map
    ((Linear.comp e.1 (d.1 ⊗ c.1) e.1).compr₂ (sphericalTrace k e.1))
    ((Linear.comp f.1 (e.1 ⊗ a.1) f.1).compr₂ (sphericalTrace k f.1))) _ = _ ↔ _
  rw [dualDistrib_map_sum_tmul_eq_iff]
  refine forall_congr' fun α => forall_congr' fun γ => ?_
  simp [posForm, posTrace]

/-- The defining property of the partition function of the negative tetrahedron.  When the
trace pairings of `f ⟶ d ⊗ b` and of `b ⟶ c ⊗ a` are perfect, the image of `α ⊗ γ` is the sum of
the tensors `β₀ i ⊗ δ₀ i` exactly when its pairing with every `β ⊗ δ` is the trace
`tr (γ ≫ (α ⊗ 1) ≫ (1 ⊗ δ) ≫ β)` of the source, `negTrace`. -/
theorem neg_tmul_eq_sum_iff (a b c d e f : {X : C // IsSimpleObject k X})
    (h₁ : PerfectPairing k f.1 (d.1 ⊗ b.1)) (h₂ : PerfectPairing k b.1 (c.1 ⊗ a.1))
    (α : e.1 ⟶ d.1 ⊗ c.1) (γ : f.1 ⟶ e.1 ⊗ a.1) {ι : Type*} (s : Finset ι)
    (β₀ : ι → (f.1 ⟶ d.1 ⊗ b.1)) (δ₀ : ι → (b.1 ⟶ c.1 ⊗ a.1)) :
    (categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ) = ∑ i ∈ s, β₀ i ⊗ₜ[k] δ₀ i ↔
      ∀ (β : d.1 ⊗ b.1 ⟶ f.1) (δ : c.1 ⊗ a.1 ⟶ b.1),
        ∑ i ∈ s, sphericalTrace k f.1 (β₀ i ≫ β) * sphericalTrace k b.1 (δ₀ i ≫ δ) =
          negTrace k α γ β δ := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  have hb₁ := (bijective_compr₂_comp_iff (sphericalTrace k) f.1 (d.1 ⊗ b.1)).2 h₁
  have hb₂ := (bijective_compr₂_comp_iff (sphericalTrace k) b.1 (c.1 ⊗ a.1)).2 h₂
  have hbij : Function.Bijective (tracePairing₂ (sphericalTrace k) f.1
      (d.1 ⊗ b.1) b.1 (c.1 ⊗ a.1)) :=
    dualDistrib_map_bijective _ _ hb₁ hb₂
  change inverseOrZero (tracePairing₂ (sphericalTrace k) f.1 (d.1 ⊗ b.1) b.1
      (c.1 ⊗ a.1))
    (negForm (sphericalTrace k) a.1 b.1 c.1 d.1 e.1 f.1 (α ⊗ₜ[k] γ)) = _ ↔ _
  unfold inverseOrZero
  rw [dif_pos hbij, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq, eq_comm]
  change (TensorProduct.dualDistrib k _ _ ∘ₗ TensorProduct.map
    ((Linear.comp f.1 (d.1 ⊗ b.1) f.1).compr₂ (sphericalTrace k f.1))
    ((Linear.comp b.1 (c.1 ⊗ a.1) b.1).compr₂ (sphericalTrace k b.1))) _ = _ ↔ _
  rw [dualDistrib_map_sum_tmul_eq_iff]
  refine forall_congr' fun β => forall_congr' fun δ => ?_
  simp [negForm, negTrace]

/-- The defining property of the partition function of the positive tetrahedron in the setting
of the source, a non-degenerate category: the image of `β ⊗ δ` is the sum of the tensors
`α₀ i ⊗ γ₀ i` exactly when its pairing with every `α ⊗ γ` is the trace
`tr (β ≫ (1 ⊗ δ) ≫ (α ⊗ 1) ≫ γ)` of the source. -/
theorem pos_tmul_eq_sum_iff_of_isNonDegenerate (hC : IsNonDegenerate C)
    (a b c d e f : {X : C // IsSimpleObject k X}) (β : f.1 ⟶ d.1 ⊗ b.1) (δ : b.1 ⟶ c.1 ⊗ a.1)
    {ι : Type*} (s : Finset ι) (α₀ : ι → (e.1 ⟶ d.1 ⊗ c.1)) (γ₀ : ι → (f.1 ⟶ e.1 ⊗ a.1)) :
    (categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ) = ∑ i ∈ s, α₀ i ⊗ₜ[k] γ₀ i ↔
      ∀ (α : d.1 ⊗ c.1 ⟶ e.1) (γ : e.1 ⊗ a.1 ⟶ f.1),
        ∑ i ∈ s, sphericalTrace k e.1 (α₀ i ≫ α) * sphericalTrace k f.1 (γ₀ i ≫ γ) =
          posTrace k β δ α γ :=
  pos_tmul_eq_sum_iff k a b c d e f (perfectPairing_of_isNonDegenerate k hC _ _)
    (perfectPairing_of_isNonDegenerate k hC _ _) β δ s α₀ γ₀

/-- The defining property of the partition function of the negative tetrahedron in the setting
of the source, a non-degenerate category: the image of `α ⊗ γ` is the sum of the tensors
`β₀ i ⊗ δ₀ i` exactly when its pairing with every `β ⊗ δ` is the trace
`tr (γ ≫ (α ⊗ 1) ≫ (1 ⊗ δ) ≫ β)` of the source. -/
theorem neg_tmul_eq_sum_iff_of_isNonDegenerate (hC : IsNonDegenerate C)
    (a b c d e f : {X : C // IsSimpleObject k X}) (α : e.1 ⟶ d.1 ⊗ c.1) (γ : f.1 ⟶ e.1 ⊗ a.1)
    {ι : Type*} (s : Finset ι) (β₀ : ι → (f.1 ⟶ d.1 ⊗ b.1)) (δ₀ : ι → (b.1 ⟶ c.1 ⊗ a.1)) :
    (categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ) = ∑ i ∈ s, β₀ i ⊗ₜ[k] δ₀ i ↔
      ∀ (β : d.1 ⊗ b.1 ⟶ f.1) (δ : c.1 ⊗ a.1 ⟶ b.1),
        ∑ i ∈ s, sphericalTrace k f.1 (β₀ i ≫ β) * sphericalTrace k b.1 (δ₀ i ≫ δ) =
          negTrace k α γ β δ :=
  neg_tmul_eq_sum_iff k a b c d e f (perfectPairing_of_isNonDegenerate k hC _ _)
    (perfectPairing_of_isNonDegenerate k hC _ _) α γ s β₀ δ₀

/-- The stated default for the positive tetrahedron: when one of the trace pairings of
`e ⟶ d ⊗ c` and of `f ⟶ e ⊗ a` is not perfect, the partition function is zero. -/
theorem pos_eq_zero_of_not_perfect (a b c d e f : {X : C // IsSimpleObject k X})
    (h : ¬ (PerfectPairing k e.1 (d.1 ⊗ c.1) ∧ PerfectPairing k f.1 (e.1 ⊗ a.1))) :
    (categoryModel k C).pos a b c d e f = 0 := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  change inverseOrZero (tracePairing₂ (sphericalTrace k) e.1 (d.1 ⊗ c.1) f.1
      (e.1 ⊗ a.1)) ∘ₗ
    posForm (sphericalTrace k) a.1 b.1 c.1 d.1 e.1 f.1 = 0
  by_cases hbij : Function.Bijective (tracePairing₂ (sphericalTrace k) e.1
      (d.1 ⊗ c.1) f.1 (e.1 ⊗ a.1))
  · by_cases hn : Nontrivial ((e.1 ⟶ d.1 ⊗ c.1) ⊗[k] (f.1 ⟶ e.1 ⊗ a.1))
    · obtain ⟨hb₁, hb₂⟩ := bijective_of_dualDistrib_map_bijective _ _ hbij
      exact absurd ⟨(bijective_compr₂_comp_iff (sphericalTrace k) e.1
          (d.1 ⊗ c.1)).1 hb₁,
        (bijective_compr₂_comp_iff (sphericalTrace k) f.1 (e.1 ⊗ a.1)).1 hb₂⟩ h
    · rw [not_nontrivial_iff_subsingleton] at hn
      exact LinearMap.ext fun x => Subsingleton.elim _ _
  · unfold inverseOrZero
    rw [dif_neg hbij, LinearMap.zero_comp]

/-- The stated default for the negative tetrahedron: when one of the trace pairings of
`f ⟶ d ⊗ b` and of `b ⟶ c ⊗ a` is not perfect, the partition function is zero. -/
theorem neg_eq_zero_of_not_perfect (a b c d e f : {X : C // IsSimpleObject k X})
    (h : ¬ (PerfectPairing k f.1 (d.1 ⊗ b.1) ∧ PerfectPairing k b.1 (c.1 ⊗ a.1))) :
    (categoryModel k C).neg a b c d e f = 0 := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  change inverseOrZero (tracePairing₂ (sphericalTrace k) f.1 (d.1 ⊗ b.1) b.1
      (c.1 ⊗ a.1)) ∘ₗ
    negForm (sphericalTrace k) a.1 b.1 c.1 d.1 e.1 f.1 = 0
  by_cases hbij : Function.Bijective (tracePairing₂ (sphericalTrace k) f.1
      (d.1 ⊗ b.1) b.1 (c.1 ⊗ a.1))
  · by_cases hn : Nontrivial ((f.1 ⟶ d.1 ⊗ b.1) ⊗[k] (b.1 ⟶ c.1 ⊗ a.1))
    · obtain ⟨hb₁, hb₂⟩ := bijective_of_dualDistrib_map_bijective _ _ hbij
      exact absurd ⟨(bijective_compr₂_comp_iff (sphericalTrace k) f.1
          (d.1 ⊗ b.1)).1 hb₁,
        (bijective_compr₂_comp_iff (sphericalTrace k) b.1 (c.1 ⊗ a.1)).1 hb₂⟩ h
    · rw [not_nontrivial_iff_subsingleton] at hn
      exact LinearMap.ext fun x => Subsingleton.elim _ _
  · unfold inverseOrZero
    rw [dif_neg hbij, LinearMap.zero_comp]

end General

section Lemma32

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- Lemma 3.2 of the source for the positive tetrahedron.  In a non-degenerate category the
partition function commutes with the isomorphisms of the state spaces that isomorphisms
`φa, …, φf` of the six labels induce: the square of the source commutes. -/
theorem pos_comp_inducedHom (hC : IsNonDegenerate C)
    (a b c d e f a' b' c' d' e' f' : {X : C // IsSimpleObject k X}) (φa : a.1 ≅ a'.1)
    (φb : b.1 ≅ b'.1) (φc : c.1 ≅ c'.1) (φd : d.1 ≅ d'.1) (φe : e.1 ≅ e'.1) (φf : f.1 ≅ f'.1) :
    (categoryModel k C).pos a' b' c' d' e' f' ∘ₗ
        TensorProduct.map (inducedHom k φd φf φb) (inducedHom k φc φb φa) =
      TensorProduct.map (inducedHom k φd φe φc) (inducedHom k φe φf φa) ∘ₗ
        (categoryModel k C).pos a b c d e f := by
  have hperf := perfectPairing_of_isNonDegenerate k hC
  have hcyc : ∀ (X Y : C) (g : X ⟶ Y) (h : Y ⟶ X),
      sphericalTrace k X (g ≫ h) = sphericalTrace k Y (h ≫ g) := fun X Y g h =>
    sphericalTrace_comp_comm k g h
  refine TensorProduct.ext' fun β δ => ?_
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset
    (show (e.1 ⟶ d.1 ⊗ c.1) ⊗[k] (f.1 ⟶ e.1 ⊗ a.1) from
      (categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ))
  have hR : (TensorProduct.map (inducedHom k φd φe φc) (inducedHom k φe φf φa) :
        (e.1 ⟶ d.1 ⊗ c.1) ⊗[k] (f.1 ⟶ e.1 ⊗ a.1) →ₗ[k] _)
        ((categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ)) =
      ∑ i ∈ s, (φe.inv ≫ i.1 ≫ (φd.hom ⊗ₘ φc.hom)) ⊗ₜ[k]
        (φf.inv ≫ i.2 ≫ (φe.hom ⊗ₘ φa.hom)) := by
    refine (congrArg _ hs).trans ?_
    rw [map_sum]
    rfl
  refine Eq.trans ?_ hR.symm
  change (categoryModel k C).pos a' b' c' d' e' f'
      ((φf.inv ≫ β ≫ (φd.hom ⊗ₘ φb.hom)) ⊗ₜ[k] (φb.inv ≫ δ ≫ (φc.hom ⊗ₘ φa.hom))) =
    ∑ i ∈ s, (φe.inv ≫ i.1 ≫ (φd.hom ⊗ₘ φc.hom)) ⊗ₜ[k] (φf.inv ≫ i.2 ≫ (φe.hom ⊗ₘ φa.hom))
  rw [pos_tmul_eq_sum_iff k a' b' c' d' e' f' (hperf _ _) (hperf _ _)]
  intro α γ
  have h0 := (pos_tmul_eq_sum_iff k a b c d e f (hperf _ _) (hperf _ _) β δ s
    (fun i => i.1) (fun i => i.2)).1 hs
    ((φd.hom ⊗ₘ φc.hom) ≫ α ≫ φe.inv) ((φe.hom ⊗ₘ φa.hom) ≫ γ ≫ φf.inv)
  unfold posTrace at h0 ⊢
  have hL : ∀ i : (e.1 ⟶ d.1 ⊗ c.1) × (f.1 ⟶ e.1 ⊗ a.1),
      sphericalTrace k e'.1 ((φe.inv ≫ i.1 ≫ (φd.hom ⊗ₘ φc.hom)) ≫ α) *
        sphericalTrace k f'.1 ((φf.inv ≫ i.2 ≫ (φe.hom ⊗ₘ φa.hom)) ≫ γ) =
      sphericalTrace k e.1 (i.1 ≫ ((φd.hom ⊗ₘ φc.hom) ≫ α ≫ φe.inv)) *
        sphericalTrace k f.1 (i.2 ≫ ((φe.hom ⊗ₘ φa.hom) ≫ γ ≫ φf.inv)) := fun i => by
    rw [Category.assoc φe.inv, hcyc e'.1 e.1 φe.inv, Category.assoc φf.inv,
      hcyc f'.1 f.1 φf.inv]
    simp only [Category.assoc]
  have hkey : (β ≫ (φd.hom ⊗ₘ φb.hom)) ≫ d'.1 ◁ (φb.inv ≫ δ ≫ (φc.hom ⊗ₘ φa.hom)) ≫
        (α_ d'.1 c'.1 a'.1).inv ≫ α ▷ a'.1 ≫ γ =
      β ≫ d.1 ◁ δ ≫ (α_ d.1 c.1 a.1).inv ≫ ((φd.hom ⊗ₘ φc.hom) ≫ α ≫ φe.inv) ▷ a.1 ≫
        (φe.hom ⊗ₘ φa.hom) ≫ γ := by
    simp only [← id_tensorHom, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
    have h1 : (φd.hom ⊗ₘ δ ≫ (φc.hom ⊗ₘ φa.hom)) =
        (𝟙 d.1 ⊗ₘ δ) ≫ (φd.hom ⊗ₘ (φc.hom ⊗ₘ φa.hom)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : ((φd.hom ⊗ₘ φc.hom) ≫ α ⊗ₘ φa.hom) =
        ((φd.hom ⊗ₘ φc.hom) ⊗ₘ φa.hom) ≫ (α ⊗ₘ 𝟙 a'.1) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    rw [h1, h2, Category.assoc, associator_inv_naturality_assoc, Category.assoc]
  rw [Finset.sum_congr rfl fun i _ => hL i, h0, Category.assoc φf.inv,
    hcyc f'.1 f.1 φf.inv, hkey]
  simp only [Category.assoc]

/-- Lemma 3.2 of the source for the negative tetrahedron.  In a non-degenerate category the
partition function commutes with the isomorphisms of the state spaces that isomorphisms
`φa, …, φf` of the six labels induce: the square of the source for the opposite orientation
commutes. -/
theorem neg_comp_inducedHom (hC : IsNonDegenerate C)
    (a b c d e f a' b' c' d' e' f' : {X : C // IsSimpleObject k X}) (φa : a.1 ≅ a'.1)
    (φb : b.1 ≅ b'.1) (φc : c.1 ≅ c'.1) (φd : d.1 ≅ d'.1) (φe : e.1 ≅ e'.1) (φf : f.1 ≅ f'.1) :
    (categoryModel k C).neg a' b' c' d' e' f' ∘ₗ
        TensorProduct.map (inducedHom k φd φe φc) (inducedHom k φe φf φa) =
      TensorProduct.map (inducedHom k φd φf φb) (inducedHom k φc φb φa) ∘ₗ
        (categoryModel k C).neg a b c d e f := by
  have hperf := perfectPairing_of_isNonDegenerate k hC
  have hcyc : ∀ (X Y : C) (g : X ⟶ Y) (h : Y ⟶ X),
      sphericalTrace k X (g ≫ h) = sphericalTrace k Y (h ≫ g) := fun X Y g h =>
    sphericalTrace_comp_comm k g h
  refine TensorProduct.ext' fun α γ => ?_
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset
    (show (f.1 ⟶ d.1 ⊗ b.1) ⊗[k] (b.1 ⟶ c.1 ⊗ a.1) from
      (categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ))
  have hR : (TensorProduct.map (inducedHom k φd φf φb) (inducedHom k φc φb φa) :
        (f.1 ⟶ d.1 ⊗ b.1) ⊗[k] (b.1 ⟶ c.1 ⊗ a.1) →ₗ[k] _)
        ((categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ)) =
      ∑ i ∈ s, (φf.inv ≫ i.1 ≫ (φd.hom ⊗ₘ φb.hom)) ⊗ₜ[k]
        (φb.inv ≫ i.2 ≫ (φc.hom ⊗ₘ φa.hom)) := by
    refine (congrArg _ hs).trans ?_
    rw [map_sum]
    rfl
  refine Eq.trans ?_ hR.symm
  change (categoryModel k C).neg a' b' c' d' e' f'
      ((φe.inv ≫ α ≫ (φd.hom ⊗ₘ φc.hom)) ⊗ₜ[k] (φf.inv ≫ γ ≫ (φe.hom ⊗ₘ φa.hom))) =
    ∑ i ∈ s, (φf.inv ≫ i.1 ≫ (φd.hom ⊗ₘ φb.hom)) ⊗ₜ[k] (φb.inv ≫ i.2 ≫ (φc.hom ⊗ₘ φa.hom))
  rw [neg_tmul_eq_sum_iff k a' b' c' d' e' f' (hperf _ _) (hperf _ _)]
  intro β δ
  have h0 := (neg_tmul_eq_sum_iff k a b c d e f (hperf _ _) (hperf _ _) α γ s
    (fun i => i.1) (fun i => i.2)).1 hs
    ((φd.hom ⊗ₘ φb.hom) ≫ β ≫ φf.inv) ((φc.hom ⊗ₘ φa.hom) ≫ δ ≫ φb.inv)
  unfold negTrace at h0 ⊢
  have hL : ∀ i : (f.1 ⟶ d.1 ⊗ b.1) × (b.1 ⟶ c.1 ⊗ a.1),
      sphericalTrace k f'.1 ((φf.inv ≫ i.1 ≫ (φd.hom ⊗ₘ φb.hom)) ≫ β) *
        sphericalTrace k b'.1 ((φb.inv ≫ i.2 ≫ (φc.hom ⊗ₘ φa.hom)) ≫ δ) =
      sphericalTrace k f.1 (i.1 ≫ ((φd.hom ⊗ₘ φb.hom) ≫ β ≫ φf.inv)) *
        sphericalTrace k b.1 (i.2 ≫ ((φc.hom ⊗ₘ φa.hom) ≫ δ ≫ φb.inv)) := fun i => by
    rw [Category.assoc φf.inv, hcyc f'.1 f.1 φf.inv, Category.assoc φb.inv,
      hcyc b'.1 b.1 φb.inv]
    simp only [Category.assoc]
  have hkey : (γ ≫ (φe.hom ⊗ₘ φa.hom)) ≫ (φe.inv ≫ α ≫ (φd.hom ⊗ₘ φc.hom)) ▷ a'.1 ≫
        (α_ d'.1 c'.1 a'.1).hom ≫ d'.1 ◁ δ ≫ β =
      γ ≫ α ▷ a.1 ≫ (α_ d.1 c.1 a.1).hom ≫ d.1 ◁ ((φc.hom ⊗ₘ φa.hom) ≫ δ ≫ φb.inv) ≫
        (φd.hom ⊗ₘ φb.hom) ≫ β := by
    simp only [← id_tensorHom, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
    have h1 : (α ≫ (φd.hom ⊗ₘ φc.hom) ⊗ₘ φa.hom) =
        (α ⊗ₘ 𝟙 a.1) ≫ ((φd.hom ⊗ₘ φc.hom) ⊗ₘ φa.hom) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : (φd.hom ⊗ₘ (φc.hom ⊗ₘ φa.hom) ≫ δ) =
        (φd.hom ⊗ₘ (φc.hom ⊗ₘ φa.hom)) ≫ (𝟙 d'.1 ⊗ₘ δ) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    rw [h1, h2, Category.assoc, associator_naturality_assoc, Category.assoc]
  rw [Finset.sum_congr rfl fun i _ => hL i, h0, Category.assoc φf.inv,
    hcyc f'.1 f.1 φf.inv, hkey]
  simp only [Category.assoc]

end Lemma32

/-! ### Pointed categories -/

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] (χ : Bicharacter G k)

/-- The label of degree `g` in the pointed category of an abelian group: the object of degree
`g`, whose endomorphisms are the scalars. -/
abbrev label (g : G) : {X : Pointed χ // IsSimpleObject k X} :=
  ⟨⟨g⟩, Pointed.bijective_algebraMap_end _⟩

variable [PivotalCategoryB (Pointed χ)] [IsAdditiveSpherical k (Pointed χ)]

/-- In the state sum model of the pointed category of an abelian group, the state space of the
triangle with labels of degrees `x, y, z` has dimension one when `y = x + z` and is zero
otherwise. -/
theorem finrank_H_pointed [DecidableEq G] (x y z : G) :
    Module.finrank k ((categoryModel k (Pointed χ)).H (label χ x) (label χ y) (label χ z)) =
      if y = x + z then 1 else 0 :=
  Pointed.finrank_hom (⟨y⟩ : Pointed χ) (⟨x⟩ ⊗ ⟨z⟩)

/-- In the state sum model of the pointed category of an abelian group, with any spherical
pivotal structure, the partition function of the positive tetrahedron sends `β ⊗ δ` to the
tensor of the two morphisms of scalar one, times the scalars of `β` and `δ` and the scalar of
the pivotal isomorphism of the label `e`, which is the inverse of the dimension of `e`. -/
theorem pos_pointed (a b c d e f : G) (he : e = d + c) (hf : f = e + a)
    (β : (⟨f⟩ : Pointed χ) ⟶ ⟨d⟩ ⊗ ⟨b⟩) (δ : (⟨b⟩ : Pointed χ) ⟶ ⟨c⟩ ⊗ ⟨a⟩) :
    (categoryModel k (Pointed χ)).pos (label χ a) (label χ b) (label χ c) (label χ d)
        (label χ e) (label χ f) (β ⊗ₜ[k] δ) =
      (Pointed.scalar (pivotalIso (⟨e⟩ : Pointed χ)).hom * Pointed.scalar β * Pointed.scalar δ) •
        (Pointed.ofScalar 1 he ⊗ₜ[k] Pointed.ofScalar 1 hf) := by
  have : ∀ X Y : Pointed χ, Module.Finite k (X ⟶ Y) := fun X Y => Pointed.finite_hom X Y
  have hT : ∀ (x y : Pointed χ) (u : x ⟶ y) (v : y ⟶ x),
      (Linear.comp x y x).compr₂ (sphericalTrace k x) u v =
        Pointed.scalar (pivotalIso x).inv * Pointed.scalar u * Pointed.scalar v := fun x y u v => by
    change sphericalTrace k x (u ≫ v) = _
    rw [Pointed.sphericalTrace_eq_scalar_mul, Pointed.scalar_comp, mul_assoc]
  have hb : ∀ x y : Pointed χ,
      Function.Bijective ((Linear.comp x y x).compr₂ (sphericalTrace k x)) := fun x y =>
    Pointed.bijective_of_apply_eq_mul_scalar _ (Pointed.scalar_pivotalIso_inv_ne_zero x) (hT x y)
  have hbij : Function.Bijective (tracePairing₂ (sphericalTrace k)
      (⟨e⟩ : Pointed χ) (⟨d⟩ ⊗ ⟨c⟩) ⟨f⟩ (⟨e⟩ ⊗ ⟨a⟩)) :=
    dualDistrib_map_bijective _ _ (hb _ _) (hb _ _)
  change inverseOrZero (tracePairing₂ (sphericalTrace k)
      (⟨e⟩ : Pointed χ) (⟨d⟩ ⊗ ⟨c⟩) ⟨f⟩ (⟨e⟩ ⊗ ⟨a⟩))
    (posForm (sphericalTrace k) (⟨a⟩ : Pointed χ) ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩ ⟨f⟩
      (β ⊗ₜ[k] δ)) = _
  unfold inverseOrZero
  rw [dif_pos hbij, LinearEquiv.coe_coe]
  refine (Pointed.symm_dualDistrib_map_apply _ _ (Pointed.scalar_pivotalIso_inv_ne_zero _)
    (Pointed.scalar_pivotalIso_inv_ne_zero _) (hT _ _) (hT _ _) he hf hbij _).trans ?_
  congr 1
  have h1 := Pointed.scalar_pivotalIso_hom_mul_inv (⟨e⟩ : Pointed χ)
  have h2 := Pointed.scalar_pivotalIso_inv_ne_zero (⟨e⟩ : Pointed χ)
  have h3 := Pointed.scalar_pivotalIso_inv_ne_zero (⟨f⟩ : Pointed χ)
  simp only [posForm, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Pointed.sphericalTrace_eq_scalar_mul, Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
    Pointed.scalar_whiskerRight, Pointed.scalar_associator_inv, Pointed.scalar_ofScalar]
  rw [div_eq_iff (mul_ne_zero h2 h3)]
  linear_combination (-(Pointed.scalar (pivotalIso (⟨f⟩ : Pointed χ)).inv * Pointed.scalar β *
    Pointed.scalar δ)) * h1

/-- In the state sum model of the pointed category of an abelian group, with any spherical
pivotal structure, the partition function of the negative tetrahedron sends `α ⊗ γ` to the
tensor of the two morphisms of scalar one, times the scalars of `α` and `γ` and the scalar of
the pivotal isomorphism of the label `b`, which is the inverse of the dimension of `b`. -/
theorem neg_pointed (a b c d e f : G) (hf : f = d + b) (hb : b = c + a)
    (α : (⟨e⟩ : Pointed χ) ⟶ ⟨d⟩ ⊗ ⟨c⟩) (γ : (⟨f⟩ : Pointed χ) ⟶ ⟨e⟩ ⊗ ⟨a⟩) :
    (categoryModel k (Pointed χ)).neg (label χ a) (label χ b) (label χ c) (label χ d)
        (label χ e) (label χ f) (α ⊗ₜ[k] γ) =
      (Pointed.scalar (pivotalIso (⟨b⟩ : Pointed χ)).hom * Pointed.scalar α * Pointed.scalar γ) •
        (Pointed.ofScalar 1 hf ⊗ₜ[k] Pointed.ofScalar 1 hb) := by
  have : ∀ X Y : Pointed χ, Module.Finite k (X ⟶ Y) := fun X Y => Pointed.finite_hom X Y
  have hT : ∀ (x y : Pointed χ) (u : x ⟶ y) (v : y ⟶ x),
      (Linear.comp x y x).compr₂ (sphericalTrace k x) u v =
        Pointed.scalar (pivotalIso x).inv * Pointed.scalar u * Pointed.scalar v := fun x y u v => by
    change sphericalTrace k x (u ≫ v) = _
    rw [Pointed.sphericalTrace_eq_scalar_mul, Pointed.scalar_comp, mul_assoc]
  have hbi : ∀ x y : Pointed χ,
      Function.Bijective ((Linear.comp x y x).compr₂ (sphericalTrace k x)) := fun x y =>
    Pointed.bijective_of_apply_eq_mul_scalar _ (Pointed.scalar_pivotalIso_inv_ne_zero x) (hT x y)
  have hbij : Function.Bijective (tracePairing₂ (sphericalTrace k)
      (⟨f⟩ : Pointed χ) (⟨d⟩ ⊗ ⟨b⟩) ⟨b⟩ (⟨c⟩ ⊗ ⟨a⟩)) :=
    dualDistrib_map_bijective _ _ (hbi _ _) (hbi _ _)
  change inverseOrZero (tracePairing₂ (sphericalTrace k)
      (⟨f⟩ : Pointed χ) (⟨d⟩ ⊗ ⟨b⟩) ⟨b⟩ (⟨c⟩ ⊗ ⟨a⟩))
    (negForm (sphericalTrace k) (⟨a⟩ : Pointed χ) ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩ ⟨f⟩
      (α ⊗ₜ[k] γ)) = _
  unfold inverseOrZero
  rw [dif_pos hbij, LinearEquiv.coe_coe]
  refine (Pointed.symm_dualDistrib_map_apply _ _ (Pointed.scalar_pivotalIso_inv_ne_zero _)
    (Pointed.scalar_pivotalIso_inv_ne_zero _) (hT _ _) (hT _ _) hf hb hbij _).trans ?_
  congr 1
  have h1 := Pointed.scalar_pivotalIso_hom_mul_inv (⟨b⟩ : Pointed χ)
  have h2 := Pointed.scalar_pivotalIso_inv_ne_zero (⟨f⟩ : Pointed χ)
  have h3 := Pointed.scalar_pivotalIso_inv_ne_zero (⟨b⟩ : Pointed χ)
  simp only [negForm, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Pointed.sphericalTrace_eq_scalar_mul, Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
    Pointed.scalar_whiskerRight, Pointed.scalar_associator_hom, Pointed.scalar_ofScalar]
  rw [div_eq_iff (mul_ne_zero h2 h3)]
  linear_combination (-(Pointed.scalar (pivotalIso (⟨f⟩ : Pointed χ)).inv * Pointed.scalar α *
    Pointed.scalar γ)) * h1

end Pointed

/-! ### The pointed category of `ZMod 2` with the sign character -/

section Values

/-- The pivotal structure of the sign character on the pointed category of `ZMod 2` over `ℚ`:
the pivotal isomorphism of the object of degree `1` is `-1`, so that this object has dimension
`-1`. -/
@[reducible] noncomputable def signPivotal :
    PivotalCategoryB (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) :=
  Pointed.pivotalOfCharacter Pointed.signCharacter Pointed.signCharacter_add

attribute [local instance] signPivotal

/-- The pointed category of `ZMod 2` over `ℚ` with the pivotal structure of the sign character
is an additive spherical category. -/
theorem isAdditiveSpherical_sign :
    IsAdditiveSpherical ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) where
  toIsSpherical := Pointed.isSpherical_pivotalOfCharacter _ _ Pointed.signCharacter_mul_self
  algebraMap_bijective := Pointed.bijective_algebraMap_end _
  finite_hom := Pointed.finite_hom

/-- The pointed category of `ZMod 2` over `ℚ` with the pivotal structure of the sign character
is non-degenerate, as the source requires. -/
theorem isNonDegenerate_sign :
    IsNonDegenerate (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) := fun _ _ =>
  ⟨fun f hf => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero _ _ f hf,
    fun g hg => Pointed.eq_zero_of_forall_leftTrace_comp_eq_zero' _ _ g hg⟩

attribute [local instance] isAdditiveSpherical_sign

/-- For the sign character and the labels `a = b = d = e = 1`, `c = f = 0`, the partition
function of the positive tetrahedron sends the tensor of the two morphisms of scalar one to
minus the tensor of the two morphisms of scalar one: the label `e` has dimension `-1`. -/
theorem pos_sign :
    (categoryModel ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).pos
        (label _ 1) (label _ 1) (label _ 0) (label _ 1) (label _ 1) (label _ 0)
        (Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) =
      -(Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) := by
  have hs : Pointed.scalar
      (pivotalIso (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).hom = -1 := by
    change ((Pointed.signCharacter 1 : ℚˣ) : ℚ) = -1
    rw [Pointed.signCharacter_one]
    simp
  refine (pos_pointed (Pointed.trivialBicharacter ℚ (ZMod 2)) 1 1 0 1 1 0 rfl rfl _ _).trans ?_
  rw [Pointed.scalar_ofScalar, Pointed.scalar_ofScalar, mul_one, mul_one, hs]
  exact neg_one_smul ℚ _

/-- For the sign character and the labels `a = b = d = e = 1`, `c = f = 0`, the partition
function of the negative tetrahedron sends the tensor of the two morphisms of scalar one to
minus the tensor of the two morphisms of scalar one: the label `b` has dimension `-1`. -/
theorem neg_sign :
    (categoryModel ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).neg
        (label _ 1) (label _ 1) (label _ 0) (label _ 1) (label _ 1) (label _ 0)
        (Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) =
      -(Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) := by
  have hs : Pointed.scalar
      (pivotalIso (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).hom = -1 := by
    change ((Pointed.signCharacter 1 : ℚˣ) : ℚ) = -1
    rw [Pointed.signCharacter_one]
    simp
  refine (neg_pointed (Pointed.trivialBicharacter ℚ (ZMod 2)) 1 1 0 1 1 0 rfl rfl _ _).trans ?_
  rw [Pointed.scalar_ofScalar, Pointed.scalar_ofScalar, mul_one, mul_one, hs]
  exact neg_one_smul ℚ _

/-- The pointed category of `ZMod 2` over `ℚ` with the pivotal structure of the sign character
is non-degenerate, as the source requires, and for the labels `d = e = f = 1`, `a = b = c = 0`
the partition function of the positive tetrahedron of its state sum model, which divides by the
dimension `-1` of the label `e`, changes the sign of the tensor of the two morphisms of scalar
one. -/
theorem pos_sign_unit :
    IsNonDegenerate (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2))) ∧
      (categoryModel ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).pos
          (label _ 0) (label _ 0) (label _ 0) (label _ 1) (label _ 1) (label _ 1)
          (Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) =
        -(Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) := by
  have hs : Pointed.scalar
      (pivotalIso (⟨1⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).hom = -1 := by
    change ((Pointed.signCharacter 1 : ℚˣ) : ℚ) = -1
    rw [Pointed.signCharacter_one]
    simp
  refine ⟨isNonDegenerate_sign, ?_⟩
  refine (pos_pointed (Pointed.trivialBicharacter ℚ (ZMod 2)) 0 0 0 1 1 1 rfl rfl _ _).trans ?_
  rw [Pointed.scalar_ofScalar, Pointed.scalar_ofScalar, mul_one, mul_one, hs]
  exact neg_one_smul ℚ _

/-- For the same labels `d = e = f = 1`, `a = b = c = 0` the partition function of the negative
tetrahedron, which divides by the dimension `1` of the label `b`, fixes the tensor of the two
morphisms of scalar one: on these labels the two orientations differ by a sign. -/
theorem neg_sign_unit :
    (categoryModel ℚ (Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).neg
        (label _ 0) (label _ 0) (label _ 0) (label _ 1) (label _ 1) (label _ 1)
        (Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl) =
      Pointed.ofScalar 1 rfl ⊗ₜ[ℚ] Pointed.ofScalar 1 rfl := by
  have hs0 : Pointed.scalar
      (pivotalIso (⟨0⟩ : Pointed (Pointed.trivialBicharacter ℚ (ZMod 2)))).hom = 1 := by
    change ((Pointed.signCharacter 0 : ℚˣ) : ℚ) = 1
    rw [Pointed.signCharacter_zero]
    simp
  refine (neg_pointed (Pointed.trivialBicharacter ℚ (ZMod 2)) 0 0 0 1 1 1 rfl rfl _ _).trans ?_
  rw [Pointed.scalar_ofScalar, mul_one, mul_one, hs0]
  exact one_smul ℚ _

end Values

/-! ### The unit object as a label -/

section Unit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

variable (C) in
/-- The label of the unit object. -/
def unitLabel : {X : C // IsSimpleObject k X} :=
  ⟨𝟙_ C, IsAdditiveSpherical.algebraMap_bijective⟩

/-- In a non-degenerate category no label has dimension zero. -/
theorem dim_label_ne_zero (hC : IsNonDegenerate C) (x : {X : C // IsSimpleObject k X}) :
    sphericalTrace k x.1 (𝟙 x.1) ≠ 0 := fun h => by
  have h0 : 𝟙 x.1 = 0 := (hC x.1 x.1).1 _ fun g => by
    obtain ⟨a, rfl⟩ := x.2.2 g
    refine (sphericalTrace_eq_zero_iff k _).1 ?_
    rw [Category.id_comp, Algebra.algebraMap_eq_smul_one]
    exact (map_smul _ a _).trans (by rw [show (1 : End x.1) = 𝟙 x.1 from rfl, h, smul_zero])
  refine one_ne_zero (α := k) (x.2.1 ?_)
  rw [map_one, map_zero]
  exact h0

/-- Value: when the label `a` is the unit object, `b = c` and `f = e`, the partition function of
the positive tetrahedron divides by the dimension of the label `e`. -/
theorem pos_unitLabel (hC : IsNonDegenerate C) (c d e : {X : C // IsSimpleObject k X})
    (β : e.1 ⟶ d.1 ⊗ c.1) :
    (categoryModel k C).pos (unitLabel k C) c c d e e (β ⊗ₜ[k] (ρ_ c.1).inv) =
      (sphericalTrace k e.1 (𝟙 e.1))⁻¹ • (β ⊗ₜ[k] (ρ_ e.1).inv) := by
  refine (pos_tmul_eq_sum_iff_of_isNonDegenerate k hC (unitLabel k C) c c d e e β (ρ_ c.1).inv
    {()} (fun _ => (sphericalTrace k e.1 (𝟙 e.1))⁻¹ • β) fun _ => (ρ_ e.1).inv).2
      fun α (γ : e.1 ⊗ 𝟙_ C ⟶ e.1) => ?_
  obtain ⟨x, hx⟩ := e.2.2 (β ≫ α)
  obtain ⟨y, hy⟩ := e.2.2 ((ρ_ e.1).inv ≫ γ)
  replace hx : x • 𝟙 e.1 = β ≫ α := (Algebra.algebraMap_eq_smul_one x).symm.trans hx
  replace hy : y • 𝟙 e.1 = (ρ_ e.1).inv ≫ γ := (Algebra.algebraMap_eq_smul_one y).symm.trans hy
  have hD := dim_label_ne_zero k hC e
  have h : β ≫ d.1 ◁ (ρ_ c.1).inv ≫ (α_ d.1 c.1 (𝟙_ C)).inv ≫ α ▷ 𝟙_ C ≫ γ =
      (β ≫ α) ≫ (ρ_ e.1).inv ≫ γ := by
    simp
  rw [Finset.sum_singleton]
  change sphericalTrace k e.1 (((sphericalTrace k e.1 (𝟙 e.1))⁻¹ • β) ≫ α) *
      sphericalTrace k e.1 ((ρ_ e.1).inv ≫ γ) =
    sphericalTrace k e.1 (β ≫ d.1 ◁ (ρ_ c.1).inv ≫ (α_ d.1 c.1 (𝟙_ C)).inv ≫ α ▷ 𝟙_ C ≫ γ)
  rw [h, Linear.smul_comp, ← hx, ← hy, Linear.smul_comp, Category.id_comp]
  simp only [map_smul, smul_eq_mul]
  field_simp

/-- Value: when the label `a` is the unit object, `b = c` and `f = e`, the partition function of
the negative tetrahedron divides by the dimension of the label `b`. -/
theorem neg_unitLabel (hC : IsNonDegenerate C) (c d e : {X : C // IsSimpleObject k X})
    (α : e.1 ⟶ d.1 ⊗ c.1) :
    (categoryModel k C).neg (unitLabel k C) c c d e e (α ⊗ₜ[k] (ρ_ e.1).inv) =
      (sphericalTrace k c.1 (𝟙 c.1))⁻¹ • (α ⊗ₜ[k] (ρ_ c.1).inv) := by
  refine (neg_tmul_eq_sum_iff_of_isNonDegenerate k hC (unitLabel k C) c c d e e α (ρ_ e.1).inv
    {()} (fun _ => (sphericalTrace k c.1 (𝟙 c.1))⁻¹ • α) fun _ => (ρ_ c.1).inv).2
      fun β (δ : c.1 ⊗ 𝟙_ C ⟶ c.1) => ?_
  obtain ⟨y, hy⟩ := c.2.2 ((ρ_ c.1).inv ≫ δ)
  replace hy : y • 𝟙 c.1 = (ρ_ c.1).inv ≫ δ := (Algebra.algebraMap_eq_smul_one y).symm.trans hy
  have hD := dim_label_ne_zero k hC c
  have h : (ρ_ e.1).inv ≫ α ▷ 𝟙_ C ≫ (α_ d.1 c.1 (𝟙_ C)).hom ≫ d.1 ◁ δ ≫ β =
      α ≫ d.1 ◁ ((ρ_ c.1).inv ≫ δ) ≫ β := by
    simp
  rw [Finset.sum_singleton]
  change sphericalTrace k e.1 (((sphericalTrace k c.1 (𝟙 c.1))⁻¹ • α) ≫ β) *
      sphericalTrace k c.1 ((ρ_ c.1).inv ≫ δ) =
    sphericalTrace k e.1 ((ρ_ e.1).inv ≫ α ▷ 𝟙_ C ≫ (α_ d.1 c.1 (𝟙_ C)).hom ≫ d.1 ◁ δ ≫ β)
  rw [h, ← hy, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  simp only [map_smul, smul_eq_mul]
  field_simp

end Unit

/-! ### Representations of the symmetric group on three letters -/

section Permutations

open FurtherTheory

/-- Example: the symmetric group on three letters has a simple complex representation `V` of
dimension two.  For the labels `a = b = c = 1`, `d = e = f = V` the partition function of the
positive tetrahedron divides by this dimension. -/
theorem exists_pos_permThreeRep :
    ∃ V : {X : PermThreeRep // IsSimpleObject ℂ X},
      (categoryModel ℂ PermThreeRep).pos (unitLabel ℂ PermThreeRep) (unitLabel ℂ PermThreeRep)
          (unitLabel ℂ PermThreeRep) V V V
          ((ρ_ V.1).inv ⊗ₜ[ℂ] (ρ_ (𝟙_ PermThreeRep)).inv) =
        (2⁻¹ : ℂ) • ((ρ_ V.1).inv ⊗ₜ[ℂ] (ρ_ V.1).inv) := by
  obtain ⟨S, -, -, -, hS⟩ := PermThreeRep.exists_simples
  refine ⟨S 2, (pos_unitLabel ℂ PermThreeRep.isFiniteSemisimpleSpherical.1.2.1
    (unitLabel ℂ PermThreeRep) (S 2) (S 2) (ρ_ (S 2).1).inv).trans ?_⟩
  rw [SphericalTraceSanity.sphericalTrace_id, hS]
  rfl

/-- For the same representation `V` and the labels `a = d = 1`, `b = c = e = f = V` the partition
function of the negative tetrahedron divides by the dimension two of the label `b`. -/
theorem exists_neg_permThreeRep :
    ∃ V : {X : PermThreeRep // IsSimpleObject ℂ X},
      (categoryModel ℂ PermThreeRep).neg (unitLabel ℂ PermThreeRep) V V (unitLabel ℂ PermThreeRep)
          V V ((λ_ V.1).inv ⊗ₜ[ℂ] (ρ_ V.1).inv) =
        (2⁻¹ : ℂ) • ((λ_ V.1).inv ⊗ₜ[ℂ] (ρ_ V.1).inv) := by
  obtain ⟨S, -, -, -, hS⟩ := PermThreeRep.exists_simples
  refine ⟨S 2, (neg_unitLabel ℂ PermThreeRep.isFiniteSemisimpleSpherical.1.2.1 (S 2)
    (unitLabel ℂ PermThreeRep) (S 2) (λ_ (S 2).1).inv).trans ?_⟩
  rw [SphericalTraceSanity.sphericalTrace_id, hS]
  rfl

end Permutations

end CategoryModelSanity

end StateSum
