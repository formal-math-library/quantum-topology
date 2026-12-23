import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Graded bimodules

`GradedBimodule 𝒜` is a bimodule over a graded algebra with a compatible grading by the integers.
With the bimodule maps of degree zero (`GradedBimodule.Hom`) these form a category, whose full
subcategory on the bimodules that are finitely generated from the left is
`GradedBimodule.LeftFinite`; the ungraded counterpart is `Bimodule.LeftFinite`.
-/

universe u v

open CategoryTheory TensorProduct

variable (k : Type*) {R : Type u} [CommRing k] [Ring R] [Algebra k R]

namespace Bimodule

def IsLeftFinite (M : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) : Prop :=
  Module.Finite R
    ((ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeftRingHom (R := k))).obj M)

variable (R) in
abbrev LeftFinite : Type _ :=
  ObjectProperty.FullSubcategory (C := ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) (IsLeftFinite k)

variable {k}

structure IsGrading (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] (M : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ))
    (grading : ℤ → AddSubgroup M) : Prop where
  isInternal : DirectSum.IsInternal grading
  left_mem : ∀ {i j : ℤ} {r : R} {m : M}, r ∈ 𝒜 i → m ∈ grading j →
    (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • m ∈ grading (i + j)
  right_mem : ∀ {i j : ℤ} {r : R} {m : M}, r ∈ 𝒜 i → m ∈ grading j →
    ((1 : R) ⊗ₜ[k] MulOpposite.op r) • m ∈ grading (j + i)

end Bimodule

variable {k}

/-- A graded bimodule over a `ℤ`-graded `k`-algebra `R`: an `R ⊗[k] Rᵐᵒᵖ`-module, that is, an
`R`-bimodule on which the two actions of `k` agree, together with a grading by `ℤ` with which both
actions are compatible (`Bimodule.IsGrading`): it is the direct sum of its pieces, and a product
of homogeneous elements has as degree the sum of the degrees.

These are the objects of the category of graded bimodules, whose morphisms are
`GradedBimodule.Hom` and whose category structure is `GradedBimodule.category`.

See more: elias-williamson-hodge-soergel p.16
See more: standard notion (graded bimodule over a ℤ-graded ring)
Convention: the object of the category of the passage, whose morphisms are `GradedBimodule.Hom`; no condition of finite generation (`GradedBimodule.LeftFinite` imposes it); bimodules are taken relative to a base ring `k` acting alike on the two sides; every bimodule over a ring is one with `k = ℤ`. -/
structure GradedBimodule (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] where
  bimod : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)
  grading : ℤ → AddSubgroup bimod
  isGrading : Bimodule.IsGrading 𝒜 bimod grading

namespace GradedBimodule

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

@[ext]
structure Hom (M N : GradedBimodule.{u, v} 𝒜) where
  hom : M.bimod ⟶ N.bimod
  map_mem : ∀ {i : ℤ} {m : M.bimod}, m ∈ M.grading i → hom.hom m ∈ N.grading i

instance category : Category (GradedBimodule.{u, v} 𝒜) where
  Hom := Hom
  id M := ⟨𝟙 M.bimod, fun h => h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun h => g.map_mem (f.map_mem h)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (𝒜) in
abbrev LeftFinite : Type _ :=
  ObjectProperty.FullSubcategory (C := GradedBimodule.{u, v} 𝒜)
    fun M => Bimodule.IsLeftFinite k M.bimod

end GradedBimodule
