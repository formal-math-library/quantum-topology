/-
Tests of the relation determined by a morphism of the oriented bordism category.
-/
import Canon.Bordism.Dual
import Canon.Export.TQFT.BoundaryRelation.Sanity
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.Category
import Canon.Published2.Bordism.ClassRelation

/-!
# Tests of `Canon.Published2.Bordism.ClassRelation`

The relation of the class of a bordism is that of the bordism.  It is functorial: identities give
the diagonal and composites the composites of relations, so the bordism category maps to the
category of linear relations.  Duals give converse relations.  For surfaces the relation is
Lagrangian.

The disc gives the zero relation.  On the torus the class of the cylinder and the class of the
Dehn twist have different relations, so they are different morphisms.
-/

namespace Published2.BordismClassRelationSanity

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff
open Published2.Bordism

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m}

/-- The relation of the class of a bordism is the relation of the bordism. -/
theorem boundaryRelation_mk (W : BordismB M N) :
    boundaryRelation (BordismB.Hom.mk W) = Export.boundaryRelation W :=
  rfl

/-- The identity of `M` gives the diagonal. -/
theorem boundaryRelation_id (M : BordismB.ClosedOrientedManifold m) :
    boundaryRelation (𝟙 M) =
      (LinearMap.id : singularCohomologyB ℝ M.carrier ℝ 1 →ₗ[ℝ] _).graph :=
  Export.boundaryRelation_cylinder M

/-- A composite of morphisms gives the composite of the relations. -/
theorem mem_boundaryRelation_comp_iff (f : M ⟶ N) (g : N ⟶ P)
    (a : singularCohomologyB ℝ M.carrier ℝ 1) (c : singularCohomologyB ℝ P.carrier ℝ 1) :
    (a, c) ∈ boundaryRelation (f ≫ g) ↔
      ∃ b, (a, b) ∈ boundaryRelation f ∧ (b, c) ∈ boundaryRelation g := by
  obtain ⟨W₁, rfl⟩ := BordismB.Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := BordismB.Hom.exists_rep g
  have hg := BordismB.isGluing_glue W₁ W₂
  change (a, c) ∈ boundaryRelation ((BordismB.Hom.mk W₁).comp (BordismB.Hom.mk W₂)) ↔ _
  rw [BordismB.Hom.mk_comp_mk, boundaryRelation_mk, boundaryRelation_mk, boundaryRelation_mk]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h₁, h₂, h₃⟩ := hg.map_ends_eq x
    exact ⟨_, ⟨_, Prod.ext (h₁.trans (Prod.ext_iff.1 hx).1) h₂⟩,
      ⟨_, Prod.ext rfl (h₃.trans (Prod.ext_iff.1 hx).2)⟩⟩
  · rintro ⟨b, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    obtain ⟨x, rfl, rfl⟩ := hg.exists_map_left_eq_and_map_right_eq ℝ ℝ x₁ x₂
      ((Prod.ext_iff.1 hx₁).2.trans (Prod.ext_iff.1 hx₂).1.symm)
    obtain ⟨h₁, -, h₃⟩ := hg.map_ends_eq x
    exact ⟨x, Prod.ext (h₁.symm.trans (Prod.ext_iff.1 hx₁).1)
      (h₃.symm.trans (Prod.ext_iff.1 hx₂).2)⟩

/-- The dual of a morphism gives the converse relation. -/
theorem mem_boundaryRelation_reverse_iff (f : M ⟶ N) (a : singularCohomologyB ℝ M.carrier ℝ 1)
    (b : singularCohomologyB ℝ N.carrier ℝ 1) :
    (b, a) ∈ boundaryRelation (BordismB.Hom.reverse f) ↔ (a, b) ∈ boundaryRelation f := by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  exact Export.mem_boundaryRelation_reverse_iff W a b

/-- The relation of a morphism between surfaces is Lagrangian for the two intersection forms. -/
theorem isLagrangianRelation_boundaryRelation {M N : BordismB.ClosedOrientedManifold 2}
    (f : M ⟶ N) {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    {βN : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}
    (hM : M.IsCupPairing (p := 1) (q := 1) ℝ βM) (hN : N.IsCupPairing (p := 1) (q := 1) ℝ βN) :
    Export.IsLagrangianRelation βM βN (boundaryRelation f) := by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  exact Export.isLagrangianRelation_boundaryRelation W hM hN

/-- The class of the disc gives the zero relation: no class of the circle other than zero extends
over the disc. -/
theorem boundaryRelation_disc : boundaryRelation (BordismB.Hom.mk BordismB.disc) = ⊥ :=
  Export.boundaryRelation_disc

open Manifold.FlatTorus in
/-- The class of the Dehn twist of the torus and the identity have different relations, so the
Dehn twist is not the identity morphism. -/
theorem boundaryRelation_dehnTwist_ne_id :
    boundaryRelation (BordismB.Hom.mk ((BordismB.cylinder BordismB.flatTorus).relabelIn
        (M' := BordismB.flatTorus) dehnTwist preserves_dehnTwist)) ≠
      boundaryRelation (𝟙 BordismB.flatTorus) :=
  Export.boundaryRelation_dehnTwist_ne_cylinder

end Published2.BordismClassRelationSanity
