/-
Tests for the composition of diffeomorphisms of decorated surfaces.
-/
import Canon.Published2.DecoratedSurface.Diffeo.Sanity
import Canon.Published2.DecoratedSurface.DiffeoOperations

/-!
# Tests of `Canon.Published2.DecoratedSurface.DiffeoOperations`

The operations are those of the underlying diffeomorphisms and satisfy the laws of a groupoid.
The mapping cylinder of a composite is the gluing of the mapping cylinders.
-/

namespace Published2.DecoratedSurfaceDiffeoOperationsSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CGP Manifold DecoratedSurface

variable {r : ℕ} {R S T U : CGP.DecoratedSurface r}

/-- Property.  A diffeomorphism of decorated surfaces is determined by its values. -/
theorem diffeo_ext {f g : Diffeo S T} (h : ∀ x, f.toDiffeomorph x = g.toDiffeomorph x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- Value.  The identity, the inverse and the composite act on points as they should. -/
theorem apply_eq (f : Diffeo S T) (g : Diffeo T U) (x : S.surface.carrier) :
    (Diffeo.refl S).toDiffeomorph x = x ∧ f.symm.toDiffeomorph (f.toDiffeomorph x) = x ∧
      (f.trans g).toDiffeomorph x = g.toDiffeomorph (f.toDiffeomorph x) :=
  ⟨rfl, f.toDiffeomorph.symm_apply_apply x, rfl⟩

/-- Property.  The identities are units for the composition. -/
theorem refl_trans_and_trans_refl (f : Diffeo S T) :
    (Diffeo.refl S).trans f = f ∧ f.trans (Diffeo.refl T) = f :=
  ⟨diffeo_ext fun _ => rfl, diffeo_ext fun _ => rfl⟩

/-- Property.  The composition is associative. -/
theorem trans_assoc (f : Diffeo R S) (g : Diffeo S T) (h : Diffeo T U) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  diffeo_ext fun _ => rfl

/-- Property.  The inverse is an inverse on both sides. -/
theorem trans_symm_and_symm_trans (f : Diffeo S T) :
    f.trans f.symm = Diffeo.refl S ∧ f.symm.trans f = Diffeo.refl T :=
  ⟨diffeo_ext f.toDiffeomorph.symm_apply_apply, diffeo_ext f.toDiffeomorph.apply_symm_apply⟩

/-- Link.  Mapping cylinders compose as the diffeomorphisms do: a gluing of a mapping cylinder of
`f` and one of `g` is a mapping cylinder of the composite. -/
theorem exists_isGluing_isMappingCylinder_trans [NeZero r] (f : Diffeo S T) (g : Diffeo T U) :
    ∃ (M : CGP.DecoratedCobordism S T) (N : CGP.DecoratedCobordism T U)
      (X : CGP.DecoratedCobordism S U), M.IsMappingCylinder f.toDiffeomorph ∧
        N.IsMappingCylinder g.toDiffeomorph ∧ M.IsGluing N X ∧
          X.IsMappingCylinder (f.trans g).toDiffeomorph := by
  have hf := f.carriesDecorations
  have hg := g.carriesDecorations
  obtain ⟨M, N, X, hM, hN, hX, hXg, β, hβ, hw⟩ :=
    CGP.DecoratedCobordism.exists_isGluing_mappingCylinders f.toDiffeomorph hf.preserves hf.base_mem
      hf.image_marks hf.isPullbackOn g.toDiffeomorph hg.preserves hg.base_mem hg.image_marks
      hg.isPullbackOn
  refine ⟨M, N, X, hM, hN, hX, ?_⟩
  obtain ⟨β', hβ', hiso, -⟩ := T.isLagrangian
  have : FiniteDimensional ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have h0 : X.weight = 0 := by
    rw [hw, ((ExtendedSurface.BasicSanity.isIsomorphism_iff_map _).1 hg.isIsomorphism).2,
      LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ (hβ.eq hβ' ▸ hiso), neg_zero]
  have hX0 : ({ X with weight := 0 } : CGP.DecoratedCobordism S U) = X := by
    rw [← h0]
  rwa [hX0] at hXg

end Published2.DecoratedSurfaceDiffeoOperationsSanity
