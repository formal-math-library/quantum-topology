import Canon.Other.Proofs.TQFT.Weighted.MaslovExtension

/-!
# Classes of composites and disjoint unions of weighted bordisms

Passing to morphisms carries gluing to composition, disjoint union to the tensor product and
cylinders to the morphisms of diffeomorphisms, so weights obey the laws of the category.
-/

noncomputable section

open CategoryTheory
open scoped _root_.Manifold ContDiff

namespace Canon.WeightedBordism

variable {S T U R S' T' U' : ExtendedSurface}

/-- The class of a composite is the composite of the classes. -/
theorem homMk_comp (M : WeightedBordism S T) (N : WeightedBordism T U) :
    (M.comp N).homMk = M.homMk ≫ N.homMk :=
  ExtendedSurface.hom_ext rfl rfl

/-- The weight of a double composite does not depend on the brackets. -/
theorem weight_comp_assoc (M : WeightedBordism S T) (N : WeightedBordism T U)
    (P : WeightedBordism U R) :
    ((M.comp N).comp P).weight = (M.comp (N.comp P)).weight :=
  congrArg ExtendedSurface.Hom.weight
    (show ((M.comp N).comp P).homMk = (M.comp (N.comp P)).homMk by
      simp only [homMk_comp, Category.assoc])

/-- A cylinder that keeps the Lagrangians adds nothing to the weight in front. -/
theorem weight_cylinder_comp {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {hφ : IsOrientationPreserving S.surface.orientation T.surface.orientation φ}
    (h : ExtendedSurface.PreservesLagrangian φ) (M : WeightedBordism T U) :
    ((cylinder φ hφ).comp M).weight = M.weight :=
  (congrArg ExtendedSurface.Hom.weight (homMk_comp (cylinder φ hφ) M)).trans
    (ExtendedSurface.ofDiffeomorph_comp_weight (hφ := hφ) h M.homMk)

/-- A cylinder that keeps the Lagrangians adds nothing to the weight behind. -/
theorem weight_comp_cylinder {φ : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier}
    {hφ : IsOrientationPreserving T.surface.orientation U.surface.orientation φ}
    (h : ExtendedSurface.PreservesLagrangian φ) (M : WeightedBordism S T) :
    (M.comp (cylinder φ hφ)).weight = M.weight :=
  (congrArg ExtendedSurface.Hom.weight (homMk_comp M (cylinder φ hφ))).trans
    (ExtendedSurface.comp_ofDiffeomorph_weight (hφ := hφ) h M.homMk)

/-- The weight of a composite of disjoint unions is that of the disjoint union of the
composites. -/
theorem weight_sum_comp_sum (M : WeightedBordism S T) (N : WeightedBordism T U)
    (M' : WeightedBordism S' T') (N' : WeightedBordism T' U') :
    ((M.sum M').comp (N.sum N')).weight = ((M.comp N).sum (M'.comp N')).weight := by
  have h : ((M.sum M').comp (N.sum N')).weight = M.weight + M'.weight + (N.weight + N'.weight) -
      ExtendedSurface.gluingDefect (M.sum M').homMk.bordism (N.sum N').homMk.bordism :=
    congrArg ExtendedSurface.Hom.weight (homMk_comp (M.sum M') (N.sum N'))
  have h₁ : (M.comp N).weight = M.weight + N.weight -
      ExtendedSurface.gluingDefect M.homMk.bordism N.homMk.bordism :=
    congrArg ExtendedSurface.Hom.weight (homMk_comp M N)
  have h₂ : (M'.comp N').weight = M'.weight + N'.weight -
      ExtendedSurface.gluingDefect M'.homMk.bordism N'.homMk.bordism :=
    congrArg ExtendedSurface.Hom.weight (homMk_comp M' N')
  have e₁ : (M.sum M').homMk.bordism = Bord.sumHom M.homMk.bordism M'.homMk.bordism := rfl
  have e₂ : (N.sum N').homMk.bordism = Bord.sumHom N.homMk.bordism N'.homMk.bordism := rfl
  have hd := ExtendedSurface.gluingDefect_sumHom (S := S) (T := T) (U := U) M.homMk.bordism
    N.homMk.bordism (S' := S') (T' := T') (U' := U') M'.homMk.bordism N'.homMk.bordism
  show _ = (M.comp N).weight + (M'.comp N').weight
  rw [h, h₁, h₂, e₁, e₂, hd]
  ring

end Canon.WeightedBordism

end
