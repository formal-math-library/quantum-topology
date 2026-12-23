import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.RightUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SumCoherence

/-!
# Cylinders of diffeomorphisms at the outgoing end

Gluing the cylinder of a diffeomorphism `ψ` to the outgoing end of a bordism reparametrises that
end by `ψ`, so cylinders compose as the diffeomorphisms do. The diffeomorphism that absorbs the
cylinder is the one that absorbs an identity cylinder, and so it is natural in bordisms with
corners.
-/

open CategoryTheory
open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d}

namespace Bordism.Iso

/-- The cylinder of a diffeomorphism glued to the outgoing end is absorbed into the collar and
reparametrises the outgoing boundary. -/
def compCylinder (W : Bordism X Y) (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ) :
    Iso (W.comp (cylinder ψ hψ)) (W.postcomp ψ hψ) where
  toDiffeomorph := (rightUnit W).toDiffeomorph
  isOrientationPreserving := (rightUnit W).isOrientationPreserving
  inCollar_eq := (rightUnit W).inCollar_eq
  outCollar_eq z := ((ψ.symm.continuous.prodMap continuous_id).tendsto'
    (z, (0 : EuclideanHalfSpace 1)) (ψ.symm z, 0) rfl).eventually
    ((rightUnit W).outCollar_eq (ψ.symm z))

/-- The cylinders of two diffeomorphisms compose to the cylinder of their composite. -/
def cylinderTrans (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
    (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)
    (h : IsOrientationPreserving X.orientation Z.orientation (φ.trans ψ)) :
    Iso ((cylinder φ hφ).comp (cylinder ψ hψ)) (cylinder (φ.trans ψ) h) :=
  (compCylinder (cylinder φ hφ) ψ hψ).trans
    ⟨Diffeomorph.refl (collarModel d) (X.carrier × Icc (0 : ℝ) 1) ∞,
      isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

end Bordism.Iso

namespace CornerBordism

variable {W W' : Bordism X Y}

variable (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
  (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)

/-- Reparametrising the side over the target respects equivalence. -/
theorem postcompTarget_congr {M M' : CornerBordism W W'} (h : IsEquivalent M M') :
    IsEquivalent (M.postcompTarget ψ hψ) (M'.postcompTarget ψ hψ) := by
  obtain ⟨F, hF, hb, ht, hi, ho⟩ := h
  exact ⟨F, hF, hb, ht, hi, fun z ↦ (((ψ.symm.continuous.prodMap continuous_id).prodMap
    continuous_id).tendsto' (z, (0 : EuclideanHalfSpace 1)) ((ψ.symm z.1, z.2), 0) rfl).eventually
      (ho (ψ.symm z.1, z.2))⟩

/-- If the absorption of an identity cylinder at the target is natural at a bordism with corners,
so is the absorption of the cylinder of a diffeomorphism. -/
theorem hcomp_cylinder_of_rightUnit (M : CornerBordism W W')
    (h : IsEquivalent ((M.hcomp (refl Y.idCylinder)).postcomp (Bordism.Iso.rightUnit W'))
      (M.precomp (Bordism.Iso.rightUnit W))) :
    IsEquivalent ((M.hcomp (refl (Bordism.cylinder ψ hψ))).postcomp
        (Bordism.Iso.compCylinder W' ψ hψ))
      ((M.postcompTarget ψ hψ).precomp (Bordism.Iso.compCylinder W ψ hψ)) := by
  obtain ⟨F, hF, hb, ht, hi, ho⟩ := h
  exact ⟨F, hF, hb, ht, hi, fun z ↦ (((ψ.symm.continuous.prodMap continuous_id).prodMap
    continuous_id).tendsto' (z, (0 : EuclideanHalfSpace 1)) ((ψ.symm z.1, z.2), 0) rfl).eventually
      (ho (ψ.symm z.1, z.2))⟩

end CornerBordism

namespace Bordism.Iso

open CornerBordism

variable {W W' : Bordism X Y} (ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier)
  (hψ : IsOrientationPreserving Y.orientation Z.orientation ψ)

/-- The absorption of the cylinder of a diffeomorphism at the outgoing end is natural in bordisms
with corners. -/
theorem hcompHom_compCylinder (M : CornerBordism W W') :
    hcompHom (homMk M) (𝟙 (Bordism.cylinder ψ hψ)) ≫
        (compCylinder W' ψ hψ).toCategoryIso.hom =
      (compCylinder W ψ hψ).toCategoryIso.hom ≫ homMk (M.postcompTarget ψ hψ) := by
  rw [← homMk_refl, hcompHom_homMk, homMk_comp_hom, hom_comp_homMk]
  refine homMk_sound (hcomp_cylinder_of_rightUnit ψ hψ M (homMk_eq_iff.1 ?_))
  rw [← homMk_comp_hom, ← hom_comp_homMk, ← hcompHom_homMk, homMk_refl]
  exact hcompHom_rightUnit (homMk M)

end Bordism.Iso

end Canon
