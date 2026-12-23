import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.VerticalUnit

/-!
# Composition with mapping cylinders

Vertical composition with a mapping cylinder reparametrises, so mapping cylinders compose as the
diffeomorphisms do.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- Two diffeomorphisms relative to the boundary with the same underlying map are equal. -/
@[ext]
theorem Bordism.Iso.ext {W W' : Bordism X Y} {φ ψ : Bordism.Iso W W'}
    (h : ∀ w, φ.toDiffeomorph w = ψ.toDiffeomorph w) : φ = ψ := by
  obtain ⟨f, _, _, _⟩ := φ
  obtain ⟨g, _, _, _⟩ := ψ
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- Composing a diffeomorphism relative to the boundary with its inverse gives the identity. -/
theorem Bordism.Iso.trans_symm {W W' : Bordism X Y} (φ : Bordism.Iso W W') :
    φ.trans φ.symm = Bordism.Iso.refl W :=
  Bordism.Iso.ext fun w ↦ φ.toDiffeomorph.symm_apply_apply w

/-- Composing the inverse with the diffeomorphism gives the identity. -/
theorem Bordism.Iso.symm_trans {W W' : Bordism X Y} (φ : Bordism.Iso W W') :
    φ.symm.trans φ = Bordism.Iso.refl W' :=
  Bordism.Iso.ext fun w ↦ φ.toDiffeomorph.apply_symm_apply w

namespace CornerBordism

variable {W₀ W W' W'' : Bordism X Y}

/-- A mapping cylinder below reparametrises the bottom. -/
theorem mappingCylinder_vcomp (φ : Bordism.Iso W₀ W) (M : CornerBordism W W') :
    IsEquivalent ((mappingCylinder_o φ).vcomp M) (M.precomp φ) :=
  ((vcomp_congr (mappingCylinder_eq_postcomp φ) (IsEquivalent.refl M)).trans
    (vcomp_postcomp_left (refl W₀) φ M)).trans (refl_vcomp (M.precomp φ))

/-- A mapping cylinder above reparametrises the top. -/
theorem vcomp_mappingCylinder (M : CornerBordism W W') (φ : Bordism.Iso W' W'') :
    IsEquivalent (M.vcomp (mappingCylinder_o φ)) (M.postcomp φ) :=
  ((vcomp_congr (IsEquivalent.refl M) (mappingCylinder_eq_postcomp φ)).trans
    (vcomp_postcomp_right M (refl W') φ)).trans (postcomp_congr φ (vcomp_refl M))

/-- Mapping cylinders compose as the diffeomorphisms do. -/
theorem mappingCylinder_trans (φ : Bordism.Iso W W') (ψ : Bordism.Iso W' W'') :
    IsEquivalent ((mappingCylinder_o φ).vcomp (mappingCylinder_o ψ))
      (mappingCylinder_o (φ.trans ψ)) :=
  (vcomp_mappingCylinder (mappingCylinder_o φ) ψ).trans
    ⟨Diffeomorph.refl (cornerModel d) (W.carrier × Icc (0 : ℝ) 1) ∞, isOrientationPreserving_id _,
      fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

end CornerBordism

end Canon
