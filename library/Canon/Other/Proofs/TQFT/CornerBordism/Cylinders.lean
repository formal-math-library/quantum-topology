import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Projection
import Canon.Other.Proofs.TQFT.BordismCategory
import Canon.Other.Proofs.TQFT.CornerBordism.Bicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Cylinders of diffeomorphisms in the bicategory of bordisms

The cylinder of an orientation-preserving diffeomorphism is a 1-morphism of the bicategory of
bordisms with corners. Cylinders compose as diffeomorphisms do, up to the canonical 2-isomorphism,
so each is an adjoint equivalence.

## Main definitions

* `Canon.Bordism.Iso.targetShiftIso Φ`: a bordism followed by the cylinder of a diffeomorphism;
* `Canon.BordismBicategory.cylinderHom φ hφ`, `cylinderCompIso`, `cylinderCongrIso`;
* `Canon.BordismBicategory.cylinderEquivalence φ hφ`.
-/

open CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- Cylinders of diffeomorphisms with the same values are diffeomorphic relative to the boundary
by the identity map. -/
def Bordism.Iso.cylinderCongr {φ φ' : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier}
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (hφ' : IsOrientationPreserving X.orientation Y.orientation φ') (h : ∀ x, φ x = φ' x) :
    Bordism.Iso (Bordism.cylinder φ hφ) (Bordism.cylinder φ' hφ') where
  toDiffeomorph := Diffeomorph.refl (collarModel d) (X.carrier × Set.Icc (0 : ℝ) 1) ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq _ := Filter.Eventually.of_forall fun p ↦
    congrArg (fun x ↦ Manifold.cylinderCollarTop X.carrier (x, p.2))
      (φ.symm_apply_eq.2 ((φ'.apply_symm_apply p.1).symm.trans (h _).symm))

/-- A diffeomorphism onto `V` from a bordism `W` with its target moved along `ψ` turns into an
invertible 2-morphism from `W` followed by the cylinder of `ψ` to `V`: the cylinder is absorbed
into the collar first.

-/
def Bordism.Iso.targetShiftIso {Z : ClosedOrientedManifold d} {W : Bordism X Y}
    {ψ : Y.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Z.carrier}
    {hψ : IsOrientationPreserving Y.orientation Z.orientation ψ} {V : Bordism X Z}
    (Φ : Bordism.Iso (W.postcomp ψ hψ) V) : W.comp (Bordism.cylinder ψ hψ) ≅ V :=
  ((Bordism.Iso.compCylinder W ψ hψ).trans Φ).toCategoryIso

namespace BordismBicategory

open Bicategory

variable {A B C : BordismBicategory d}

/-- The cylinder of an orientation-preserving diffeomorphism, as a 1-morphism. -/
abbrev cylinderHom (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ) : A ⟶ B :=
  Bordism.cylinder φ hφ

/-- The cylinders of two diffeomorphisms compose to the cylinder of the composite, up to the
2-morphism of the diffeomorphism that keeps the manifold coordinate. -/
abbrev cylinderCompIso (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ)
    (ψ : B.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ C.manifold.carrier)
    (hψ : IsOrientationPreserving B.manifold.orientation C.manifold.orientation ψ) :
    cylinderHom φ hφ ≫ cylinderHom ψ hψ ≅
      cylinderHom (φ.trans ψ) (IsOrientationPreserving.trans_diffeomorph hφ hψ) :=
  Bordism.Iso.targetShiftIso (W := Bordism.cylinder φ hφ) (hψ := hψ)
    (V := Bordism.cylinder (φ.trans ψ) (IsOrientationPreserving.trans_diffeomorph hφ hψ))
    ⟨Diffeomorph.refl (collarModel d) (A.manifold.carrier × Set.Icc (0 : ℝ) 1) ∞,
      isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- The cylinders of diffeomorphisms with the same values are isomorphic. -/
abbrev cylinderCongrIso {φ φ' : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier}
    (hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ)
    (hφ' : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ')
    (h : ∀ x, φ x = φ' x) : cylinderHom φ hφ ≅ cylinderHom φ' hφ' :=
  (Bordism.Iso.cylinderCongr hφ hφ' h).toCategoryIso

/-- The cylinder of a diffeomorphism is an adjoint equivalence, with the cylinder of the inverse
diffeomorphism as chosen inverse.


bordism is taken with the adjoint inverse that page 116 asks of structure maps. -/
def cylinderEquivalence (φ : A.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ B.manifold.carrier)
    (hφ : IsOrientationPreserving A.manifold.orientation B.manifold.orientation φ) : A ≌ B :=
  Equivalence.mkOfAdjointifyCounit
    (cylinderCongrIso (φ := Diffeomorph.refl (𝓡 d) A.manifold.carrier ∞)
        (φ' := φ.trans φ.symm) (isOrientationPreserving_id A.manifold.orientation)
        (IsOrientationPreserving.trans_diffeomorph hφ hφ.symm_diffeomorph)
        (fun x ↦ (φ.symm_apply_apply x).symm) ≪≫
      (cylinderCompIso φ hφ φ.symm hφ.symm_diffeomorph).symm)
    (cylinderCompIso φ.symm hφ.symm_diffeomorph φ hφ ≪≫
      cylinderCongrIso (φ' := Diffeomorph.refl (𝓡 d) B.manifold.carrier ∞)
        (IsOrientationPreserving.trans_diffeomorph hφ.symm_diffeomorph hφ)
        (isOrientationPreserving_id B.manifold.orientation) φ.apply_symm_apply)

end BordismBicategory

end Canon
