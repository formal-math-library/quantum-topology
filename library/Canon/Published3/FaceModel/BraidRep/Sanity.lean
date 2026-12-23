import Canon.Lemmas.JonesRep.Rep
import Canon.Lemmas.Links3.FaceModel.JonesModel
import Canon.Published.JonesRep.Sectors
import Canon.Published3.FaceModel.BraidRep
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Tests of the braid group representations of a face model

* the Artin generators act by the generators of the model, and no other homomorphism has these
  values;
* for the weights of Aharonov, Jones and Landau it is their unitary path model representation.
-/

namespace Published3.FaceModel

open JonesRep

variable {V : Type*} [DecidableEq V] [Fintype V] {adj : V → V → Prop} [DecidableRel adj]
  {W : V → V → V → V → ℂ} {n : ℕ} {a b : V}

/-- Property. The Artin generator `σ i` acts by the generator number `i` of the face model. -/
theorem braidRep_σ (h : IsUnitaryBraided adj W n a b) (i : Fin (n - 1)) :
    (braidRep h (Braid.BraidGroup.σ i) : Matrix (Walk adj n a b) (Walk adj n a b) ℂ) =
      generator adj W n a b i :=
  congrArg Subtype.val (Braid.BraidGroup.lift_σ _ _ _ i)

/-- Property. The representation is the only homomorphism with these values. -/
theorem eq_braidRep (h : IsUnitaryBraided adj W n a b)
    (φ : Braid.BraidGroup n →* Matrix.unitaryGroup (Walk adj n a b) ℂ)
    (hφ : ∀ i, (φ (Braid.BraidGroup.σ i) : Matrix (Walk adj n a b) (Walk adj n a b) ℂ) =
      generator adj W n a b i) : φ = braidRep h :=
  Braid.BraidGroup.hom_ext fun i => Subtype.ext ((hφ i).trans (braidRep_σ h i).symm)

/-- Example. For the face model with the weights of Aharonov, Jones and Landau the representation is
their unitary path model representation on the walks from `1` to `ℓ`. -/
theorem braidRep_jonesWeight {r : ℕ} (n ℓ : ℕ) (h1 : 1 < r) (hℓ : ℓ < r) (β : Braid.BraidGroup n)
    (p q : JonesRep.Path r n ℓ) :
    (braidRep (isUnitaryBraided_jonesWeight (n := n) h1 hℓ) β : Matrix _ _ ℂ) (walkOfPath h1 hℓ p)
      (walkOfPath h1 hℓ q) = (Published.JonesRep.sector r n ℓ β : Matrix _ _ ℂ) p q := by
  let e := walkOfPath (n := n) h1 hℓ
  have key : Unitary.toUnits.comp (braidRep (isUnitaryBraided_jonesWeight (n := n) h1 hℓ)) =
      (Units.map (Matrix.reindexAlgEquiv ℂ ℂ e : Matrix _ _ ℂ →* Matrix _ _ ℂ)).comp
        (Unitary.toUnits.comp (sectorHom r n ℓ)) :=
    Braid.BraidGroup.hom_ext fun i => Units.ext (by
      change (braidRep (isUnitaryBraided_jonesWeight (n := n) h1 hℓ) (Braid.BraidGroup.σ i) :
        Matrix _ _ ℂ) =
          (sectorHom r n ℓ (Braid.BraidGroup.σ i) : Matrix _ _ ℂ).submatrix e.symm e.symm
      rw [braidRep_σ, sectorHom_σ, generator_jonesWeight])
  have h := congrArg (fun u : (Matrix _ _ ℂ)ˣ => (u : Matrix _ _ ℂ) (e p) (e q))
    (DFunLike.congr_fun key β)
  refine h.trans ?_
  change (sectorHom r n ℓ β : Matrix _ _ ℂ) (e.symm (e p)) (e.symm (e q)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

end Published3.FaceModel
