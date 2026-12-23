/-
Tests for the duality pairings of the theories on extended bordisms.
-/
import Canon.Published3.Bordism.DualityPairing
import Canon.Bordism.ThreeDimExtendedTQFT.Sanity
import Canon.Lemmas.Bordism.ClosedBordism

/-!
# Tests for `Published3.ExtendedTQFT.dualityPairing`

* The pairing of every theory is perfect, so a surface and its opposite have spaces of the same
  dimension.
* On a surface without points the pairing of every theory is the product of the values of the two
  vectors under the empty extended bordisms of weight `0`.
* Values: the product in the trivial theory; the product, whatever `κ`, in the theory of the empty
  3-manifold, which multiplies an empty bordism of weight `n` by `κ ^ n`; and the pairing of the
  plain theory if there are no extension data.
-/

noncomputable section

namespace Published3.ExtendedTQFT.DualityPairingSanity

open scoped TensorProduct
open BordismB ExtendedTQFTSanity ThreeDimExtendedTQFTSanity
open Published3.ExtendedSurface (opposite)

variable {V : BordismB.ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The pairing of every theory is perfect: it makes the space of the opposite surface the dual of
the space of the surface. -/
theorem bijective_curry_dualityPairing (Z : ExtendedTQFTB V) (S : BordismB.ExtendedSurface) :
    Function.Bijective (TensorProduct.curry (dualityPairing Z S)) :=
  (ofExtendedTQFTB Z).bijective_pairing S

/-- A surface and its opposite have spaces of the same dimension. -/
theorem finrank_opposite (Z : ExtendedTQFTB V) (S : BordismB.ExtendedSurface) :
    Module.finrank ℂ (V (opposite S)) = Module.finrank ℂ (V S) :=
  finrank_reverse (ofExtendedTQFTB Z) S

/-- Extended bordisms without points glue to every one whose weight is the sum of theirs. -/
theorem exists_isGluing_of_isEmpty {S S' S'' : BordismB.ExtendedSurface}
    {W₁ : ExtendedBordismB S S'} {W₂ : ExtendedBordismB S' S''} {X : ExtendedBordismB S S''}
    (h₁ : IsEmpty W₁.toBordismB.carrier) (h₂ : IsEmpty W₂.toBordismB.carrier)
    (hX : IsEmpty X.toBordismB.carrier) (h : X.weight = W₁.weight + W₂.weight) :
    ∃ j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ := by
  have hS : IsEmpty S.surface.carrier := isEmpty_in_of_isEmpty W₁ h₁
  have hS' : IsEmpty S'.surface.carrier := isEmpty_in_of_isEmpty W₂ h₂
  have hS'' : IsEmpty S''.surface.carrier :=
    ⟨fun s => isEmptyElim (W₂.toBordismB.outCollar (Manifold.halfLineMk 0, s))⟩
  refine ⟨isEmptyElim, isEmptyElim, BordismB.IsGluing.mk continuous_of_discreteTopology
    continuous_of_discreteTopology (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (Subsingleton.elim _ _) isEmptyElim isEmptyElim
    isEmptyElim isEmptyElim isEmptyElim isEmptyElim ⟨1, one_pos, fun p => isEmptyElim p.2⟩
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ?_⟩
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  have := subsingleton_singularCohomology_one_of_isEmpty S'.surface
  refine ⟨β, hβ, ?_⟩
  rw [h, Subsingleton.elim (W₁.toBordismB.pushLagrangian S.lagrangian) S'.lagrangian,
    LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, sub_zero]

/-- On a surface without points the pairing of every theory is the product of the values of the two
vectors. -/
theorem dualityPairing_of_isEmpty (Z : ExtendedTQFTB V) (S : BordismB.ExtendedSurface)
    [IsEmpty S.surface.carrier] [IsEmpty (opposite S).surface.carrier]
    (y : V (opposite S)) (x : V S) :
    dualityPairing Z S (y ⊗ₜ[ℂ] x) =
      Z.unit (Z.map (⟨emptyBordism _ _, 0⟩ : ExtendedBordismB _ .empty) y) *
        Z.unit (Z.map (⟨emptyBordism _ _, 0⟩ : ExtendedBordismB _ .empty) x) := by
  have h₁ := Z.map_sum (⟨emptyBordism (opposite S).surface _, 0⟩ : ExtendedBordismB _ .empty)
    (⟨emptyBordism S.surface _, 0⟩ : ExtendedBordismB _ .empty) y x
  have h₂ := Z.map_leftUnitor .empty
    (Z.map (⟨emptyBordism (opposite S).surface _, 0⟩ : ExtendedBordismB _ .empty) y)
    (Z.map (⟨emptyBordism S.surface _, 0⟩ : ExtendedBordismB _ .empty) x)
  rw [← h₁] at h₂
  have e₁ : IsEmpty ((⟨emptyBordism (opposite S).surface _, 0⟩ : ExtendedBordismB _ .empty).sum
      (⟨emptyBordism S.surface _, 0⟩ : ExtendedBordismB _ .empty)).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (_ ⊕ _))
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_of_isEmpty (X := ExtendedBordismB.evaluation S) e₁
    (W₂ := ExtendedBordismB.mappingCylinder (S := BordismB.ExtendedSurface.empty.sum .empty)
      (S' := .empty) (ClosedOrientedManifold.emptySum _)
      (ClosedOrientedManifold.preserves_emptySum _))
    (isEmpty_cylinder_carrier BordismB.ExtendedSurface.empty.surface inferInstance)
    (isEmpty_evaluation S inferInstance) rfl
  refine (congrArg Z.unit ((LinearMap.congr_fun (Z.map_gluing _ _ _ _ _ h) _).trans h₂)).trans ?_
  rw [map_smul, smul_eq_mul]

/-- In the trivial theory the pairing is the product. -/
theorem dualityPairing_trivial (S : BordismB.ExtendedSurface) (y x : ℂ) :
    dualityPairing trivial S (y ⊗ₜ[ℂ] x) = y * x :=
  rfl

/-- In the theory of the empty 3-manifold, which sees weights, the pairing of a surface without
points is the product of the two values: the bent cylinder has the weight `0`. -/
theorem dualityPairing_anomaly (κ : ℂˣ) (S : BordismB.ExtendedSurface)
    (h : IsEmpty S.surface.carrier) (y : AnomalySpace (opposite S)) (x : AnomalySpace S) :
    dualityPairing (anomaly κ) S (y ⊗ₜ[ℂ] x) = y ⟨h⟩ * x ⟨h⟩ :=
  anomaly_pairing_apply κ S h y x

/-- Without extension data the pairing is that of the plain theory. -/
theorem exists_dualityPairing_eq (Z : ThreeDimTQFT) (S : BordismB.ExtendedSurface) :
    ∃ e : Z.obj S.surface.reverse ≃ₗ[ℂ] Module.Dual ℂ (Z.obj S.surface),
      ∀ y x, dualityPairing (ofThreeDimTQFT Z).toExtendedTQFTB S (y ⊗ₜ[ℂ] x) = e y x := by
  obtain ⟨e, he⟩ := ofThreeDimTQFT_pairing Z S
  exact ⟨e, fun y x => (he y x).symm⟩

end Published3.ExtendedTQFT.DualityPairingSanity

end
