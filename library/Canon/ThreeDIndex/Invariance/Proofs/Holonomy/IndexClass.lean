/-
Equal indices at image classes, from triangulations linked through their holonomies.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.Faithful
import Canon.ThreeDIndex.Invariance.Proofs.Transport.Index

/-!
# The index at image classes

When the developments of the lifts of two triangulations of one manifold are linked, each class
of one has exactly one image in the other and the indices at the two exist and are equal.

## Main results

* `SpineCalculus.exists_index_of_isIndexLinked`: equal indices at image classes.
* `SpineCalculus.exists_index_image_of_mapHomeo`: along a homeomorphism.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups Manifold OnePoint

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [CompactSpace M] {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} {r : ℕ}

variable {T₁ : GluedTetrahedra M}

/-- **Equal indices at image classes**, for triangulations with linked lift developments. -/
theorem exists_index_of_isIndexLinked (hS : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hT : T.IsOrientedIdeal)
    (hT₁ : T₁.IsOrientedIdeal) {D : letI := cuspAction hS; Development T S.Γ S.Cusp}
    {D₁ : letI := cuspAction hS; Development T₁ S.Γ S.Cusp} (hD : IsLiftDevelopment hS D)
    (hD₁ : IsLiftDevelopment hS D₁)
    (hlink : letI := cuspAction hS; IsIndexLinked (cuspShift hS h) D D₁)
    (x : T.PeripheralHomology) :
    (∃! x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁) ∧
      ∀ x₁, T.IsImageClass (Homeomorph.refl M) T₁ x x₁ →
        ∃ I, T.IsPeripheralIndex x I ∧ T₁.IsPeripheralIndex x₁ I := by
  let := cuspAction hS
  refine ⟨existsUnique_isImageClass hM _ hT hT₁ x, fun x₁ hx => ?_⟩
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨φ₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  exact hlink.2.2 φ φ₁ ((hD.isImageClass_iff hS h hM hD₁ hT hT₁ φ φ₁).1 hx).symm

omit [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] [CompactSpace M] in
/-- Equal indices at images under a homeomorphism follow from those of the carried triangulation
at images under the identity. -/
theorem exists_index_image_of_mapHomeo {N : Type*} [TopologicalSpace N] (f : M ≃ₜ N)
    {T' : GluedTetrahedra N} (x : T.PeripheralHomology)
    (hx : (∃! x', (T.mapHomeo f).IsImageClass (Homeomorph.refl N) T' x x') ∧
      ∀ x', (T.mapHomeo f).IsImageClass (Homeomorph.refl N) T' x x' →
        ∃ I, (T.mapHomeo f).IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I) :
    (∃! x', T.IsImageClass f T' x x') ∧
      ∀ x', T.IsImageClass f T' x x' →
        ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex x' I :=
  ⟨hx.1, fun x' hx' => let ⟨I, hI, hI'⟩ := hx.2 x' hx'
    ⟨I, (isPeripheralIndex_mapHomeo_iff T f x I).1 hI, hI'⟩⟩

end SpineCalculus

end
