import Canon.Topology.Knot.FiniteType.JacobiDiagram.Mixed.Sanity


noncomputable section

open JacobiDiagram (HalfEdge)

local notation "𝕎" => TangleSkeleton.withCircles (TangleSkeleton.twist 0) 1

namespace JacobiDiagram.MixedWidening

open JacobiDiagram.MixedSanity

variable {X : TangleSkeleton} {Y : Type*}


theorem tangleJacobiSpace_mk_empty_ne_zero_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    (Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
      TangleJacobiDiagram X) (1 : R)) : TangleJacobiSpace R X) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have h2 := (Submodule.span_le (p := LinearMap.ker
    ((emptyCoeff R).comp (Finsupp.lmapDomain R R Subtype.val)))).2
    (fun r hr => LinearMap.mem_ker.2 (emptyCoeff_relator hr)) h
  simp [emptyCoeff_single, emptyDiagram, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] at h2

theorem tangleJacobiSpace_field_mk_empty_ne_zero (K : Type*) [Field K] :
    (Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
      TangleJacobiDiagram X) (1 : K)) : TangleJacobiSpace K X) ≠ 0 :=
  tangleJacobiSpace_mk_empty_ne_zero_of_nontrivial K

theorem tangleJacobiSpace_int_mk_empty_ne_zero :
    ¬ IsField ℤ ∧ (Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
      TangleJacobiDiagram X) (1 : ℤ)) : TangleJacobiSpace ℤ X) ≠ 0 :=
  ⟨Int.not_isField, tangleJacobiSpace_mk_empty_ne_zero_of_nontrivial ℤ⟩

theorem tangleWeightSystem_nontrivial_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (TangleWeightSystem R 𝕎 0) := by
  classical
  have hmem : (Submodule.Quotient.mk (Finsupp.single (⟨emptyDiagram, emptyDiagram_isBC⟩ :
      TangleJacobiDiagram 𝕎) (1 : R)) : TangleJacobiSpace R 𝕎) ∈
      TangleJacobiSpace.gradedPart R 𝕎 0 :=
    Submodule.subset_span ⟨⟨⟨emptyDiagram, emptyDiagram_isBC⟩, by
      simp [JacobiDiagram.degree, emptyDiagram]⟩, rfl⟩
  let c : TangleJacobiSpace R 𝕎 →ₗ[R] R :=
    Submodule.liftQ _ ((emptyCoeff R).comp (Finsupp.lmapDomain R R Subtype.val)) <|
      Submodule.span_le.2 fun _ hr => LinearMap.mem_ker.2 (emptyCoeff_relator hr)
  refine ⟨⟨c.domRestrict (TangleJacobiSpace.gradedPart R 𝕎 0), 0, fun h => ?_⟩⟩
  have := LinearMap.congr_fun h ⟨_, hmem⟩
  change c (Submodule.Quotient.mk _) = 0 at this
  simp only [c, Submodule.liftQ_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, emptyCoeff_single] at this
  simp [emptyDiagram] at this

theorem tangleWeightSystem_field_nontrivial (K : Type*) [Field K] :
    Nontrivial (TangleWeightSystem K 𝕎 0) :=
  tangleWeightSystem_nontrivial_of_nontrivial K


end JacobiDiagram.MixedWidening
