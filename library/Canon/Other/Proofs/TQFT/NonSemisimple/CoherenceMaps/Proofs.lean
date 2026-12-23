import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.MonoidalAssembly
import Canon.Other.Proofs.TQFT.NonSemisimple.CoherenceMaps

/-!
# Proof that the graded non-semisimple theory is a monoidal functor
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism

/-- The graded theory is a monoidal functor.

Route: the proof of Corollary 5.5 of Blanchet–Costantino–Geer–Patureau-Mirand. Theorem 5.4: `Pᵗ`
is natural by `IsStatePairing.pantsProduct_natural`, bijective and homogeneous by
`bijective_pantsProduct` and `map_pantsProduct_part`. Proposition 3.9, multiplicative values:
`IsStatePairing.exists_test_disjointUnion`. Exercise 4.20, pants of pants act alike:
`IsStatePairing.vector_eq_of_pants_assoc`. Proposition 4.8, the cut of the sphere of the unit:
`IsStatePairing.exists_test_cut_gradingSphere_zero`. The states of spheres and Proposition 4.28,
shifts act by the degree: `IsStatePairing.vector_degreeShift_gradingSphere_eq_smul`,
`subsingleton_gradingSphere`. Theorem 4.26, spheres span:
`exists_isSpanningFamily_gradingSphere`. Lemma 4.22, finite dimension: `finite_gradedStateSpace`.
The unit laws: `IsStatePairing.pantsProduct_left_unitality`,
`IsStatePairing.pantsProduct_right_unitality`, using that a ball in a hole of pants does nothing
(`IsStatePairing.vector_eq_of_pants_unit`). Spheres of opposite degrees closed by pants and a cap
form a snake, a multiple of the identity (`IsStatePairing.exists_snake`). Departure: the left unit
law follows from the right one and the cut (`IsStatePairing.vector_eq_unit_left`). -/
theorem gradedStateSpace_monoidal_proved (r : ℕ) [r.AtLeastTwo] (hr : ¬ 4 ∣ r) :
    (∀ S : DecoratedSurface r, ∃ I : DecoratedCobordism S S, I.IsIdentity) ∧
    (∀ (S T U : DecoratedSurface r) (M : DecoratedCobordism S T) (N : DecoratedCobordism T U),
        ∃ K, IsComposite M N K) ∧
    (∀ (S T S' T' : DecoratedSurface r) (M : DecoratedCobordism S T)
      (N : DecoratedCobordism S' T'), ∃ K, DecoratedCobordism.IsDisjointUnion M N K) ∧
    (∀ S T U : DecoratedSurface r,
        (∃ M : DecoratedCobordism ((S.disjointUnion T).disjointUnion U)
            (S.disjointUnion (T.disjointUnion U)),
          M.IsMappingCylinder (Diffeomorph.sumAssoc (𝓡 2) _ ∞ _ _)
            (isOrientationPreserving_sumAssoc _ _ _ (by simp))) ∧
        (∃ (f : ((DecoratedSurface.empty r).disjointUnion S).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
              S.surface.carrier)
            (hf : IsOrientationPreserving
              ((DecoratedSurface.empty r).disjointUnion S).surface.orientation
              S.surface.orientation f)
            (M : DecoratedCobordism ((DecoratedSurface.empty r).disjointUnion S) S),
          (∀ x, f (Sum.inr x) = x) ∧ M.IsMappingCylinder f hf) ∧
        ∃ (f : (S.disjointUnion (DecoratedSurface.empty r)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
              S.surface.carrier)
            (hf : IsOrientationPreserving
              (S.disjointUnion (DecoratedSurface.empty r)).surface.orientation
              S.surface.orientation f)
            (M : DecoratedCobordism (S.disjointUnion (DecoratedSurface.empty r)) S),
          (∀ x, f (Sum.inl x) = x) ∧ M.IsMappingCylinder f hf) ∧
    (∃ P : ∀ S : DecoratedSurface r, DecoratedCobordism S (DecoratedSurface.empty r) →
        DecoratedCobordism (DecoratedSurface.empty r) S → ℂ, IsStatePairing P) ∧
    ∀ P : ∀ S : DecoratedSurface r, DecoratedCobordism S (DecoratedSurface.empty r) →
        DecoratedCobordism (DecoratedSurface.empty r) S → ℂ, IsStatePairing P →
      ∃ (Pt : ∀ S T : DecoratedSurface r, gradedStateSpace P S ⊗[ℂ] gradedStateSpace P T →ₗ[ℂ]
          gradedStateSpace P (S.disjointUnion T))
        (u : ℂ →ₗ[ℂ] gradedStateSpace P (DecoratedSurface.empty r)),
        (∀ S T, IsPantsProduct P S T (Pt S T)) ∧ IsUnitMap P u ∧
          ∃ _ : ∀ S : DecoratedSurface r, Module.Finite ℂ (gradedStateSpace P S),
          IsMonoidalFunctor (V := gradedStateSpace P) (gradedMultidegreePart P)
            (fun _ _ M F ↦ IsGradedStateSpaceMap P M F) Pt u :=
  ⟨fun S ↦ S.exists_isIdentity, fun _ _ _ M N ↦ exists_isComposite M N,
    fun _ _ _ _ M N ↦ M.exists_isDisjointUnion N, exists_coherenceCylinders r,
    exists_isStatePairing_of_not_dvd hr, fun P hP ↦
      hP.exists_isMonoidalFunctor_of_not_dvd hr⟩

end Canon

end
