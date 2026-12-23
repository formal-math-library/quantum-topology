import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleModel
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.Basis
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SimpleUnique
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SquareFunctional
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.Simple

/-!
# The basis of an ideal triangle by simple diagrams

When the model value with the weights of the square gives an algebra map on the stated skein
algebra of the model triangle, the simple diagrams in positive order with increasing states form a
basis of that of every ideal triangle, adapted to the numbers of ends, with one member for each
numbers of ends and of signs `+`.

## Main results

* `Canon.MarkedSurface.IsIdealTriangle.exists_adaptedBasis`
-/

noncomputable section

open Set Function MulOpposite TensorProduct
open scoped Manifold ContDiff

namespace Canon

open Skein StripModel QuantumTrace

section Diffeomorph

variable {F F' : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [IsManifold (𝓡∂ 2) ∞ F']

/-- A diffeomorphism carries the numbers of ends along. -/
lemma Skein.Tangle.endsOn_map (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (T : Skein.Tangle F) (x : F) :
    (T.map ψ).endsOn (ψ x) = T.endsOn x :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => by
      have h' := h.map ψ.symm
      simpa [Skein.Tangle.map, Skein.Tangle.endPoint, proj_framedMap, thickMap] using h',
    fun h => h.map ψ⟩)

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
/-- A diffeomorphism carries an edge system to one. -/
lemma Skein.IsEdgeSystem.map {y : Fin 3 → F} (hy : IsEdgeSystem y)
    (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') : IsEdgeSystem (ψ ∘ y) where
  cover x hx := by
    obtain ⟨j, hj⟩ := hy.cover (ψ.symm x)
      (((ψ.symm.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).1 hx)
    exact ⟨j, by simpa using hj.map ψ⟩
  eq_of_sameBoundaryEdge i j h :=
    hy.eq_of_sameBoundaryEdge i j (by simpa using h.map ψ.symm)

end Diffeomorph

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- An ideal triangle has a basis of simple positively ordered diagrams with increasing states,
adapted to the numbers of ends, as soon as the model value with the weights of the square gives
an algebra map. -/
theorem MarkedSurface.IsIdealTriangle.exists_adaptedBasis {S : MarkedSurface}
    (hS : S.IsIdealTriangle) (τ : IdealTriangulation S)
    (g : StatedSkeinAlgebra (surface false).puncturedOrientation q⁻¹ →ₐ[R]
      (Module.End R (CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4)))ᵐᵒᵖ)
    (hg : ∀ α, unop (g (StatedSkeinAlgebra.mk _ _ α)) = modelValue (squareWeights q) α) :
    ∃ (κ : Type) (D : κ → StatedTangle S.punctured),
      LinearIndependent R
        (fun x => StatedSkeinAlgebra.mk S.puncturedOrientation q⁻¹ (D x)) ∧
      Submodule.span R
        (range fun x => StatedSkeinAlgebra.mk S.puncturedOrientation q⁻¹ (D x)) = ⊤ ∧
      (∀ γ : StatedTangle S.punctured,
        StatedSkeinAlgebra.mk S.puncturedOrientation q⁻¹ γ ∈ Submodule.span R
          ((fun x => StatedSkeinAlgebra.mk S.puncturedOrientation q⁻¹ (D x)) ''
            {x | (D x).endsOn ≤ γ.endsOn})) ∧
      (Injective fun x => ((D x).endsOn, (D x).plusOn)) ∧
      ∀ β : StatedTangle S.punctured, β.toTangle.IsSimple → β.toTangle.IsPositivelyOrdered →
        β.IsIncreasing → ∃ x, (D x).endsOn = β.endsOn ∧ (D x).plusOn = β.plusOn ∧
          StatedSkeinAlgebra.mk S.puncturedOrientation q⁻¹ (D x) =
            StatedSkeinAlgebra.mk S.puncturedOrientation q⁻¹ β := by
  obtain ⟨(d : (surface false).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured), hd⟩ :=
    hS.exists_diffeomorph_model τ
  have hd' : IsOrientationPreserving S.puncturedOrientation (surface false).puncturedOrientation
      d.symm := IsOrientationPreserving.of_inverse hd d.contMDiff d.symm.contMDiff
    d.apply_symm_apply
  set φ : StatedSkeinAlgebra S.puncturedOrientation q⁻¹ →ₐ[R]
      (Module.End R (CoordinateSL2 (q ^ 4) ⊗[R] CoordinateSL2 (q ^ 4)))ᵐᵒᵖ :=
    g.comp (StatedSkeinAlgebra.mapHom hd' q⁻¹)
  have hends : ∀ (γ : StatedTangle S.punctured) j,
      (γ.map d.symm).endsOn (sidePoint j) = γ.endsOn (d (sidePoint j)) := fun γ j => by
    conv_lhs => rw [← d.symm_apply_apply (sidePoint j)]
    exact Tangle.endsOn_map d.symm γ.toTangle _
  have hφ : ∀ γ : StatedTangle S.punctured, unop (φ (StatedSkeinAlgebra.mk _ _ γ)) =
      modelValue (squareWeights q) (γ.map d.symm) := fun γ => by
    rw [AlgHom.comp_apply, StatedSkeinAlgebra.mapHom_mk]
    exact hg _
  obtain ⟨κ, D, hli, htop, hbound, hinj, hmem⟩ :=
    (isEdgeSystem_sidePoint.map d).exists_adaptedBasis (o := S.puncturedOrientation) (u := q⁻¹)
      (fun T => T.IsSimple ∧ T.IsPositivelyOrdered)
      (StatedSkeinAlgebra.mk_mem_span_simple q⁻¹ (hS.isPuncturedBordered τ).2)
      (fun T hT i => hT.1.not_sameBoundaryEdge hS τ i)
      (fun T T' hT hT' h => hT.1.isIsotopic_of_endsOn_eq hT'.1 hS τ hT.2 hT'.2 h)
      (squareValue φ)
      (fun γ => by
        rw [squareValue_apply, hφ]
        have h : modelValue (squareWeights q) (γ.map d.symm) (1 ⊗ₜ 1) ∈ _ :=
          modelValue_squareWeights_mem (γ.map d.symm)
        rwa [hends, hends] at h)
      (fun i => by
        have h := squareMonomial_mem_map_modelValue g hg i
        rw [Submodule.map_span] at h ⊢
        refine Submodule.span_mono ?_ h
        rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
        refine ⟨_, ⟨γ.map d, ?_, rfl⟩, ?_⟩
        · rwa [show (γ.map d).endsOn ((d ∘ sidePoint) 1) = γ.endsOn (sidePoint 1) from
              Tangle.endsOn_map d γ.toTangle _,
            show (γ.map d).endsOn ((d ∘ sidePoint) 2) = γ.endsOn (sidePoint 2) from
              Tangle.endsOn_map d γ.toTangle _]
        · have e : StatedSkeinAlgebra.mk (surface false).puncturedOrientation q⁻¹
              ((γ.map d).map d.symm) = StatedSkeinAlgebra.mk _ (R := R) q⁻¹ γ :=
            congrArg _ (StatedTangle.map_symm_map d.symm γ)
          rw [squareValue_apply, squareValue_apply, hφ, ← hg, e])
  exact ⟨κ, D, hli, htop, hbound, hinj, fun β h h' hi => hmem β ⟨h, h'⟩ hi⟩

end Canon

end
