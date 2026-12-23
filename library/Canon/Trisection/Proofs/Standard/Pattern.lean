/-
Systems in standard position are those of the standard surface.
-/
import Canon.Trisection.Proofs.Standard.Matching
import Canon.Trisection.Proofs.Standard.Model
import Canon.Trisection.Proofs.Standard.Symmetric

/-!
# Systems in standard position and the standard surface

Two systems in standard position are carried by a positive diffeomorphism to the meridians of the
standard surface and to the system of its first `k` meridians and its other rims.

## Main results

* `HandleCalculus.Standard.exists_patternDiffeomorph`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon

/-- Systems in standard position are carried by a positive diffeomorphism to the meridians of the
standard surface, oriented with the decrease of its function, and to its first meridians and
other rims. -/
theorem exists_patternDiffeomorph {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    {G k : ℕ} (m : HandleModel G) (x y : CutVertex G S.carrier)
    (h : IsPattern k x.curve y.curve) :
    ∃ (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.f.ZeroSet) (π : Equiv.Perm (Fin G)),
      IsOrientationPreserving S.orientation (-m.orientation) φ ∧
        (∀ i, φ '' (y.curve i).range = (m.sphere.meridian (π i)).range) ∧
        ∀ i, φ '' (x.curve i).range = if (π i : ℕ) < k then (m.sphere.meridian (π i)).range
          else (m.sphere.rim (π i)).range := by
  obtain ⟨s, hs, heq, hmeet, hoff⟩ := h
  have hk : k ≤ G := hs ▸ (Finset.card_le_univ s).trans (Fintype.card_fin G).le
  have hcard : Fintype.card {i // i ∈ s} = Fintype.card {j : Fin G // (j : ℕ) < k} := by
    rw [Fintype.card_coe, hs]
    exact (Fintype.card_fin k).symm.trans (Fintype.card_congr (Fin.castLEquiv hk))
  let e := Fintype.equivOfCardEq hcard
  set π : Equiv.Perm (Fin G) := e.extendSubtype
  have hπ : ∀ i, (π i : ℕ) < k ↔ i ∈ s := fun i => by
    by_cases hi : i ∈ s
    · exact iff_of_true (e.extendSubtype_mem i hi) hi
    · exact iff_of_false (e.extendSubtype_not_mem i hi) hi
  let F' : ClosedOrientedManifold 2 := ⟨m.f.ZeroSet, -m.orientation⟩
  have : ConnectedSpace F'.carrier := m.connectedSpace
  let v' : CutVertex G F'.carrier := m.meridianSystem.reindex π
  obtain ⟨φ₀, hφ₀, hφ₀y⟩ := CutVertex.exists_diffeomorph_image_eq y v'
  obtain ⟨ψ, hψ, hψy, hψx⟩ := exists_carriedDuals (-m.orientation) (s := sᶜ)
    (y := fun i => m.sphere.meridian (π i)) (x := fun i => (x.curve i).mapDiffeomorph φ₀)
    (x' := fun i => m.sphere.rim (π i))
    (fun i j hij => m.meridianSystem.isCutSystem.1 (π.injective.ne hij))
    (fun i hi => (hmeet i (Finset.mem_compl.1 hi)).of_image φ₀
      (SimpleClosedCurve.range_mapDiffeomorph _ _) (hφ₀y i).symm)
    (fun i _ j hj => by
      rw [SimpleClosedCurve.range_mapDiffeomorph,
        show (m.sphere.meridian (π j)).range = φ₀ '' (y.curve j).range from (hφ₀y j).symm]
      exact disjoint_image_of_injective φ₀.injective (hoff i j hj.symm))
    (fun i _ j _ hij => by
      show Disjoint _ _
      rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph]
      exact disjoint_image_of_injective φ₀.injective (x.isCutSystem.1 hij))
    (fun i _ => (m.sphere.meetsOnce_meridian_rim (π i)).symm)
    (fun i _ j hj => (m.disjoint_meridian_rim (π.injective.ne hj)).symm)
    (fun i _ j _ hij => m.rimSystem.isCutSystem.1 (π.injective.ne hij))
  refine ⟨φ₀.trans ψ, π, hψ.comp hφ₀ (ψ.mdifferentiable (by simp))
    (φ₀.mdifferentiable (by simp)), fun i => ?_, fun i => ?_⟩
  · rw [← hψy i, show (m.sphere.meridian (π i)).range = φ₀ '' (y.curve i).range from
      (hφ₀y i).symm, image_image]
    rfl
  · have himage : (φ₀.trans ψ) '' (x.curve i).range = ψ '' (φ₀ '' (x.curve i).range) := by
      rw [image_image]
      rfl
    rw [himage]
    split_ifs with hi
    · rw [heq i ((hπ i).1 hi), show φ₀ '' (y.curve i).range = (m.sphere.meridian (π i)).range from
        hφ₀y i, hψy]
    · rw [← SimpleClosedCurve.range_mapDiffeomorph,
        hψx i (Finset.mem_compl.2 fun h => hi ((hπ i).2 h))]

end HandleCalculus.Standard

end
