/-
Product neighbourhoods of locally flat spheres in 3-manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.FlatSphere
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.SliceSurface

/-!
# Product neighbourhoods of locally flat spheres

A locally flat 2-sphere in a 3-manifold without boundary, compact or not, has an open
neighbourhood homeomorphic to the product of the sphere with the line, the sphere being the middle
level. No orientation is used: a sphere is simply connected, so it has two sides.

## Main results

* `StandardForms.ZeroSurgerySpheres.exists_isOpenEmbedding_sphere_prod_real`
-/

noncomputable section

open Set Topology Metric

namespace StandardForms.ZeroSurgerySpheres

variable {M : Type*} [TopologicalSpace M]

/-- A locally flat sphere in a 3-manifold without boundary is the middle level of an open
embedding of its product with the line. -/
theorem exists_isOpenEmbedding_sphere_prod_real [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (φ : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c ∧
      range (fun x => c (x, 0)) = S := by
  have hM := Canon.manifoldInterior_eq_univ_of_chartedSpace (M := M) (n := 3)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace S := φ.toHomotopyEquiv.simplyConnectedSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range fun x => φ.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin 2)) (φ x))
      chartAt := fun x => φ.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanSpace ℝ (Fin 2)) (φ x))
      mem_chart_source := fun x =>
        ⟨mem_univ x, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (φ x)⟩
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hflat : ∀ x ∈ S, TopManifold.HasFlatChartAt 3 2 S x := fun x hx =>
    hS.hasFlatChartAt_of_interior hM hx
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hcompact : IsCompact S := isCompact_iff_compactSpace.2 φ.symm.compactSpace
  obtain ⟨A, B, hA, hB, hAB, hAS, hBS, hO, hSA, hSB⟩ :=
    TopManifold.exists_sides_of_simplyConnected hS.2.1 hflat
  obtain ⟨b, hb, hb0⟩ := (Canon.isTwoSided_of_sides hM hcompact
    (TopManifold.isLocallyBicollared_of_hasFlatChartAt hS.2.1 hflat)
    hA hB hAB hAS hBS hO hSA hSB).toManifold3.exists_isOpenEmbedding_real hcompact
  refine ⟨fun p => b (φ.symm p.1, p.2),
    hb.comp (φ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, ?_⟩
  simp only [hb0]
  exact φ.symm.surjective.range_comp Subtype.val |>.trans Subtype.range_coe

end StandardForms.ZeroSurgerySpheres
