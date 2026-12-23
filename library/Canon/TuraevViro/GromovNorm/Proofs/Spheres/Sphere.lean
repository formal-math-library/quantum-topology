/-
The sphere and the product of a circle and a sphere do not grow.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusSphere
import Canon.Lemmas.Manifold3.SphereSplitting
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Small
import Canon.TuraevViro.GromovNorm.Proofs.Spheres.Sum

/-!
# The sphere and the product of a circle and a sphere

The 3-sphere has rate zero, so the solid torus, which is what is outside a trivial circle of it,
has rate at most zero. The product of a circle and the 2-sphere cut along the torus over the
equator is two solid tori, so its rate is at most zero too.

## Main results

* `TuraevViro.sphereBound`
-/

open Set Topology TopologicalSpace Metric

noncomputable section

namespace TuraevViro

/-- The 3-sphere is a compact oriented manifold without boundary. -/
theorem isToralManifold_sphere :
    Assembly.IsToralManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hb : TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  have : IsEmpty ↥(TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [hb]; infer_instance
  obtain ⟨ν⟩ := BorderedFloer.SolidTorus.nonempty_rOrientation_sphere
  have hU : IsOpen (TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
    rw [hb, compl_empty]; exact isOpen_univ
  obtain ⟨μ, -⟩ := TopManifold.ROrientation.exists_map_eq _ hU.isOpenEmbedding_subtypeVal ν
  exact ⟨inferInstance, TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace,
    ⟨0, ⟨Homeomorph.empty⟩⟩, ⟨μ⟩⟩

/-- The 3-sphere has rate at most zero. -/
theorem upperGrowthRate_le_zero_sphere
    (T : GluedTetrahedra (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : T.upperGrowthRate ≤ 0 := by
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace isToralManifold_sphere.manifold
  have hb : TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨μ⟩ := isToralManifold_sphere.oriented
  let : ChartedSpace (EuclideanHalfSpace 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := cs
  exact (T.upperGrowthRate_eq_zero_of_sphere
    { torus := Fin.elim0
      isEmbedding := fun i => i.elim0
      disjoint := fun i => i.elim0
      iUnion_range := by rw [iUnion_of_empty, ← TopManifold.boundary_eq_modelBoundary, hb] }
    μ (Homeomorph.refl _)).le

/-- A space homeomorphic to the solid torus has rate at most zero. -/
theorem upperGrowthRate_le_zero_of_solidTorus {N : Type} [TopologicalSpace N]
    (e : Circle × closedBall (0 : ℂ) 1 ≃ₜ N) (T : GluedTetrahedra N) : T.upperGrowthRate ≤ 0 := by
  obtain ⟨f, hf, ⟨g⟩⟩ := Manifold3.SolidTorusSplitting.exists_chart_compl_revolution
  exact (Assembly.upperGrowthRate_le_of_homeomorph (e.symm.trans g).symm
    (upperGrowthRate_le_of_isToralManifold_trivialCircle isToralManifold_sphere hf (a := 0)
      fun T => (upperGrowthRate_le_zero_sphere T).trans_eq EReal.coe_zero.symm) T).trans_eq
    EReal.coe_zero

/-- **The sphere and the product of a circle and a sphere do not grow.** -/
theorem sphereBound : Assembly.SphereBound := by
  intro M _ hM hcase T
  rcases hcase with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Assembly.upperGrowthRate_le_of_homeomorph f.symm upperGrowthRate_le_zero_sphere T
  obtain ⟨c, hc, ⟨g⟩⟩ := Manifold3.SolidTorusSplitting.exists_equatorBand
  let one : (Circle × Circle) ≃ₜ Fin 1 × (Circle × Circle) :=
    (Homeomorph.uniqueProd (Fin 1) _).symm
  have hband : IsOpenEmbedding (f.symm ∘ c) := f.symm.isOpenEmbedding.comp hc
  have himage : (f.symm ∘ c) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      f ⁻¹' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
    rw [image_comp, f.image_symm]
  let e := g.trans ((f.sets (s := ((f.symm ∘ c) '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (t := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (by rw [himage]; rfl)).symm)
  have hN := hM.compl_band one hband
  refine (cutTorusBound M hM _ hband 0 (fun T => ?_) T).trans_eq EReal.coe_zero
  refine (T.upperGrowthRate_le_of_clopen hN.manifold (A := 0) (B := 0)
    (U := ⟨e '' range Sum.inl, e.isOpenMap _ isOpen_range_inl⟩)
    (V := ⟨e '' range Sum.inr, e.isOpenMap _ isOpen_range_inr⟩)
    ⟨disjoint_image_of_injective e.injective isCompl_range_inl_range_inr.disjoint,
      codisjoint_iff_le_sup.2 (by
        intro x _
        obtain ⟨y | y, rfl⟩ := e.surjective x
        exacts [Or.inl (mem_image_of_mem e (mem_range_self y)),
          Or.inr (mem_image_of_mem e (mem_range_self y))])⟩
    (fun T => ?_) fun T => ?_).trans_eq (by rw [add_zero])
  · exact (upperGrowthRate_le_zero_of_solidTorus
      (IsEmbedding.inl.toHomeomorph.trans (e.image _)) T).trans_eq EReal.coe_zero.symm
  · exact (upperGrowthRate_le_zero_of_solidTorus
      (IsEmbedding.inr.toHomeomorph.trans (e.image _)) T).trans_eq EReal.coe_zero.symm

end TuraevViro

end
