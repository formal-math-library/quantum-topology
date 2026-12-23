import Canon.Lemmas.RibbonGraph.InManifoldMap

/-!
# The image of a ribbon graph under an embedding

## Main definitions

* `Published2.RibbonSkein.graphImage`: the image of a coloured ribbon graph of an oriented
  3-manifold under an orientation-preserving embedding into another one.
-/

universe v u

open CategoryTheory Set Function RibbonGraphB
open scoped Manifold ContDiff

namespace Published2.RibbonSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The **image** `φ(T)` of a `C`-coloured ribbon graph `T` of the oriented manifold `M` under an
orientation-preserving embedding `φ : M → M'`. Points are moved by `φ`, the directions and framings
of the ribbons by its differential, and all colours are kept. When `M` is an open subset of `M'` and
`φ` the inclusion, this is the graph `T` seen in the larger manifold.

See more: cooke-excision-skein-categories p.5
Convention: an embedding is given as a smooth injective map which preserves orientations. -/
noncomputable def graphImage (T : InManifold C o) {φ : M → M'} (hφ : ContMDiff I I' ∞ φ)
    (hinj : Injective φ) (ho : o.Preserves o' φ) : InManifold C o' where
  carrier := φ '' T.carrier
  strands := (fun z => ⟨φ z.1, mfderiv I I' φ z.1 z.2.1, mfderiv I I' φ z.1 z.2.2.1,
    z.2.2.2⟩) '' T.strands
  coupons := (fun w => (φ ∘ w.1, w.2)) '' T.coupons
  exists_drawing := by
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · exact Or.inl ⟨image_empty _, image_empty _, image_empty _⟩
    · have hP {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) :
          MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p :=
        (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)
      refine Or.inr ⟨.mk P.diagram P.nhd (φ ∘ P.chart) P.isOpen_nhd P.support_subset_nhd
        (hφ.comp_contMDiffOn P.contMDiffOn_chart) (hinj.comp_injOn P.injOn_chart) fun p hp =>
          (ho _).comp (P.preservesAt_chart p hp) (hφ.mdifferentiable (by simp) _) (hP hp),
        (image_image φ P.chart P.diagram.support).symm, ?_⟩
      refine Figure.image_comp P.chart φ P.diagram.figure (fun z hz => hP (P.support_subset_nhd ?_))
        fun z _ => hφ.mdifferentiable (by simp) _
      rw [Diagram.support_eq_figure]
      exact Or.inl ⟨z, hz, rfl⟩

end Published2.RibbonSkein
