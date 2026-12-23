/-
Images of coloured ribbon graphs under embeddings of oriented 3-manifolds.
-/
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Published2.GraphsIn.Embedding

/-!
# Images of ribbon graphs

A ribbon graph `T` of an oriented 3-manifold `M` has an image in any other oriented 3-manifold
`M'` under an embedding `f` that keeps the orientation.  The embedding need only be defined near
`T`.

## Main definitions

* `Published2.GraphsIn.map T f h`: the image `f(T)` of the ribbon graph `T`.
-/

namespace Published2.GraphsIn

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- The image `f(T)` of the coloured ribbon graph `T` of the oriented 3-manifold `M` under a map
`f : M → M'` that embeds a neighbourhood of `T` into the oriented 3-manifold `M'`.

The points of `f(T)` are the images of the points of `T`.  Its ribbons are the images of the
ribbons of `T`: their directions and their framings are moved by the differential of `f`, and
their colours are kept.  Its coupons are the squares `f ∘ w`, one for each coupon `w` of `T`, with
the colour of `w`.

See more: costantino-geer-patureau-surgery-non-semisimple p.29
See more: cooke-excision-skein-categories p.5
Convention: `f` preserves orientation; it may be any map away from `T`, so all embeddings of `M` and all diffeomorphisms are allowed. -/
noncomputable def map (T : InManifold C o) (f : M → M') (h : EmbedsNear o o' f T.support) :
    InManifold C o' where
  carrier := f '' T.carrier
  strands := (fun z => ⟨f z.1, mfderiv I I' f z.1 z.2.1, mfderiv I I' f z.1 z.2.2.1,
    z.2.2.2⟩) '' T.strands
  coupons := (fun w => (f ∘ w.1, w.2)) '' T.coupons
  exists_drawing := by
    obtain ⟨U, hU, hT, hf, hinj, ho⟩ := h
    obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
    · exact Or.inl ⟨image_empty _, image_empty _, image_empty _⟩
    · rw [P.support_graph] at hT
      have hopen : IsOpen (P.nhd ∩ P.chart ⁻¹' U) :=
        P.continuousOn_chart.isOpen_inter_preimage P.isOpen_nhd hU
      have hsub : P.diagram.support ⊆ P.nhd ∩ P.chart ⁻¹' U := fun p hp =>
        ⟨P.support_subset_nhd hp, hT (mem_image_of_mem _ hp)⟩
      have hd : ∀ p ∈ P.nhd, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p := fun p hp =>
        (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp)
      have hd' : ∀ p ∈ U, MDifferentiableAt I I' f p := fun p hp =>
        (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
      refine Or.inr ⟨InManifold.Drawing.mk P.diagram _ (f ∘ P.chart) hopen hsub
        (hf.comp (P.contMDiffOn_chart.mono inter_subset_left) inter_subset_right)
        (hinj.comp (P.injOn_chart.mono inter_subset_left) inter_subset_right)
        fun p hp => (ho _ hp.2).comp (P.preservesAt_chart p hp.1) (hd' _ hp.2) (hd p hp.1),
        (image_image f P.chart P.diagram.support).symm, ?_⟩
      have hz : ∀ z ∈ P.diagram.figure.1, z.1 ∈ P.diagram.support := fun z hz => by
        rw [Diagram.support_eq_figure]
        exact Or.inl ⟨z, hz, rfl⟩
      exact Figure.image_comp P.chart f P.diagram.figure
        (fun z h => hd _ (hsub (hz z h)).1) fun z h => hd' _ (hsub (hz z h)).2

end Published2.GraphsIn
