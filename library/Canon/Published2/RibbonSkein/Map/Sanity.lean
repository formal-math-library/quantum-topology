import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.Skein.RibbonSkein.Space
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecTrace
import Canon.Published2.RibbonSkein.Map

/-!
# Tests for the linear maps of skein modules that embeddings induce

The values on classes determine the map. The maps are functorial, they depend only on the isotopy
class of the embedding, and a diffeomorphism has the map of the library. An unknot of a manifold
that lies in an embedded copy of space has its dimension as value.
-/

namespace Published2.RibbonSkein.MapSanity

universe v u

open CategoryTheory MonoidalCategory Function RibbonGraphB
open _root_.RibbonSkein (skeinModule)
open scoped Manifold ContDiff

variable {k : Type*} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  [IsManifold I'' ∞ M''] [T2Space M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {φ : M → M'} {ψ : M' → M''}

/-- The class of a ribbon graph goes to the class of its image. -/
theorem map_graphClass (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ)
    (T : InManifold V o) :
    map k θ hφ hinj ho (graphClass k θ T) = graphClass k θ (graphImage T hφ hinj ho) :=
  skeinModule.lift_mk _ _ _ T

/-- The values on the classes of ribbon graphs determine the map. -/
theorem eq_map (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ)
    (f : skeinModule k θ o →ₗ[k] skeinModule k θ o') (hf : ∀ T : InManifold V o,
      f (graphClass k θ T) = graphClass k θ (graphImage T hφ hinj ho)) :
    f = map k θ hφ hinj ho :=
  skeinModule.hom_ext fun T => (hf T).trans (map_graphClass hφ hinj ho T).symm

/-- The identity induces the identity. -/
theorem map_id (o' : Manifold.Orientation I' M') :
    map k θ contMDiff_id injective_id (Manifold.Orientation.Preserves.id o') = LinearMap.id := by
  refine (eq_map _ _ _ _ fun T => congrArg (graphClass k θ) ?_).symm
  refine InManifold.ext_figure (Prod.ext ?_ ?_)
  · refine ((Set.image_congr fun z _ => ?_).trans (Set.image_id _)).symm
    simp [mfderiv_id]
  · exact (Set.image_id _).symm

/-- A composite of embeddings induces the composite of the maps. -/
theorem map_comp (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ)
    (hψ : ContMDiff I' I'' ∞ ψ) (hinj' : Injective ψ) (ho' : o'.Preserves o'' ψ)
    (ho'' : o.Preserves o'' (ψ ∘ φ)) :
    map k θ (hψ.comp hφ) (hinj'.comp hinj) ho'' =
      map k θ hψ hinj' ho' ∘ₗ map k θ hφ hinj ho := by
  refine (eq_map _ _ _ _ fun T => ?_).symm
  rw [LinearMap.comp_apply, map_graphClass, map_graphClass]
  refine congrArg (graphClass k θ) (InManifold.ext_figure (Prod.ext ?_ ?_))
  · refine (Set.image_image _ _ _).trans (Set.image_congr fun z _ => ?_)
    rw [mfderiv_comp z.1 (hψ.mdifferentiable (by simp) _) (hφ.mdifferentiable (by simp) _)]
    rfl
  · exact Set.image_image (fun w => (ψ ∘ w.1, w.2)) (fun w => (φ ∘ w.1, w.2)) T.coupons

/-- An orientation-preserving diffeomorphism induces the isomorphism that it gives. -/
theorem map_diffeomorph (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (ho : o.Preserves o' Φ) :
    map k θ Φ.contMDiff Φ.injective ho = skeinModule.equivDiffeomorph k θ Φ ho :=
  skeinModule.hom_ext fun T => (map_graphClass _ _ _ T).trans
    (skeinModule.equivDiffeomorph_mk Φ ho T).symm

omit [BraidedCategory V] [Preadditive V] [MonoidalPreadditive V] [T2Space M'] in
/-- A ribbon graph without points has the empty graph as image. -/
theorem graphImage_eq_void (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ)
    {T : InManifold V o} (hT : T.support = ∅) : graphImage T hφ hinj ho = InManifold.void o' := by
  rw [InManifold.eq_of_support_eq_empty hT (InManifold.void_support o)]
  exact InManifold.ext_figure (Prod.ext (Set.image_empty _) (Set.image_empty _))

/-- The class of the empty graph goes to the class of the empty graph. -/
theorem map_void (hφ : ContMDiff I I' ∞ φ) (hinj : Injective φ) (ho : o.Preserves o' φ) :
    map k θ hφ hinj ho (graphClass k θ (InManifold.void o : InManifold V o)) =
      graphClass k θ (InManifold.void o') :=
  (map_graphClass hφ hinj ho _).trans
    (congrArg _ (graphImage_eq_void hφ hinj ho (InManifold.void_support o)))

/-- The members of a smooth family of embeddings all induce the same map. -/
theorem map_eq_of_family {F : ℝ → M → M'} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ (uncurry F))
    (hs : ∀ t, ContMDiff I I' ∞ (F t)) (hinj : ∀ t, Injective (F t))
    (ho : ∀ t, o.Preserves o' (F t)) (s t : ℝ) :
    map k θ (hs s) (hinj s) (ho s) = map k θ (hs t) (hinj t) (ho t) := by
  refine eq_map _ _ _ _ fun T => ?_
  rw [map_graphClass]
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · rw [graphImage_eq_void _ _ _ (InManifold.void_support o),
      graphImage_eq_void _ _ _ (InManifold.void_support o)]
  · refine skeinModule.mk_eq_of_isotopic ?_
    simp only [← graph_mapDrawing P (hs _) (hinj _) (ho _)]
    exact _root_.RibbonSkein.EmbeddedRibbonGraph.isotopic_graph_of_family (U := P.nhd)
      (Q := fun t => mapDrawing P (hs t) (hinj t) (ho t)) (fun _ => rfl) (fun _ => rfl)
      (hF.comp_contMDiffOn (contMDiffOn_fst.prodMk
        (P.contMDiffOn_chart.comp contMDiffOn_snd fun _ hx => hx.2))) s t

/-- For vector spaces with the trivial twist, the unknot in an embedded copy of space, with colour
`W`, has the class of the empty graph times the dimension of `W`. -/
theorem graphClass_graphImage_unknot (K : Type) [Field K] (W : FGModuleCat K)
    {φ : ℝ × ℝ × ℝ → M'} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I' ∞ φ) (hinj : Injective φ)
    (ho : spaceManifoldOrientation.Preserves o' φ) :
    graphClass K (Iso.refl (𝟭 (FGModuleCat K)))
        (graphImage (drawnGraph _ (RibbonDiagramB.isDrawn_closure_id W)) hφ hinj ho) =
      (Module.finrank K W : K) •
        graphClass K (Iso.refl (𝟭 (FGModuleCat K))) (InManifold.void o') := by
  have he : RibbonDiagramB.eval (Iso.refl (𝟭 (FGModuleCat K)))
      (RibbonDiagramB.id (FreeMonoidalCategory.of (W, true))).closure =
        (Module.finrank K W : K) • 𝟙 (𝟙_ (FGModuleCat K)) := by
    rw [RibbonDiagramB.eval_closure, RibbonDiagramB.eval_id]
    have h := TensorCat.fgModuleCat_loop_braiding K W (𝟙 W)
    rw [show LinearMap.trace K W (𝟙 W : W ⟶ W).hom.hom = (Module.finrank K W : K) from
      LinearMap.trace_id K W] at h
    refine Eq.trans ?_ h
    congr 2
  have h := congrArg (map K (Iso.refl (𝟭 (FGModuleCat K))) hφ hinj ho)
    (_root_.RibbonSkein.mk_drawnGraph_eq_smul TensorCat.isRibbon_refl_of_symmetric
      (RibbonDiagramB.isDrawn_closure_id W) (RibbonDiagramB.isDrawn_id .unit) _ he)
  rw [map_smul] at h
  refine (map_graphClass hφ hinj ho _).symm.trans (h.trans (congrArg _ ?_))
  exact (map_graphClass hφ hinj ho _).trans
    (congrArg _ (graphImage_eq_void hφ hinj ho support_drawnGraph_id_unit))

end Published2.RibbonSkein.MapSanity
