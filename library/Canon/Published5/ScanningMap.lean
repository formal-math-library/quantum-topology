import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Published5.ModelEmbeddings
import Canon.Published5.ManifoldPreimage
import Canon.Published5.ScanningExponential
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Scanning maps

A scanning exponential of a manifold `M` gives each interior point `m` a view of the closed
manifolds in `M`: their preimages in the tangent space of `m`. From the boundary nothing is seen.
This is defined here for the model spaces `M` of manifolds with boundary, such as vector spaces,
half spaces and quadrants.

## Main definitions

* `Published5.scan e`: the scanning map of the scanning exponential `e`.
* `Published5.ScanningExponential.translation V`: the scanning exponential `e(m, v) = m + v`.
-/

open Bundle Filter Function HigherBord Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Published5

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]

/-- A point of a model space is interior when its image is. -/
theorem mem_interior_modelSpace {I : ModelWithCorners ℝ V H} {m : H} :
    m ∈ I.interior H ↔ I m ∈ interior (range I) :=
  .rfl

namespace ScanningExponential

variable {I : ModelWithCorners ℝ V H} (e : ScanningExponential I H)

/-- The view of the surroundings of the point `m` of a model space that a scanning exponential
gives: the map `v ↦ e(m, v)`, with values in the vector space of the model. -/
def view (m : H) (v : V) : V :=
  I (e.toFun ⟨m, v⟩)

theorem contMDiff_view : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun p : H × V => e.view p.1 p.2 := by
  have h := I.contMDiff.comp (e.contMDiff_toFun.comp
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I) (n := ∞)))
  convert! h
  rw [chartedSpaceSelf_prod]
  rfl

/-- The view from an interior point is smooth. -/
theorem contDiff_view (m : H) : ContDiff ℝ ∞ (e.view m) :=
  (e.contMDiff_view.comp (contMDiff_const.prodMk contMDiff_id)).contDiff

/-- The view from an interior point is injective. -/
theorem injective_view {m : H} (hm : m ∈ I.interior H) : Injective (e.view m) :=
  I.injective.comp (e.isSmoothEmbedding m hm).isEmbedding.injective

/-- The view from an interior point has bijective derivatives. -/
theorem bijective_fderiv_view [FiniteDimensional ℝ V] {m : H} (hm : m ∈ I.interior H) (v : V) :
    Bijective (fderiv ℝ (e.view m) v) := by
  have h := ((e.isSmoothEmbedding m hm).isImmersion.isImmersionAt v).mfderiv_injective (by simp)
  have hd : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e.view m) v = _ :=
    mfderiv_comp v I.mdifferentiableAt
      ((e.isSmoothEmbedding m hm).contMDiff.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, I.hasMFDerivAt.mfderiv] at hd
  have hi : Injective (fderiv ℝ (e.view m) v) := by
    rw [hd]
    exact h
  exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (e.view m) v : V →ₗ[ℝ] V)) hi⟩

/-- The views from the interior points form a smooth family of embeddings. -/
theorem isEmbeddingFamily_view [FiniteDimensional ℝ V] :
    IsEmbeddingFamily (interior (range I)) fun p : V × V => e.view (I.symm p.1) p.2 := by
  have hI {b : V} (hb : b ∈ interior (range I)) : I.symm b ∈ I.interior H := by
    rwa [mem_interior_modelSpace, I.right_inv (interior_subset hb)]
  refine ⟨isOpen_interior, ?_, fun b hb => e.injective_view (hI hb),
    fun b hb => e.bijective_fderiv_view (hI hb)⟩
  have h1 : ContMDiffOn 𝓘(ℝ, V × V) (I.prod 𝓘(ℝ, V)) ∞ (fun p : V × V => (I.symm p.1, p.2))
      (interior (range I) ×ˢ univ) :=
    (I.contMDiffOn_symm.comp contDiff_fst.contMDiff.contMDiffOn fun p hp =>
      (interior_subset hp.1 : p.1 ∈ range I)).prodMk contDiff_snd.contMDiff.contMDiffOn
  exact (e.contMDiff_view.comp_contMDiffOn h1).contDiffOn

/-- The exponential sends the tangent space of a boundary point into the boundary. -/
theorem toFun_mem_boundary {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] (e : ScanningExponential I M) {m : M} (hm : m ∈ I.boundary M) (v : V) :
    e.toFun ⟨m, v⟩ ∈ I.boundary M := by
  by_contra h
  obtain ⟨O, -, hO, -, h'⟩ := e.exists_isOpen {e.toFun ⟨m, v⟩}ᶜ isOpen_compl_singleton
    fun x hx hxv => h (hxv ▸ hx)
  exact h' m (hO hm) v rfl

end ScanningExponential

section

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ} {V H : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H}

/-- Near a point of the boundary nothing is seen in a compact set. -/
theorem ScanningExponential.eventually_disjoint (e : ScanningExponential I H)
    {p : {W : ManifoldSpace F E d V // W.manifold.1 ⊆ interior (range I)} × H}
    (hp : p.2 ∉ I.interior H) {K : Set V} (hK : IsCompact K) :
    ∀ᶠ q in 𝓝 p, Disjoint (e.view q.2 ⁻¹' q.1.1.manifold.1) K := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  have hW : IsClosed p.1.1.manifold.1 :=
    closure_subset_iff_isClosed.1 (by simpa using p.1.1.manifold.2.2.1)
  have hv : Continuous fun q : H × V => e.view q.1 q.2 := e.contMDiff_view.continuous
  have hK' : IsCompact (e.view p.2 '' K) := hK.image (hv.comp (.prodMk_right p.2))
  have hd : Disjoint (e.view p.2 '' K) p.1.1.manifold.1 := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ hvW
    exact (I.disjoint_interior_boundary (M := H)).le_bot
      ⟨p.1.2 hvW, e.toFun_mem_boundary (I.isBoundaryPoint_iff_not_isInteriorPoint _ |>.2 hp) v⟩
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_cthickenings hK' hW
  have h1 := ((isOpen_setOf_tangentVectors_misses
    (hK'.cthickening.prod (isCompact_singleton (x := (0 : V))))).preimage
      (ManifoldSpace.continuous_forget.comp (continuous_subtype_val.comp
        continuous_fst))).mem_nhds (x := p) (Set.disjoint_left.2 fun x hx hxW =>
          Set.disjoint_left.1 hdis hx.1 (Metric.self_subset_cthickening _ hxW.1))
  have h2 : ∀ᶠ m in 𝓝 p.2, ∀ v ∈ K, e.view m v ∈ Metric.cthickening δ (e.view p.2 '' K) :=
    hK.eventually_forall_of_forall_eventually fun v hvK =>
      (hv.continuousAt.eventually_mem (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening hδ _ (mem_image_of_mem _ hvK)))).mono
          fun _ h => Metric.thickening_subset_cthickening _ _ h
  filter_upwards [h1, continuous_snd.continuousAt.eventually h2] with q hq hq'
  exact Set.disjoint_left.2 fun v hvW hvK =>
    Set.disjoint_left.1 hq (show (e.view q.2 v, (0 : V)) ∈ _ from ⟨hq' v hvK, rfl⟩)
      ⟨hvW, zero_mem _⟩

open scoped Classical in
/-- The **scanning map** of a scanning exponential `e` of a manifold `M`: it sends a manifold `W` in
the interior of `M`, closed as a subset, and a point `m` of `M` to the manifold `e_m⁻¹(W)` in the
tangent space of `m`, and to the empty manifold when `m` lies in the boundary. Here `M` is a model
space of manifolds with boundary or corners, such as `ℝ^k × [-1, 1]^p`, so that its tangent spaces
are all the surrounding vector space.

See more: schommer-pries-invertible-tft p.24
Convention: M is a closed convex region of a vector space V, such as the disc or cube D^p × ℝ^k. There TM = M × V, so that the space of manifolds in the tangent spaces is M × ψ_d(V), and only the second component is given. -/
def scan (e : ScanningExponential I H) :
    C({W : ManifoldSpace F E d V // W.manifold.1 ⊆ interior (range I)} × H,
      ManifoldSpace F E d V) where
  toFun p := if hm : p.2 ∈ I.interior H then
    p.1.1.preimage (e.contDiff_view p.2) (e.bijective_fderiv_view hm) else .empty
  continuous_toFun := by
    refine ManifoldSpace.continuous_preimage e.isEmbeddingFamily_view
      (I.continuous.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)
        (fun p (hp : p.2 ∈ I.interior H) => ?_)
          fun p (hp : p.2 ∉ I.interior H) => ⟨?_, fun K hK => ?_⟩
    · have h : (fun v => e.view (I.symm (I p.2)) v) = e.view p.2 := by rw [I.left_inv]
      refine ⟨h ▸ e.contDiff_view p.2, h ▸ e.bijective_fderiv_view hp, (dif_pos hp).trans ?_⟩
      congr 1
      exact h.symm
    · rw [dif_neg hp]
      rfl
    · filter_upwards [e.eventually_disjoint hp hK] with q hq
      by_cases hm : q.2 ∈ I.interior H
      · rw [dif_pos hm]
        exact hq
      · rw [dif_neg hm]
        exact disjoint_bot_left

end

section Translation

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The scanning exponential `e(m, v) = m + v` of a vector space. -/
def ScanningExponential.translation : ScanningExponential 𝓘(ℝ, V) V where
  toFun z := z.proj + (show V from z.2)
  contMDiff_toFun := contMDiff_of_model (contDiff_fst.add contDiff_snd) fun _ => rfl
  toFun_zero m := add_zero m
  isSmoothEmbedding m _ := (isSmoothEmbedding_of_model (I := 𝓘(ℝ, V)) (f := fun v => m + v)
    (g := fun v => v - m) isOpen_univ (contDiff_const.add contDiff_id)
      (contDiff_id.sub contDiff_const).contDiffOn (fun _ => mem_univ _)
        (fun v => add_sub_cancel_left m v) fun v _ => add_sub_cancel m v).1
  isOpen_range m _ := (Homeomorph.addLeft m).isOpenMap.isOpen_range
  exists_isOpen U _ _ := ⟨∅, isOpen_empty, ModelWithCorners.Boundaryless.boundary_eq_empty.subset,
    empty_subset U, fun _ h => h.elim⟩

end Translation

end Published5
