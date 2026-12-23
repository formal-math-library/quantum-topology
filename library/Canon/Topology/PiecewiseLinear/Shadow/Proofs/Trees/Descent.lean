/-
Handlebodies in normed spaces of any dimension, seen in a subspace of finite dimension.
-/
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.Existence

/-!
# Descent to a space of finite dimension

A finite complex lies in the span of its vertices.  A combinatorial manifold is one there as well,
and its collapse onto a complex of dimension two is carried there by a linear retraction.

## Main results

* `HandleCalculus.Shadow.exists_descent`: the block decomposition in the span.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Geometry Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A combinatorial manifold with boundary in a subspace, from its image. -/
theorem isCombinatorialManifoldWithBoundary_of_imageOfInjOn {E' : Type*} [AddCommGroup E']
    [Module ℝ E'] [DecidableEq E'] {K : SimplicialComplex ℝ E'} {n : ℕ} (J : E' →ₗ[ℝ] E)
    (hJ : Function.Injective J) (hK : K.faces.Finite)
    (h : (K.imageOfInjOn J hJ.injOn).IsCombinatorialManifoldWithBoundary (n + 1)) :
    K.IsCombinatorialManifoldWithBoundary (n + 1) := by
  refine ⟨hK, fun v hv => ?_⟩
  have hv' : {J v} ∈ (K.imageOfInjOn J hJ.injOn).faces := ⟨{v}, hv, Finset.image_singleton J v⟩
  have hfin : (K.link {v}).faces.Finite := hK.subset fun t ht => ht.1
  let e₀ : PLEquiv (K.link {v}) (K.link {v}) :=
    { Equiv.refl _ with
      isPLMap_toFun := isPLMap_of_linear hfin LinearMap.id fun _ => rfl
      isPLMap_invFun := isPLMap_of_linear hfin LinearMap.id fun _ => rfl }
  obtain ⟨e⟩ := nonempty_plEquiv_imageOfInjOn (K.link {v}) J hJ e₀
  have hlink := h.2 (J v) hv'
  rw [link_imageOfInjOn K J hJ] at hlink
  rcases hlink with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩
  · exact Or.inl ⟨e.symm.trans e'⟩
  · exact Or.inr ⟨e.symm.trans e'⟩

/-- A handlebody with handles of index at most two, seen in a subspace of finite dimension, is
there a manifold that collapses onto a union of blocks. -/
theorem exists_descent (W : SimplicialComplex ℝ E) (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hne : W.space.Nonempty) {I : Set ℕ} (hI : ∀ i ∈ I, i ≤ 2)
    (h : HasHandleDecomposition W 4 I) :
    ∃ (F : Submodule ℝ E) (_ : FiniteDimensional ℝ F) (P N : Set F),
      F.subtype '' P = W.space ∧ IsCompactPolyhedron P ∧
        Nonempty (BlockDecomposition P N) ∧ PolyhedronCollapses P N := by
  classical
  have hWf := hW.1
  have hVfin : W.vertices.Finite := by
    rw [SimplicialComplex.vertices_eq]
    exact hWf.biUnion fun s _ => s.finite_toSet
  let F : Submodule ℝ E := Submodule.span ℝ W.vertices
  have hFd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ hVfin
  have hWF : W.space ⊆ (F : Set E) := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    refine convexHull_min (fun v hv => Submodule.subset_span ?_) F.convex hxs
    exact W.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[ℝ] F, π ∘ₗ F.subtype = LinearMap.id :=
    F.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype F)
  have hπx : ∀ x ∈ (F : Set E), ((π x : F) : E) = x := fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hπ ⟨x, hx⟩)
  have hπi : InjOn π (F : Set E) := fun x hx y hy e => by rw [← hπx x hx, ← hπx y hy, e]
  -- the complexes in the subspace
  obtain ⟨img, himg, -⟩ := exists_imageComplex W π (hπi.mono hWF) fun s _ =>
    ⟨π.toAffineMap, fun x _ => rfl⟩
  obtain ⟨hWfaces, hWspace⟩ := himg W subset_rfl
  have hW₀fin : (img W).faces.Finite := hWfaces ▸ hWf.image _
  have hback : (img W).imageOfInjOn F.subtype (Submodule.injective_subtype F).injOn = W := by
    refine SimplicialComplex.ext ?_
    change (fun s : Finset F => s.image F.subtype) '' (img W).faces = W.faces
    rw [hWfaces, image_image]
    refine Eq.trans (image_congr fun s hs => ?_) (image_id _)
    rw [Finset.image_image]
    refine Eq.trans (Finset.image_congr fun v hv => ?_) Finset.image_id
    exact hπx v (hWF (W.convexHull_subset_space hs (subset_convexHull ℝ _ hv)))
  have hW₀ : (img W).IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_imageOfInjOn (n := 3) F.subtype
      (Submodule.injective_subtype F) hW₀fin (hback.symm ▸ hW)
  obtain ⟨S, L, hS, hSW, hL3, hcol⟩ :=
    exists_reflTransGen_collapse_of_hasHandleDecomposition h hI
  obtain ⟨imgS, himgS, hcolS⟩ := exists_imageComplex S π (hπi.mono (hSW ▸ hWF)) fun s _ =>
    ⟨π.toAffineMap, fun x _ => rfl⟩
  obtain ⟨hSfaces, hSspace⟩ := himgS S subset_rfl
  obtain ⟨hLfaces, -⟩ := himgS L (faces_subset_of_reflTransGen hcol)
  have hL₀ : ∀ s ∈ (imgS L).faces, s.card ≤ 3 := by
    rw [hLfaces]
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.card_image_le.trans (hL3 s hs)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, -⟩ := mem_space_iff.1 (hSW.symm ▸ hx : x ∈ S.space)
  obtain ⟨T, V, c, hT, hTS, hc, hV, hne', hcolN⟩ :=
    exists_collapse_dualCells (hSfaces ▸ hS.image _) (hcolS S L subset_rfl hcol) hL₀
  have hSW₀ : (imgS S).space = (img W).space := by rw [hSspace, hWspace, hSW]
  rw [hSW₀] at hcolN
  refine ⟨F, hFd, (img W).space, _, ?_, ⟨img W, hW₀fin, rfl⟩,
    exists_blockDecomposition_of_triangulation hW₀ hT (hTS.trans hSW₀) hc hV
      (hne' (nonempty_faces_of_reflTransGen (hcolS S L subset_rfl hcol) ?_)), hcolN⟩
  · rw [hWspace, image_image]
    exact Eq.trans (image_congr fun y hy => hπx y (hWF hy)) (image_id _)
  · rw [hSfaces]
    exact ⟨_, s, hs, rfl⟩

end HandleCalculus.Shadow
