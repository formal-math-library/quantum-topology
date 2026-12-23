/-
Block decompositions over signed complexes.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.Existence
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.Houses

/-!
# Blocks over a signed complex

A four-manifold which collapses onto a complex of dimension at most two collapses onto a signed
complex, obtained from the first by a house on every maximal face, and hence onto cells dual to
the vertices of a signed complex.

* `HandleCalculus.Shadow.exists_signed_blockDecomposition`: the blocks.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus.Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The barycentres are centres. -/
theorem exists_centreMap (K : SimplicialComplex ℝ E) : ∃ c, IsCentreMap K c :=
  ⟨fun s => ∑ v ∈ s, (s.card : ℝ)⁻¹ • v, fun s hs => ⟨fun _ => (s.card : ℝ)⁻¹,
    fun _ _ => inv_pos.2 (by exact_mod_cast (K.nonempty_of_mem_faces hs).card_pos),
    by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀
      (by exact_mod_cast (K.nonempty_of_mem_faces hs).card_pos.ne')], rfl⟩⟩

/-- A combinatorial four-manifold with boundary which collapses onto a complex of dimension at most
two collapses onto the cells dual to the vertices of a signed complex. -/
theorem exists_signed_blockDecomposition {W : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {X : SimplicialComplex ℝ E}
    (hX : X.faces.Finite) (hne : X.space.Nonempty) (hX3 : ∀ s ∈ X.faces, s.card ≤ 3)
    (hWX : PolyhedronCollapses W.space X.space) :
    ∃ (N : Set E) (B : BlockDecomposition W.space N) (K : SimplicialComplex ℝ E),
      IsSignedCore K ∧ (∀ s, s ∈ K.faces ↔ s ∈ B.simplices) ∧
        PolyhedronCollapses W.space N := by
  classical
  have hmanifold : ∀ T : SimplicialComplex ℝ E, T.faces.Finite → T.space = W.space →
      T.IsCombinatorialManifoldWithBoundary 4 := fun T hT hTW =>
    isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hW hT (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
        hTW ▸ bijOn_id _⟩
  obtain ⟨S, L, hS, hSW, hLX, hcol⟩ := id hWX
  obtain ⟨T, TV, V, hT, hTS, hcolT, hsp, hV, -⟩ := exists_full_collapse hS hcol
  have hTW : T.space = W.space := hTS.trans hSW
  have hcard : ∀ s ∈ TV.faces, s.card ≤ 3 := fun s hs =>
    card_le_of_cover hX hX3 (TV.indep hs) fun x hx => by
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 ((hsp.trans hLX) ▸ TV.convexHull_subset_space hs hx)
      exact mem_iUnion₂.2 ⟨t, ht, hxt⟩
  obtain ⟨c, hc⟩ := exists_centreMap T
  choose! F hF using fun t (ht : Maximal (· ∈ TV.faces) t) =>
    exists_flag_four (hmanifold T hT hTW) ((hV t).1 ht.prop).1 (hcard t ht.prop)
  have hdata : IsConeData T TV c V F := ⟨hT, hc, hV, hcard, hF⟩
  obtain ⟨L', hL', hcore, hcolL⟩ := hdata.exists_houses
  have hWL : PolyhedronCollapses W.space L'.space := hTW ▸
    polyhedronCollapses_trans (hdata.polyhedronCollapses_flagCones hcolT) hcolL
  obtain ⟨S₀, hS₀, hS₀sp, hext⟩ := exists_stable_collapse hWL T hT hTW
  obtain ⟨M, A, hM, hMsp, hA⟩ := exists_common_triangulation
    (fun b : Bool => if b then S₀ else L') fun b => by cases b <;> simpa
  have hMsp' : M.space = L'.space := by
    rw [hMsp]
    refine Subset.antisymm (iUnion_subset fun b => ?_)
      (subset_iUnion_of_subset false (by simp))
    cases b <;> simp [hS₀sp]
  have href : ∀ b : Bool, ∀ σ ∈ M.faces, ∃ u ∈ (if b then S₀ else L').faces,
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (u : Set E) := fun b σ hσ => by
    obtain ⟨-, -, h3, h4⟩ := hA b
    refine h3 σ (h4 σ hσ ?_)
    have hsub := M.convexHull_subset_space hσ
    rw [hMsp'] at hsub
    cases b
    · simpa using hsub
    · simpa [hS₀sp] using hsub
  have hcoreM : IsSignedCore M := hcore.subdivision hL' hM hMsp' fun σ hσ =>
    (href false σ hσ).imp fun u hu => ⟨hu.1, (subset_convexHull ℝ _).trans hu.2⟩
  obtain ⟨T', hT', hT'W, -, -, hcolM⟩ :=
    hext M hM hMsp' (fun σ hσ => href true σ hσ)
  obtain ⟨T₂, K, V₂, hT₂, hT₂T', hcolK, hKsp, hV₂, hKref⟩ := exists_full_collapse hT' hcolM
  have hcoreK : IsSignedCore K :=
    hcoreM.subdivision hM (hT₂.subset fun s hs => ((hV₂ s).1 hs).1) hKsp hKref
  obtain ⟨c₂, hc₂⟩ := exists_centreMap T₂
  have hT₂W : T₂.space = W.space := hT₂T'.trans hT'W
  obtain ⟨x, hx⟩ := hne
  have hKne : ∃ v ∈ V₂, ({v} : Finset E) ∈ T₂.faces := by
    obtain ⟨u, hu, -⟩ := mem_space_iff.1
      (hT'W.symm ▸ subset_of_polyhedronCollapses hWX hx : x ∈ T'.space)
    obtain ⟨r, hr⟩ := nonempty_faces_of_reflTransGen hcolM ⟨u, hu⟩
    obtain ⟨y, hy⟩ := M.nonempty_of_mem_faces hr
    obtain ⟨s, hs, -⟩ := mem_space_iff.1
      (hKsp.symm ▸ M.subset_space hr hy : y ∈ K.space)
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    exact ⟨v, ((hV₂ s).1 hs).2 hv, T₂.down_closed ((hV₂ s).1 hs).1
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩
  obtain ⟨B, hB⟩ := exists_blockDecomposition_dualCell (hmanifold T₂ hT₂ hT₂W) hc₂
    (fun r hr hrV => hcoreK.card_le r ((hV₂ r).2 ⟨hr, hrV⟩)) hKne
  have hcolN := polyhedronCollapses_dualCells hT₂ hcolK hV₂ hc₂
  revert B hB
  rw [hT₂W] at hcolN ⊢
  exact fun B hB => ⟨_, B, K, hcoreK, fun s => (hV₂ s).trans (hB s).symm, hcolN⟩

end HandleCalculus.Shadow
