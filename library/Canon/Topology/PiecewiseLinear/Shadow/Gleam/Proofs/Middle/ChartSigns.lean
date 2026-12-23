/-
Positive cubes from the signs of bijections.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.BlockSigns
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Canon.Lemmas.Topology.PiecewiseLinear.GleamReverse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.PreservedBy
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces

/-!
# Positive charts of the whole cube

A bijection of the cube of sign `1` for the orientation of `ℝ⁴` is a positive cube.  So a chart of
the whole cube is positive, perhaps after turning over the last coordinate, and stays positive
under bijections that keep the orientations.

## Main results

* `HandleCalculus.isPositiveCube_of_hasSign`, `HandleCalculus.exists_positive_cube`,
  `HandleCalculus.isPositiveCube_comp`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (isCompactPolyhedron_image)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  [FiniteDimensional ℝ F] {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F}
  {ω : W.Orientation 4} {ω' : W'.Orientation 4} {P : SimplicialComplex ℝ (Fin 4 → ℝ)}
  {g : (Fin 4 → ℝ) → E}

/-- A bijection of the cube of sign one is a positive cube. -/
theorem isPositiveCube_of_hasSign (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hP : P.IsCombinatorialManifoldWithBoundary 4) (hPs : P.space = Icc (-1 : Fin 4 → ℝ) 1)
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hgW : g '' Icc (-1) 1 ⊆ W.space)
    (hs : HasSign (euclideanOrientation P) ω g P.space 1) : ω.IsPositiveCube g := by
  refine ⟨hg, (exists_cover_iff hW.1 _).2 ?_, fun p c hp haff hc ↦ ?_⟩
  · rw [simplexUnion_eq_space_of_manifold hW]
    exact hgW
  by_cases hind : AffineIndependent ℝ p
  swap
  · rw [show standardVolume p = 0 from by_contra fun hne ↦
      hind (LineField.affineIndependent_of_standardVolume_ne_zero hne), zero_mul]
  have hball : convexHull ℝ (range p) ⊆ P.space :=
    hPs.symm ▸ convexHull_min (range_subset_iff.2 hp) (convex_Icc _ _)
  obtain ⟨t, ht, htc, M, r, hM0, hM1, hMdet, hr, hri, hrt⟩ := exists_common_simplex hP.1
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hP hs) hind
    (hball.trans fun y hy ↦ by
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
      exact mem_biUnion ht hyt)
  obtain ⟨d, hd⟩ := exists_hasSignedVolume (euclideanOrientation P) ht htc hrt
  obtain ⟨hgr, hrp, hraff⟩ := affineOn_combination hM0 hM1 hr haff
  have hsgn := hs r d (M.det * c) (hrp.trans hball) hraff hd
    (hasSignedVolume_combination hc hM0 hM1 hgr)
  obtain ⟨k, hk, rfl⟩ := exists_pos_rowsDet hd
  rw [rowsDet_combination p r M hM1 hr] at hsgn
  refine nonneg_of_mul_nonneg_right (a := k * M.det ^ 2) ?_
    (mul_pos hk (sq_pos_of_ne_zero hMdet))
  calc (0 : ℝ) ≤ 1 * (k * (M.det * rowsDet p) * (M.det * c)) := hsgn
    _ = k * M.det ^ 2 * (rowsDet p * c) := by ring

/-- The cube is the space of a manifold. -/
theorem exists_manifold_cube : ∃ P : SimplicialComplex ℝ (Fin 4 → ℝ),
    P.IsCombinatorialManifoldWithBoundary 4 ∧ P.space = Icc (-1 : Fin 4 → ℝ) 1 := by
  obtain ⟨P, hP, hPs⟩ := exists_manifold_plBall 3
  refine ⟨P, hP, hPs.trans (Set.ext fun x ↦ ?_)⟩
  exact ⟨fun h ↦ ⟨fun i ↦ (abs_le.1 (h i)).1, fun i ↦ (abs_le.1 (h i)).2⟩,
    fun h i ↦ abs_le.2 ⟨h.1 i, h.2 i⟩⟩

/-- A chart of the whole cube is positive, perhaps with the last coordinate turned over. -/
theorem exists_positive_cube (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hgW : g '' Icc (-1) 1 ⊆ W.space) :
    ω.IsPositiveCube g ∨ ω.IsPositiveCube (g ∘ negLastCoord) := by
  obtain ⟨P, hP, hPs⟩ := exists_manifold_cube
  have hgP : IsPiecewiseAffineOn g P.space :=
    hPs ▸ Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg
  obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image (f := g) ⟨P, hP.1, rfl⟩ hgP
  have hconn : IsConnected P.space :=
    hPs ▸ (convex_Icc _ _).isConnected ⟨0, by simp, by simp⟩
  obtain ⟨ε, hε, hsign, -⟩ := exists_hasSign (m := 3) hP.1 hW.1
    (fun _ hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hP hs)
    (fun _ hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hW hs) (euclideanOrientation P) ω
    hP hconn subset_rfl hQ (hQs.symm ▸ (hPs ▸ hgW)) (g := g)
    ⟨hgP, hQs.symm ▸ (hPs ▸ hg.1).bijOn_image⟩
  rcases hε with rfl | rfl
  · exact .inl (isPositiveCube_of_hasSign hW hP hPs hg hgW hsign)
  · refine .inr ?_
    have hneg : HasSign (euclideanOrientation P) ω.reverse g P.space 1 :=
      fun p c c' hp haff hc hc' ↦ by
        have := hsign p c (-c') hp haff hc ((hasSignedVolume_reverse (ω := ω)).1 hc')
        linarith
    have hrr : ω.reverse.reverse = ω := by
      ext f
      exact neg_neg (ω.toFun f)
    exact hrr ▸ (isPositiveCube_of_hasSign (ω := ω.reverse) hW hP hPs hg hgW hneg).negLastCoord

/-- Bijections that keep the orientations keep positive cubes positive. -/
theorem isPositiveCube_comp (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (hg : ω.IsPositiveCube g)
    (hgW : g '' Icc (-1) 1 ⊆ W.space) {H : E → F} {S' : Set F} (hS' : S' ⊆ W'.space)
    (hH : IsPiecewiseAffineBijOn H (g '' Icc (-1) 1) S')
    (hs : HasSign ω ω' H (g '' Icc (-1) 1) 1) :
    IsPLEmbeddingOn (Icc (-1) 1) (H ∘ g) ∧ ω'.IsPositiveCube (H ∘ g) := by
  obtain ⟨P, hP, hPs⟩ := exists_manifold_cube
  have hgp : IsPiecewiseAffineOn g P.space :=
    hPs ▸ Shadow.isPiecewiseAffineOn_of_isPLEmbeddingOn hg.1
  obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image (f := g) ⟨P, hP.1, rfl⟩ hgp
  rw [hPs] at hQs
  have hgb : IsPiecewiseAffineBijOn g P.space Q.space :=
    ⟨hgp, by rw [hQs, hPs]; exact hg.1.1.bijOn_image⟩
  have hconn : IsConnected P.space :=
    hPs ▸ (convex_Icc _ _).isConnected ⟨0, by simp, by simp⟩
  obtain ⟨ε, hε, hsign, p, c, c', hpP, haff, hc, hc', hpos⟩ := exists_hasSign (m := 3) hP.1 hW.1
    (fun _ hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hP hs)
    (fun _ hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hW hs) (euclideanOrientation P) ω
    hP hconn subset_rfl hQ (hQs ▸ hgW) hgb
  obtain rfl : ε = 1 := hε.resolve_right fun e ↦ by
    have h1 := hg.2.2 p c' (fun i ↦ hPs ▸ hpP (subset_convexHull ℝ _ (mem_range_self i))) haff hc'
    obtain ⟨k, hk, rfl⟩ := exists_pos_rowsDet hc
    rw [e] at hpos
    have : 0 ≤ k * (rowsDet p * c') := mul_nonneg hk.le h1
    linarith
  have hHg : IsPLEmbeddingOn (Icc (-1) 1) (H ∘ g) :=
    (GluingSpines.isPLEmbeddingOn_of_injOn (hQs ▸ ⟨Q, hQ, rfl⟩) hH.isPiecewiseAffineOn
      hH.bijOn.injOn).comp hg.1 (mapsTo_image g _)
  have hcomp := hsign.comp_bijOn hP.1 hW.1
    (fun _ hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hP hs)
    (fun _ hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hW hs) hP.1 hQ subset_rfl
    (hQs ▸ hgW) hgb (hQs ▸ hH.isPiecewiseAffineOn) (hQs ▸ hs)
  refine ⟨hHg, isPositiveCube_of_hasSign hW' hP hPs hHg ?_ (by simpa using hcomp)⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hS' (hH.bijOn.mapsTo (mem_image_of_mem g hq))

end HandleCalculus

end
