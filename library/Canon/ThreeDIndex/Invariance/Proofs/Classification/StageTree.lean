/-
The first and the last triangulation of a 2-cell in a layout are trees.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.LaidOut
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Shape
import Canon.ThreeDIndex.Invariance.Proofs.Regular.PolygonTree

/-!
# The trees of a 2-cell

The sites of a 2-cell are the vertices of a convex polygon.  In one cyclic order of them the
triangulations cut out by the cells below and above are the triangles of two binary trees.

## Main results

* `SpineCalculus.PolygonFlips.PolygonTree.tris_congr`
* `SpineCalculus.IsChoiceLayout.exists_stageTrees`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace PolygonFlips.PolygonTree

variable {ι : Type*} [DecidableEq ι]

/-- The triangles of a tree depend only on the numbers of its vertices. -/
theorem tris_congr {e e' : ℕ → ι} {t : PolygonTree} {a : ℕ}
    (h : ∀ i, a ≤ i → i ≤ a + t.leaves → e i = e' i) : t.tris e a = t.tris e' a := by
  induction t generalizing a with
  | side => rfl
  | join l r ihl ihr =>
    simp only [leaves] at h
    rw [tris, tris, ihl fun i h1 h2 => h i h1 (by omega),
      ihr fun i h1 h2 => h i (by omega) (by omega), h a le_rfl (by omega),
      h (a + l.leaves) (by omega) (by omega),
      h (a + l.leaves + r.leaves) (by omega) (by omega)]

end PolygonFlips.PolygonTree

-- equality of points is decided as in the files on regular triangulations
attribute [local instance 2000] decEqPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {hS : S.IsOriented} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R : Space → Finset (Fin 4 → CuspSite hS g)} {L : Filling.Layout (CuspSite hS g)}

/-- **The first and the last triangulation of a 2-cell are the triangles of trees on one cyclic
order of its sites.** -/
theorem IsChoiceLayout.exists_stageTrees (hR : IsQuadrupleChoice h hk R)
    (hL : IsChoiceLayout h hk R L) {F : Finset (CuspSite hS g)}
    (hF : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F) :
    ∃ (e : ℕ → CuspSite hS g) (n : ℕ) (t u : PolygonTree), Set.InjOn e (Set.Iic n) ∧
      (Finset.range (n + 1)).image e = F ∧ t.leaves = n ∧ u.leaves = n ∧
      t.tris e 0 = L.stage F 0 ∧ u.tris e 0 = L.stage F (L.len F) := by
  set C := cuspSites (hΓ := hS) hk h
  obtain ⟨A, B, hA, hB, hne, hAB⟩ :
      ∃ A B, L.below F = A ∧ L.above F = B ∧ A ≠ B ∧ A ∩ B = F := by
    obtain ⟨-, -, hne, hAB⟩ := hL.isLayout.cells F hF
    exact ⟨_, _, rfl, rfl, hne, hAB⟩
  have hAcell : Filling.IsCellSet C A := hA ▸ (hL.isLayout.cells F hF).1
  have hBcell : Filling.IsCellSet C B := hB ▸ (hL.isLayout.cells F hF).2.1
  obtain ⟨-, -, -, -, -, -, h3⟩ := id hF
  obtain ⟨ω, hω, e₀⟩ := exists_face_heights h hk hAcell hBcell (hR.1 _ hAcell.centre_spec.1)
  obtain ⟨ω', hω', e₁⟩ := exists_face_heights h hk hBcell hAcell (hR.1 _ hBcell.centre_spec.1)
  rw [Finset.inter_comm, hAB] at hω' e₁
  rw [hAB] at hω e₀
  have hfin : Module.finrank ℝ (Submodule.span ℝ
      ((fun v : CuspSite hS g => v.vec) '' F)) = 3 := by
    have := (Filling.span_inter_eq_ker (quad_site_cuspSites h hk) hAcell hBcell hne
      (hAB.symm ▸ h3)).2
    rwa [hAB] at this
  have hconv := isConvexPosition_image_sitePoint h F
  have hbase : ∀ G, Regular.IsBasisIn (F.image sitePoint) G → G.card = 3 :=
    fun G hG => card_of_isBasisIn_image_sitePoint h hfin hG
  obtain ⟨p, hp⟩ := Regular.exists_isCyclicEnum hconv hbase
  have hcard : (F.image sitePoint).card = F.card :=
    Finset.card_image_of_injective _ (sitePoint_injective h)
  rw [hcard] at hp
  obtain ⟨hinj, t, ht, htris⟩ := hp.exists_polygonTree hconv hbase hω (by omega)
  obtain ⟨-, u, hu, hutris⟩ := hp.exists_polygonTree hconv hbase hω' (by omega)
  have hpre : ∀ i, ∃ v ∈ F, i < F.card → sitePoint v = p i := fun i => by
    by_cases hi : i < F.card
    · obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (hp.mem hi)
      exact ⟨v, hv, fun _ => hve⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < F.card by omega)
      exact ⟨v, hv, fun h => absurd h hi⟩
  choose e heF he using hpre
  have key : ∀ (w : PolygonTree) ω, w.leaves = F.card - 1 →
      w.tris p 0 = Regular.simplices (F.image sitePoint) ω →
      w.tris e 0 = Regular.IsConeOver.coneSimplices F sitePoint ω := fun w ω hw hwω => by
    have e2 : w.tris p 0 = (w.tris e 0).image (Finset.image sitePoint) := by
      rw [← PolygonTree.tris_comp]
      exact PolygonTree.tris_congr fun i _ hi => (he i (by omega)).symm
    rw [Regular.IsConeOver.coneSimplices, ← hwω, e2, Finset.image_image]
    conv_lhs => rw [← Finset.image_id (s := w.tris e 0)]
    refine Finset.image_congr fun s hs => ?_
    have hsF : s ⊆ F := (PolygonTree.subset_image_of_mem_tris hs).trans
      (Finset.image_subset_iff.2 fun i _ => heF i)
    ext v
    simp only [id_eq, Function.comp_apply, Regular.IsConeOver.indices, Finset.mem_filter]
    refine ⟨fun hv => ⟨hsF hv, Finset.mem_image_of_mem _ hv⟩, fun ⟨_, hv⟩ => ?_⟩
    obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hv
    exact sitePoint_injective h hue ▸ hu
  have heinj : Set.InjOn e (Set.Iic (F.card - 1)) := fun i hi j hj hij => by
    simp only [Set.mem_Iic] at hi hj
    refine hinj hi hj ?_
    rw [← he i (by omega), ← he j (by omega), hij]
  refine ⟨e, F.card - 1, t, u, heinj, ?_, ht, hu, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => heF i) ?_
    rw [Finset.card_image_of_injOn (heinj.mono fun i hi => ?_), Finset.card_range]
    · omega
    · simp only [Finset.coe_range, Set.mem_Iio, Set.mem_Iic] at hi ⊢
      omega
  · rw [key t ω ht htris, e₀, hL.isLayout.stage_zero F hF, hA, hL.tri_eq A hAcell]
    rfl
  · rw [key u ω' hu hutris, e₁, hL.isLayout.stage_len F hF, hB, hL.tri_eq B hBcell]
    rfl

end SpineCalculus

end
