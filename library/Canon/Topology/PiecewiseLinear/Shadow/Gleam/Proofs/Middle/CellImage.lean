/-
Dual cells in a subpolyhedron under an isomorphism.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.BlockTransfer

/-!
# Dual cells under an isomorphism of full subcomplexes

An isomorphism of full subcomplexes that respects the centres carries the trace of the dual cell
of a face onto that of the image face; so a bijection that extends it and carries the cell onto
the cell keeps the subpolyhedra apart there.

## Main results

* `HandleCalculus.exists_preimage_dualCell`: points of the trace of the image cell.
* `HandleCalculus.mem_iff_of_image_dualCell`: the bijection keeps the subpolyhedra apart.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso chainSet_subset_space)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F} {c : Finset E → E} {c' : Finset F → F}
  {X : Set E} {X' : Set F} {f : E → F}
  (hc : IsCentreMap T c) (hc' : IsCentreMap T' c') (hfull : fullSet T X = X)
  (hfull' : fullSet T' X' = X') (hiso : IsVertexIso f (restrict T X) (restrict T' X'))
  (haff : ∀ s ∈ (restrict T X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
  (hcc : ∀ s ∈ (restrict T X).faces, c' (s.image f) = f (c s))
include hc hc' hfull hfull' hiso haff hcc

/-- A point of the subpolyhedron in the dual cell of an image face is the image of one in the
dual cell of the face. -/
theorem exists_preimage_dualCell {s : Finset E} (hs : (s : Set E) ⊆ (restrict T X).vertices)
    {z : F} (hzX : z ∈ X') (hz : z ∈ dualCell T' c' (s.image f)) :
    ∃ x ∈ X ∩ dualCell T c s, f x = z := by
  classical
  have hz' : z ∈ chainSet T' c' ({r | s.image f ⊆ r} ∩ {r | (r : Set F) ⊆ X'}) := by
    rw [← chainSet_inter hc']
    refine ⟨dualCell_eq_chainSet.subset hz, ?_⟩
    rw [chainSet_eq_biUnion (S := {r | (r : Set F) ⊆ X'}) hc'
      fun r hr q hq _ ↦ (Finset.coe_subset.2 hq).trans hr]
    exact hfull'.superset hzX
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc' hz'
  have hpre : ∀ r ∈ C, ∃ q ∈ (restrict T X).faces, q.image f = r := fun r hr ↦
    hiso.faces_eq.subset ⟨hC.1 r hr, (hCS hr).2⟩
  choose! q hq hqr using hpre
  have hchain : IsFaceChain T (C.image q) := by
    refine ⟨?_, ?_⟩ <;> simp only [Finset.forall_mem_image]
    · exact fun r hr ↦ (hq r hr).1
    · exact fun r hr r' hr' ↦ (hC.2 r hr r' hr').imp
        (fun h ↦ (hiso.image_subset_iff (hq r hr) (hq r' hr')).1 (by rwa [hqr r hr, hqr r' hr']))
        fun h ↦ (hiso.image_subset_iff (hq r' hr') (hq r hr)).1 (by rwa [hqr r hr, hqr r' hr'])
  have hne : C.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero)
  obtain ⟨t, ht, hle⟩ := hchain.exists_top (hne.image q)
  obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨g, hg⟩ := haff (q r₀) (hq r₀ hr₀)
  have hsub : ∀ r ∈ C, c (q r) ∈ convexHull ℝ (q r₀ : Set E) := fun r hr ↦
    convexHull_mono (Finset.coe_subset.2 (hle _ (Finset.mem_image_of_mem q hr)))
      (openFace_subset_convexHull _ (hc _ (hq r hr).1))
  have hsr : ∀ r ∈ C, s ⊆ q r := fun r hr v hv ↦ by
    have h : f v ∈ (q r).image f := (hqr r hr).symm ▸ (hCS hr).1 (Finset.mem_image_of_mem f hv)
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h
    have hwv' : w = v := hiso.injOn ((restrict T X).down_closed (hq r hr)
      (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)) (hs hv) hwv
    exact hwv' ▸ hw
  refine ⟨∑ r ∈ C, l r • c (q r), ⟨?_, ?_⟩, ?_⟩
  · rw [← hfull]
    exact mem_iUnion₂.2 ⟨q r₀, ⟨(hq r₀ hr₀).1, (hq r₀ hr₀).2⟩,
      (convex_convexHull ℝ _).sum_mem (fun r _ ↦ hl r) hl1 hsub⟩
  · rw [dualCell_eq_chainSet]
    exact sum_smul_mem_chainSet hchain hsr (fun r _ ↦ hl r) hl1
  · rw [map_sum_smul_of_affineOn hg (fun r _ ↦ hl r) hl1 hsub]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [← hcc _ (hq r hr), hqr r hr]

/-- A bijection that extends the isomorphism and carries a dual cell onto the image cell keeps
the subpolyhedra apart on the cell. -/
theorem mem_iff_of_image_dualCell {s : Finset E} (hs : (s : Set E) ⊆ (restrict T X).vertices)
    (hfX : MapsTo f X X') {H : E → F} (hH : H '' dualCell T c s = dualCell T' c' (s.image f))
    (hinj : InjOn H (dualCell T c s)) (hHf : EqOn H f (X ∩ dualCell T c s)) {x : E}
    (hx : x ∈ dualCell T c s) : H x ∈ X' ↔ x ∈ X := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hHf ⟨h, hx⟩]; exact hfX h⟩
  obtain ⟨y, hy, hyx⟩ := exists_preimage_dualCell hc hc' hfull hfull' hiso haff hcc hs h
    (hH.subset (mem_image_of_mem H hx))
  rw [← hHf hy] at hyx
  exact hinj hy.2 hx hyx ▸ hy.1

end HandleCalculus
