/-
The boundary of a combinatorial manifold, as a polyhedron.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks

/-!
# The boundary of a combinatorial manifold

The boundary points of a combinatorial manifold are the points of its free facets.

## Main results

* `HandleCalculus.plBoundary_eq_space_boundary`: the boundary of a combinatorial manifold.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ}

/-- The boundary points of a combinatorial manifold are those of its free facets. -/
theorem plBoundary_eq_space_boundary {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) :
    plBoundary (m + 1) K.space = (K.boundary (m + 1)).space := by
  have hM := isPLManifoldSet_space hK
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
    obtain ⟨U, f, hf, hxU⟩ := hM x hx.1
    obtain ⟨t, ht, hst, htc, w, hw, hwt, huniq⟩ :=
      (mem_plBoundary_iff_exists_face hK.1 hf hs hxs hxU).1 hx
    refine mem_space_iff.2 ⟨s, ⟨hs, t, ht, hst, htc, insert w t,
      ⟨hwt, Finset.subset_insert w t, by rw [Finset.card_insert_of_notMem hw, htc]⟩,
      fun y ⟨hy, hty, hyc⟩ ↦ ?_⟩, openFace_subset_convexHull s hxs⟩
    obtain ⟨v, hv, hvt⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show t.card < y.card by omega)
    have he : insert v t = y := Finset.eq_of_subset_of_card_le (Finset.insert_subset hv hty)
      (by rw [Finset.card_insert_of_notMem hvt]; omega)
    rw [← he, huniq v hvt (by rw [he]; exact hy)]
  · intro hx
    obtain ⟨s, ⟨hs, t, ht, hst, htc, w, ⟨hw, htw, hwc⟩, huniq⟩, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨r, hrs, hrne, hxr⟩ := exists_mem_openFace hxs
    obtain ⟨U, f, hf, hxU⟩ := hM x (K.convexHull_subset_space hs hxs)
    obtain ⟨a, haw, hat⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show t.card < w.card by omega)
    have he : insert a t = w := Finset.eq_of_subset_of_card_le (Finset.insert_subset haw htw)
      (by rw [Finset.card_insert_of_notMem hat]; omega)
    refine (mem_plBoundary_iff_exists_face hK.1 hf (K.down_closed hs hrs hrne) hxr hxU).2
      ⟨t, ht, hrs.trans hst, htc, a, hat, by rw [he]; exact hw, fun v hv hvK ↦ ?_⟩
    have hvw := huniq (insert v t) ⟨hvK, Finset.subset_insert v t,
      by rw [Finset.card_insert_of_notMem hv, htc]⟩
    have hva : v ∈ insert a t := he.symm ▸ hvw ▸ Finset.mem_insert_self v t
    exact (Finset.mem_insert.1 hva).resolve_right hv

end HandleCalculus
