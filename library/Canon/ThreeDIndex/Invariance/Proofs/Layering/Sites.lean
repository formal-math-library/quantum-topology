/-
Triangulated cones of sites as triangulated polygons.
-/
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells
import Canon.Lemmas.SpineCalculus.Filling.ConeTriangulation
import Canon.ThreeDIndex.Subordinate

/-!
# Triangulated cones of sites

The Klein points of some sites span the polygon below the cone of their vectors.  So a
triangulation of the cone, with one side of a lift over each of its triangles, is a triangulation
of the polygon.

## Main results

* `SpineCalculus.inCone_iff`: the cone as sums with coefficients.
* `SpineCalculus.isPolygonTriangulation_of_isConeTriangulation`: the triangulated polygon.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.Filling
open Finsupp (linearCombination)
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

/-- The cone over a finite set consists of the sums with non-negative coefficients. -/
theorem inCone_iff {ι V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V} {A : Finset ι}
    {z : V} : InCone w A z ↔ ∃ c : ι → ℝ, (∀ a ∈ A, 0 ≤ c a) ∧ ∑ a ∈ A, c a • w a = z := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, fun a _ => hc.nonneg a, (Finsupp.linearCombination_apply_of_mem_supported ℝ
      ((Finsupp.mem_supported ℝ c).2 (Finset.coe_subset.2 hc.support_subset))).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Finsupp.onFinset A (fun a => if a ∈ A then c a else 0) fun a ha => by_contra fun h =>
      ha (if_neg h), ⟨fun a => ?_, Finsupp.support_onFinset_subset⟩, ?_⟩
    · show 0 ≤ if a ∈ A then c a else 0
      split_ifs with h
      exacts [hc a h, le_rfl]
    · rw [Finsupp.linearCombination_apply, Finsupp.onFinset_sum _ fun a => zero_smul ℝ (w a)]
      exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {k : ℕ} {g : Fin k → SL(2, ℂ)} {hS : S.Γ ≤ orientationPreserving} {m l : Fin k → S.Γ} {a b : Fin k → ℂ}

/-- **A triangulated cone of sites gives a triangulated polygon.** -/
theorem isPolygonTriangulation_of_isConeTriangulation (h : S.IsCuspCoordinates m l g a b)
    {F : Finset (CuspSite hS g)} (h3 : 3 ≤ F.card) {St : Finset (Finset (CuspSite hS g))}
    (hSt : IsConeTriangulation (fun x : CuspSite hS g => x.vec) F St)
    (hcard : ∀ t ∈ St, t.card = 3) {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {X : Set (T.Lift S × Fin 4)} {tri : T.Lift S × Fin 4 → Finset (CuspSite hS g)}
    (hX : BijOn tri X (St : Set (Finset (CuspSite hS g))))
    (hv : ∀ s ∈ X, sideVertices v s = cuspPoint hS g '' (tri s : Set (CuspSite hS g))) :
    IsPolygonTriangulation v (cuspPoint hS g '' (F : Set (CuspSite hS g))) X := by
  have hinj := cuspPoint_injective (hΓ := hS) h
  -- a point of the hull of some sites is under a point of their cone, and back
  have hto : ∀ {A : Finset (CuspSite hS g)} {u : Fin 3 → ℝ},
      u ∈ convexHull ℝ (kleinPoint '' (cuspPoint hS g '' (A : Set (CuspSite hS g)))) →
        InCone (fun x : CuspSite hS g => x.vec) A (ofKlein u) := fun hu =>
    inCone_iff.2 (exists_combination_of_mem_convexHull _ hu)
  have hfrom : ∀ {A : Finset (CuspSite hS g)} {u : Fin 3 → ℝ},
      InCone (fun x : CuspSite hS g => x.vec) A (ofKlein u) →
        u ∈ convexHull ℝ (kleinPoint '' (cuspPoint hS g '' (A : Set (CuspSite hS g)))) := by
    intro A u hu
    obtain ⟨c, hc, hcu⟩ := inCone_iff.1 hu
    have h0 : ofKlein u ≠ 0 := fun e => by
      have := height_ofKlein u
      rw [e, map_zero] at this
      exact zero_ne_one this
    have := klein_combination_mem_convexHull A c hc (hcu ▸ h0)
    rwa [hcu, klein_ofKlein] at this
  refine ⟨by rwa [ncard_image_of_injective _ hinj, ncard_coe_finset], ?_, ?_, ?_, ?_⟩
  · intro s hs t ht e
    rw [hv s hs, hv t ht] at e
    exact hX.injOn hs ht (Finset.coe_injective (hinj.image_injective e))
  · intro s hs
    rw [hv s hs, ncard_image_of_injective _ hinj, ncard_coe_finset]
    exact ⟨image_mono (Finset.coe_subset.2 (hSt.subset _ (hX.mapsTo hs))), hcard _ (hX.mapsTo hs)⟩
  · refine subset_antisymm (iUnion₂_subset fun s hs => ?_) fun u hu => ?_
    · rw [hv s hs]
      exact convexHull_mono (image_mono (image_mono
        (Finset.coe_subset.2 (hSt.subset _ (hX.mapsTo hs)))))
    obtain ⟨t, ht, htu⟩ := hSt.cover _ (hto hu)
    obtain ⟨s, hs, rfl⟩ := hX.surjOn ht
    exact mem_biUnion (x := s) hs (by rw [hv s hs]; exact hfrom htu)
  · intro s hs t ht u ⟨hus, hut⟩
    rw [hv s hs] at hus ⊢
    rw [hv t ht] at hut ⊢
    obtain ⟨c, hc, hcu⟩ := hto hus
    obtain ⟨c', hc', hcu'⟩ := hto hut
    obtain rfl := hSt.unique _ (hX.mapsTo hs) _ (hX.mapsTo ht) c c' hc hc' (hcu.trans hcu'.symm)
    rw [← image_inter hinj, ← Finset.coe_inter]
    exact hfrom ⟨c, ⟨hc.nonneg, Finset.subset_inter hc.support_subset hc'.support_subset⟩, hcu⟩

end SpineCalculus

end
