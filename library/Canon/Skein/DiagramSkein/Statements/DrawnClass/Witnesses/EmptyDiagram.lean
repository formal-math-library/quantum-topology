/-
The link represented by the empty diagram.
-/
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.MixedLemmas.Skein.EndFlow
import Canon.Skein.MarkedLinkMonoid

/-!
# The link represented by the empty diagram

The empty diagram on a marked surface represents the empty link, and no other.

## Main results

* `MixedLemmas.Skein.isDrawnBy_iff_eq_empty`
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {o : Manifold.Orientation (𝓡∂ 2) F} {D : SurfaceDiagram B}

/-- **The empty diagram represents the empty link**, and no other link. -/
theorem isDrawnBy_iff_eq_empty [T2Space F] (hB : B.Finite) (hBb : B ⊆ (𝓡∂ 2).boundary F)
    (hD : D.carrier = ∅) (L : MarkedLink (𝓡∂ 2) B) :
    IsDrawnBy o L D ↔ L = MarkedLink.empty (𝓡∂ 2) B := by
  constructor
  · rintro ⟨φ, η, n, m, c, a, -, -, -, hL, -, -, -, -, hc, -⟩
    rw [hD, eq_comm, image_eq_empty, relCoreSet_comp, image_eq_empty] at hc
    refine Subtype.ext (hL.trans (eq_empty_of_forall_notMem ?_))
    have h : ∀ x, x ∉ relCoreSet c a := fun x hx => (hc ▸ hx : x ∈ (∅ : Set (F × ℝ)))
    rintro x (⟨i, -⟩ | hx)
    · exact h _ (Or.inl ⟨i, 0, rfl⟩)
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact h _ (Or.inr ⟨j, 0, le_rfl, zero_le_one, rfl⟩)
  · rintro rfl
    obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hB hBb
    obtain ⟨φ, hφ, -⟩ := hκ.exists_isForwardFlow one_pos
    have h : ∀ x, x ∉ relCoreSet
        (fun i p => fibrePush φ (fun _ => 0) ((Fin.elim0 i : ℝ × ℝ → F × ℝ) p))
        fun j p => fibrePush φ (fun _ => 0) ((Fin.elim0 j : ℝ × ℝ → F × ℝ) p) :=
      fun x hx => hx.elim (fun ⟨i, _⟩ => i.elim0) fun ⟨j, _⟩ => j.elim0
    refine ⟨φ, fun _ => 0, 0, 0, Fin.elim0, Fin.elim0, hφ, contMDiff_const, isMarkedLinkParam_empty,
      ?_, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0, ?_,
      fun x hx => (h x hx).elim⟩
    · rw [HalfPlaneBand.bandSystemSet_elim0_right, HalfPlaneBand.bandSet_elim0]
      rfl
    · rw [hD, eq_comm, image_eq_empty]
      exact eq_empty_of_forall_notMem h

end MixedLemmas.Skein
