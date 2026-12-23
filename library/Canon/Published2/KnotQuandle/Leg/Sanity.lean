/-
Tests for legs.
-/
import Canon.Published2.KnotQuandle.Leg
import Canon.Knot.Quandle

/-!
# Tests for legs

* The segment that leaves the axis of a product with the plane at right angles is a leg, and a path
  that returns to the axis is none.
* A leg ends outside the subspace, and no path that stands still is a leg.
* Homeomorphisms take legs to legs, and a leg may be continued outside the subspace.
* A path in the exterior of a knot that represents an element of Joyce's fundamental quandle becomes
  a leg of the knot when it is joined to the core by a radius of the tubular neighbourhood.
-/

namespace Published2.KnotQuandle.LegSanity

open unitInterval Set Published2.KnotQuandle

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S B : Set X} {γ : C(I, X)}

/-- The segment from `(0, e)` to `(1, e)` is a leg of the axis `z = 0` of `ℂ × E`. -/
theorem isLeg_segment {E : Type*} [TopologicalSpace E] (e : E) :
    IsLeg {x : ℂ × E | x.1 = 0} {((1 : ℂ), e)} ⟨fun t => (((t : ℝ) : ℂ), e), by fun_prop⟩ where
  source_mem := by simp
  notMem t ht h := ht (Subtype.ext (by simpa using h))
  target_mem := by simp

/-- The path `t ↦ (t (1 - 2 t), e)` meets the axis a second time, and is no leg. -/
theorem not_isLeg_return {E : Type*} [TopologicalSpace E] (e : E) (B : Set (ℂ × E)) :
    ¬ IsLeg {x : ℂ × E | x.1 = 0} B
      ⟨fun t => ((((t : ℝ) * (1 - 2 * t) : ℝ) : ℂ), e), by fun_prop⟩ := by
  intro h
  refine h.notMem ⟨1 / 2, by norm_num, by norm_num⟩ (by
    intro h0
    have := congrArg Subtype.val h0
    norm_num at this) ?_
  simp

/-- A leg ends outside the subspace. -/
theorem target_notMem (h : IsLeg S B γ) : γ 1 ∉ S := h.notMem 1 one_ne_zero

/-- A path that stands still is no leg. -/
theorem not_isLeg_const (x : X) : ¬ IsLeg S B (ContinuousMap.const I x) :=
  fun h => target_notMem h h.source_mem

/-- A homeomorphism takes legs to legs. -/
theorem isLeg_image_iff (e : X ≃ₜ Y) :
    IsLeg (e '' S) (e '' B) ((e : C(X, Y)).comp γ) ↔ IsLeg S B γ := by
  constructor <;> intro h
  · exact ⟨e.injective.mem_set_image.1 h.source_mem,
      fun t ht hm => h.notMem t ht (mem_image_of_mem e hm), e.injective.mem_set_image.1 h.target_mem⟩
  · exact ⟨mem_image_of_mem e h.source_mem,
      fun t ht hm => h.notMem t ht (e.injective.mem_set_image.1 hm), mem_image_of_mem e h.target_mem⟩

/-- A leg may be continued outside the subspace. -/
theorem isLeg_trans {x y z : X} {γ : Path x y} (h : IsLeg S B (γ : C(I, X))) (δ : Path y z)
    (hδ : ∀ t, δ t ∉ S) : IsLeg S {z} (γ.trans δ : C(I, X)) where
  source_mem := by simpa using h.source_mem
  notMem t ht := by
    change γ.trans δ t ∉ S
    rw [Path.trans_apply]
    split_ifs
    · refine h.notMem _ fun h0 => ht (Subtype.ext ?_)
      simpa using congrArg Subtype.val h0
    · exact hδ _
  target_mem := by simp

open Metric Knot in
/-- A path of the exterior of a knot that represents an element of its fundamental quandle becomes a
leg of the knot when the radius of the tubular neighbourhood to its start is put before it. -/
theorem isLeg_radius_trans {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsOrientedNeighbourhood k ν)
    {p : neighbourhoodExterior ν} (z w : Circle)
    (α : Path ((h.boundaryPoint (z, w) : neighbourhoodBoundary ν) : neighbourhoodExterior ν) p)
    (r : Path (k z) (ν (z, w))) (hr : ∀ t, r t = ν (z, ((t : ℝ) : ℂ) * w)) :
    IsLeg (range k) {(p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (r.trans (α.map continuous_subtype_val) : C(I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine isLeg_trans (B := univ) ⟨by simp, fun t ht => ?_, trivial⟩ _ fun t => ?_
  · rintro ⟨z', hz'⟩
    rw [← h.core] at hz'
    have := (Prod.ext_iff.1 (h.isOpenEmbedding.injective (hz'.trans (hr t)))).2
    exact ht (Subtype.ext (by simpa using this))
  · rintro ⟨z', hz'⟩
    exact (α t).2 ⟨(z', 0), by simp, (h.core z').trans hz'⟩

end Published2.KnotQuandle.LegSanity
