/-
Tests for the returning arcs of a curve on a triangulated surface.
-/
import Canon.Published2.NormalCurve.Basic.Sanity
import Canon.Published2.NormalCurve.ReturningArc

/-!
# Tests for `Published2.NormalCurve.IsReturningArc`

* A returning arc starts and ends on the same edge and meets no edge in between; a returning arc of
  a simple closed curve is simple.
* A small circle about a point of the longitude of the once-punctured torus has a returning arc, the
  parallels of the meridian have none.
-/

namespace Published2.NormalCurve.ReturningArcSanity

open scoped Manifold
open Set Surface

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- Property. A returning arc starts and ends on the same edge. -/
theorem ends_mem {γ : ℝ → S} {f : F} {k : Fin 3} {a b : ℝ} {η : ℝ → idealTriangle}
    (h : IsReturningArc T γ f k a b η) : ∃ e, γ a ∈ T.edgeSet e ∧ γ b ∈ T.edgeSet e := by
  obtain ⟨hab, -, hf, -, ha, hb⟩ := h
  exact ⟨T.side f k, hf a ⟨le_rfl, hab.le⟩ ▸ T.faceMap_mem_edgeSet ha,
    hf b ⟨hab.le, le_rfl⟩ ▸ T.faceMap_mem_edgeSet hb⟩

/-- Property. Between its ends a returning arc meets no edge. -/
theorem notMem_edgeSet {γ : ℝ → S} {f : F} {k : Fin 3} {a b : ℝ} {η : ℝ → idealTriangle}
    (h : IsReturningArc T γ f k a b η) {t : ℝ} (ht : t ∈ Ioo a b) (e : E) : γ t ∉ T.edgeSet e := by
  obtain ⟨-, -, hf, hp, -, -⟩ := h
  rw [← hf t (Ioo_subset_Icc_self ht)]
  exact T.faceMap_notMem_edgeSet_of_pos (hp t ht) e

/-- Property. A returning arc of a simple closed curve is simple. -/
theorem injOn {γ : ℝ → S} (hper : Function.Periodic γ 1)
    (hinj : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) {f : F} {k : Fin 3} {a b : ℝ}
    {η : ℝ → idealTriangle} (h : IsReturningArc T γ f k a b η) : InjOn η (Ico a b) := by
  have hb : b ≤ a + 1 := by
    by_contra hb
    obtain ⟨e, he, -⟩ := ends_mem h
    exact notMem_edgeSet h ⟨by linarith, not_le.1 hb⟩ e ((hper a).symm ▸ he)
  intro s hs t ht hst
  have h1 := congrArg (T.faceMap f) hst
  rw [h.2.2.1 s ⟨hs.1, hs.2.le⟩, h.2.2.1 t ⟨ht.1, ht.2.le⟩] at h1
  obtain ⟨m, rfl⟩ := hinj s t h1
  have h2 : (-1 : ℝ) < m := by linarith [hs.2, ht.1]
  have h3 : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h4 : -1 < m := by exact_mod_cast h2
  have h5 : m < 1 := by exact_mod_cast h3
  obtain rfl : m = 0 := by omega
  simp

/-- Example. A small circle about a point of the longitude of the once-punctured torus has a
returning arc. -/
theorem exists_isReturningArc_smallCircle : ∃ f k a b η, IsReturningArc
    IdealTriangulation.puncturedTorus (smallCircle 0 ⟨1 / 2, by norm_num⟩) f k a b η := by
  by_contra h
  push Not at h
  exact BasicSanity.smallCircle_return.2.2 h

/-- Non-example. The parallels of the meridian have no returning arcs. -/
theorem not_isReturningArc_level (c : Ioo (0 : ℝ) 1) (f : Fin 2) (k : Fin 3) (a b : ℝ)
    (η : ℝ → idealTriangle) :
    ¬ IsReturningArc IdealTriangulation.puncturedTorus (level c) f k a b η :=
  hasNoReturn_level c f k a b η

end Published2.NormalCurve.ReturningArcSanity
