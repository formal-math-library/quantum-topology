/-
Tests for the overcrossings of a component of a link.
-/
import Canon.Diagram.Projection.Sanity
import Canon.Published2.Overcrossing

/-!
# Tests for the overcrossings of a link

They are the branches chosen in the plane diagram of the link, one for each crossing; the unknot
with one kink has one overcrossing and the round unknot has none.
-/

namespace Published2.OvercrossingSanity

open Diagram Overcrossing
open scoped Manifold

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Link. If the plane diagram `D` is the vertical projection of the link, the overcrossings are the
parameters of one period that are chosen as overcrossings in `D`. -/
theorem mem_overcrossings_iff (hD : D.IsProjectionOf L) (i : Fin n) (s : ℝ) :
    s ∈ overcrossings L i ↔ s ∈ Set.Ico 0 (2 * Real.pi) ∧ D.IsOver i s := by
  refine and_congr_right fun _ => ⟨fun ⟨j, t, h, hlt⟩ => ?_, fun h => ?_⟩
  · refine (hD.2 i j s t (by rw [hD.1, hD.1, h]) fun ⟨hij, k, hk⟩ => hlt.ne ?_).2 hlt
    subst hij
    rw [sub_eq_iff_eq_add'.1 hk, (L.periodic i).int_mul k t]
  · obtain ⟨j, t, hst, hne⟩ := D.isOver_crossing h
    exact ⟨j, t, by rw [← hD.1, ← hD.1, hst], (hD.2 i j s t hst hne).1 h⟩

/-- Two parameters of one period that differ by a multiple of the period are equal. -/
private theorem eq_of_sub_eq {s t : ℝ} (hs : s ∈ Set.Ico 0 (2 * Real.pi))
    (ht : t ∈ Set.Ico 0 (2 * Real.pi)) {k : ℤ} (h : s - t = k * (2 * Real.pi)) : s = t := by
  have hk : k = 0 := by
    have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [hs.1, ht.2]
    have h3 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    have h4 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    norm_cast at h3 h4
    omega
  rw [hk, Int.cast_zero, zero_mul, sub_eq_zero] at h
  exact h

/-- Property. In a plane diagram every crossing has exactly one overcrossing: going to the crossing
is a bijection of the overcrossings of all components onto the crossings. -/
theorem bijOn_overcrossings (hD : D.IsProjectionOf L) :
    Set.BijOn (fun p : Fin n × ℝ => D p.1 p.2) {p | p.2 ∈ overcrossings L p.1} D.crossings := by
  simp only [mem_overcrossings_iff hD]
  refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun x hx => ?_⟩
  · obtain ⟨j, t, hst, hne⟩ := D.isOver_crossing hp.2
    exact ⟨p.1, j, p.2, t, rfl, hst.symm, hne⟩
  · by_cases hne : SameParam p.1 q.1 p.2 q.2
    · obtain ⟨h1, k, hk⟩ := hne
      exact Prod.ext h1 (eq_of_sub_eq hp.1 hq.1 hk)
    · exact absurd hq.2 ((D.isOver_xor h hne).1 hp.2)
  · have key {i : Fin n} {s : ℝ} (h : D.IsOver i s) (hx : D i s = x) :
        x ∈ (fun p : Fin n × ℝ => D p.1 p.2) ''
          {p | p.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ D.IsOver p.1 p.2} := by
      have h1 : Function.Periodic (D.IsOver i) (2 * Real.pi) :=
        fun t => propext (D.isOver_periodic i t)
      exact ⟨(i, toIcoMod Real.two_pi_pos 0 s), ⟨toIcoMod_mem_Ico' Real.two_pi_pos s,
        (h1.sub_zsmul_eq _).mpr h⟩, ((D.periodic i).sub_zsmul_eq _).trans hx⟩
    obtain ⟨i, j, s, t, hs, ht, hne⟩ := hx
    by_cases h : D.IsOver i s
    · exact key h hs
    · exact key (not_not.1 fun h' => h ((D.isOver_xor (hs.trans ht.symm) hne).2 h')) ht

/-- Example. The unknot with one kink passes over itself once, at the parameter `0`. -/
theorem overcrossings_kinkKnot (c : ℝ) : overcrossings (Knot.kinkKnot c) 0 = {0} := by
  ext s
  rw [mem_overcrossings_iff (PlaneDiagram.kinkPlane_isProjectionOf_kinkKnot c),
    Example.kinkPlane_isOver_iff, Real.cos_eq_one_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hs, k, hk⟩ => (eq_of_sub_eq hs ⟨le_rfl, Real.two_pi_pos⟩ (k := k) ?_), ?_⟩
  · rw [sub_zero, hk]
  · rintro rfl
    exact ⟨⟨le_rfl, Real.two_pi_pos⟩, 0, by simp⟩

/-- Non-example. The round unknot has no overcrossing. -/
theorem overcrossings_unknot : overcrossings Knot.unknot 0 = ∅ := by
  ext s
  rw [mem_overcrossings_iff PlaneDiagram.roundPlane_isProjectionOf_unknot]
  exact iff_of_false (fun h => h.2) (Set.notMem_empty s)

end Published2.OvercrossingSanity
