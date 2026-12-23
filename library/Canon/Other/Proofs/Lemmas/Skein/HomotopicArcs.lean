import Canon.Other.Proofs.Skein.Stated.Reduced
import Mathlib.Topology.Piecewise

/-!
# Homotopy of arcs with ends in the boundary

Being homotopic with ends moving in the boundary is an equivalence relation on arcs of tangles, so
an arc homotopic to one parallel to a corner arc is parallel to that corner arc as well.

## Main results

* `Canon.Skein.Tangle.AreHomotopicArcs.symm`, `Canon.Skein.Tangle.AreHomotopicArcs.trans`
* `Canon.Skein.Tangle.IsParallelToCorner.of_areHomotopicArcs`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' T'' : Tangle F} {i : Fin T.numArcs} {j : Fin T'.numArcs}
  {l : Fin T''.numArcs}

private lemma turn_mem {r : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (if r then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
  cases r <;> simp_all

private lemma exists_turn_endTime (r b : Bool) :
    ∃ b', (if r then 1 - endTime b else endTime b) = endTime b' := by
  cases r
  · exact ⟨b, rfl⟩
  · exact ⟨!b, by cases b <;> simp [endTime]⟩

/-- Homotopy of arcs is symmetric. -/
lemma AreHomotopicArcs.symm (h : T.AreHomotopicArcs i T' j) : T'.AreHomotopicArcs j T i := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  refine ⟨r, fun p => H (1 - p.1, if r then 1 - p.2 else p.2),
    hH.comp (Continuous.continuousOn
        (by cases r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop))
              (fun p hp => ⟨⟨by linarith [hp.1.2],
      by linarith [hp.1.1]⟩, turn_mem hp.2⟩), fun t ht => ?_, fun t ht => ?_, fun b s hs => ?_⟩
  · simp only [sub_zero]
    rw [h₁ _ (turn_mem ht)]
    cases r <;> simp
  · simp only [sub_self]
    exact h₀ _ (turn_mem ht)
  · obtain ⟨b', e⟩ := exists_turn_endTime r b
    show (𝓡∂ 2).IsBoundaryPoint (H (1 - s, _))
    rw [e]
    exact hb b' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Homotopy of arcs is transitive. -/
lemma AreHomotopicArcs.trans (h : T.AreHomotopicArcs i T' j) (h' : T'.AreHomotopicArcs j T'' l) :
    T.AreHomotopicArcs i T'' l := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  obtain ⟨r', H', hH', h₀', h₁', hb'⟩ := h'
  refine ⟨xor r r', fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else
    H' (2 * p.1 - 1, if r then 1 - p.2 else p.2), ?_, fun t ht => ?_, fun t ht => ?_,
    fun b s hs => ?_⟩
  · refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have e : p.1 = 1 / 2 := by
        simpa using frontier_le_subset_eq continuous_fst continuous_const hp.2
      simp only [e]
      norm_num
      rw [h₁ _ hp.1.2, h₀' _ (turn_mem hp.1.2)]
    · refine hH.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, hp.1.2⟩
      have e : p.1 ≤ 1 / 2 :=
        closure_minimal (subset_refl _) (isClosed_le continuous_fst continuous_const) hp.2
      exact ⟨by linarith [hp.1.1.1], by linarith⟩
    · refine hH'.comp
          (Continuous.continuousOn
              (by cases r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop)) fun p
                    hp => ⟨?_, turn_mem hp.1.2⟩
      have e : 1 / 2 ≤ p.1 := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hp.2
      exact ⟨by linarith, by linarith [hp.1.1.2]⟩
  · norm_num
    exact h₀ t ht
  · norm_num
    rw [h₁' _ (turn_mem ht)]
    cases r <;> cases r' <;> simp
  · dsimp only
    split_ifs with hc
    · exact hb b _ ⟨by linarith [hs.1], by linarith⟩
    all_goals
      obtain ⟨b', e⟩ := exists_turn_endTime r b
    all_goals simp_all only [if_true, Bool.false_eq_true, if_false]
    all_goals exact hb' b' _ ⟨by linarith [hs.1, not_le.1 hc], by linarith [hs.2]⟩

/-- An arc homotopic to one parallel to a corner arc is parallel to that corner arc. -/
lemma IsParallelToCorner.of_areHomotopicArcs {S : MarkedSurface} {T T' : Tangle S.punctured}
    {i : Fin T.numArcs} {j : Fin T'.numArcs} {p : S.carrier} (hp : T'.IsParallelToCorner j p)
    (h : T.AreHomotopicArcs i T' j) : T.IsParallelToCorner i p := by
  obtain ⟨ε, ε', β, k, hβ, hk⟩ := hp
  exact ⟨ε, ε', β, k, hβ, h.trans hk⟩

end Canon.Skein.Tangle

end
