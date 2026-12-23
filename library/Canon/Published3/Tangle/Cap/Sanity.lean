/-
Tests for the caps beside strands.
-/
import Canon.Lemmas.Links3.Tangle.ArchExamples
import Canon.Published3.Tangle.Cap

/-!
# Tests for caps beside strands

* For all places `i` and `i + 1` among `n + 2` places an arch with straight strands beside it is a
  cap.
* A cap determines its places.
* No caps are a tangle without crossings all of whose arcs turn back, an arch with a strand that
  passes in front of it, an arch with a closed curve beside it and an arch whose projection has a
  cusp.
-/

namespace Published3.OrientedTangle

open Set

open PlanarArcs

variable {n a : ℕ}

/-- For all places `i` and `i + 1` among the first `n + 2` places there is a cap: an arch with
straight strands beside it. -/
theorem isCap_arch (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n + 1) : IsCap i (arch n i h1 h2) := by
  refine ⟨(capArcs n i h1 h2).diagram.1, (capArcs n i h1 h2).diagram.2, rfl, (0 : Fin (n + 1)),
    ?_, ?_⟩
  · simp [arch, capArcs, PlanarArcs.tangle, capX, capZ]
  · refine Fin.cases (fun h => absurd rfl h) fun k _ t _ => ?_
    have h3 : deriv ((capArcs n i h1 h2).tangle.arc k.succ) t =
        (deriv (capX n i k.succ) t, 0, deriv (fun t : ℝ => t) t) :=
      (PlanarArcs.hasDerivAt ((capArcs n i h1 h2).contDiff_x k.succ)
        ((capArcs n i h1 h2).contDiff_z k.succ) t).deriv
    change (deriv ((capArcs n i h1 h2).tangle.arc k.succ) t).2.2 ≠ 0
    rw [h3]
    simp

/-- An arc that does not turn back has its ends at different heights. -/
theorem height_ne {c : ℕ} {T : TangleB a c} {k : Fin a}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc k) t).2.2 ≠ 0) :
    (T.arc k 0).2.2 ≠ (T.arc k 1).2.2 := by
  have hd : ∀ t, HasDerivAt (fun t => (T.arc k t).2.2) (deriv (T.arc k) t).2.2 t := fun t =>
    (((T.arc_contDiff k).differentiable (by simp) t).hasDerivAt.snd).snd
  intro h'
  obtain ⟨t, ht, h0⟩ := exists_hasDerivAt_eq_zero one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt) h' fun t _ => hd t
  exact h t (Ioo_subset_Icc_self ht) h0

/-- The places of a cap are determined. -/
theorem IsCap.unique {i j : ℕ} {T : OrientedTangle (n + 2) n} (h : IsCap i T) (h' : IsCap j T) :
    i = j := by
  obtain ⟨-, -, -, c, hc, hm⟩ := h
  obtain ⟨-, -, -, c', hc', -⟩ := h'
  have hz : ∀ {x y : ℝ} {p q : ℝ × ℝ × ℝ}, ({p, q} : Set (ℝ × ℝ × ℝ)) = {(x, 0, 0), (y, 0, 0)} →
      p.2.2 = q.2.2 := by
    intro x y p q h
    have hp : p ∈ ({(x, 0, 0), (y, 0, 0)} : Set (ℝ × ℝ × ℝ)) := h ▸ mem_insert p {q}
    have hq : q ∈ ({(x, 0, 0), (y, 0, 0)} : Set (ℝ × ℝ × ℝ)) :=
      h ▸ mem_insert_of_mem p (mem_singleton q)
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl
  obtain rfl : c' = c := by
    by_contra hne
    exact height_ne (hm c' hne) (hz hc')
  have h1 := hc.symm.trans hc'
  have h2 : ((i : ℝ), (0 : ℝ), (0 : ℝ)) ∈ ({((j : ℝ), 0, 0), ((j : ℝ) + 1, 0, 0)} :
      Set (ℝ × ℝ × ℝ)) := h1 ▸ mem_insert _ _
  have h3 : ((j : ℝ), (0 : ℝ), (0 : ℝ)) ∈ ({((i : ℝ), 0, 0), ((i : ℝ) + 1, 0, 0)} :
      Set (ℝ × ℝ × ℝ)) := h1 ▸ mem_insert _ _
  have h4 : ∀ {i j : ℕ}, ((i : ℝ), (0 : ℝ), (0 : ℝ)) ∈ ({((j : ℝ), 0, 0), ((j : ℝ) + 1, 0, 0)} :
      Set (ℝ × ℝ × ℝ)) → i = j ∨ i = j + 1 := by
    rintro i j (h | h)
    · have h' : (i : ℝ) = j := congrArg Prod.fst h
      exact .inl (by exact_mod_cast h')
    · have h' : (i : ℝ) = j + 1 := congrArg Prod.fst h
      exact .inr (by exact_mod_cast h')
  have h5 := h4 h2
  have h6 := h4 h3
  omega

/-- A tangle without crossings all of whose arcs turn back is no cap. -/
theorem not_isCap_turnback (i : ℕ) : ¬ IsCap i turnback := by
  rintro ⟨-, -, -, c, -, h⟩
  have key : ∀ k : Fin 3, (turnbackArcs.tangle.arc k 0).2.2 =
      (turnbackArcs.tangle.arc k 1).2.2 := by
    intro k
    fin_cases k <;> simp [turnbackArcs, PlanarArcs.tangle]
  obtain ⟨k, hk⟩ := exists_ne (α := Fin 3) c
  exact height_ne (h k hk) (key k)

/-- An arch with a strand that passes in front of it is no cap. -/
theorem not_isCap_crossed (i : ℕ) : ¬ IsCap i crossed := by
  intro h
  refine (h.2.1 ▸ notMem_empty ((5 / 3, 2 / 3) : ℝ × ℝ)) ?_
  refine ⟨crossedCurves 0 (2 / 3), .inl (mem_iUnion.2 ⟨(0 : Fin 2), 2 / 3, by norm_num, rfl⟩),
    crossedCurves 1 (2 / 3), .inl (mem_iUnion.2 ⟨(1 : Fin 2), 2 / 3, by norm_num, rfl⟩), ?_, ?_, ?_⟩
  · simp [crossedCurves]
    norm_num
  · simp [crossedCurves, TangleB.proj]
    norm_num
  · simp [crossedCurves, TangleB.proj]
    norm_num

/-- An arch with a closed curve beside it is no cap. -/
theorem not_isCap_withCircle (i : ℕ) : ¬ IsCap i ArchExamples.withCircle :=
  fun h => one_ne_zero h.2.2.1

/-- An arch whose projection has a cusp is no cap. -/
theorem not_isCap_cusped (i : ℕ) : ¬ IsCap i ArchExamples.cusped := by
  intro h
  refine h.1.1 _ (.inl ⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩) ?_
  change TangleB.proj (deriv ArchExamples.cuspedCurve (1 / 2)) = 0
  rw [ArchExamples.deriv_cuspedCurve]
  norm_num [TangleB.proj]

end Published3.OrientedTangle
