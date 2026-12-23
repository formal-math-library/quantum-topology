/-
Tests for links whose projection has no triple points.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.KinkKnot
import Canon.Lemmas.Links3.Knot.TriplePoint
import Canon.Published3.Knot.TriplePoint

/-!
# Tests for `Published3.HasNoTriplePoint`

* Examples: the round circle, and the kinked unknot, whose projection is a figure eight and has a
  double point.
* Non-examples: a knot whose projection has three leaves that meet at one point; three circles one
  above the other, where the three points lie on three different components.
* Properties: the condition in terms of parameters; a link that has a plane diagram as its
  projection has no triple points; conversely, the missing condition for a link with an immersed
  projection and transversal double points to have a plane diagram as its projection.
-/

namespace Published3.TriplePointSanity

open scoped Manifold

/-! ### The condition in terms of parameters -/

/-- The projection has no triple points exactly if among any three parameters over one point of the
plane two are the same point of the circles. -/
theorem hasNoTriplePoint_iff : ∀ {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
    HasNoTriplePoint L ↔ ∀ i j k s t u, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      Diagram.vertProj (L j t) = Diagram.vertProj (L k u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j k t u ∨ Diagram.SameParam i k s u := by
  intro n L
  have hmem : ∀ i t, L i t ∈ L.carrier := fun i t => Set.mem_iUnion.2 ⟨i, t, rfl⟩
  constructor
  · intro h i j k s t u h1 h2
    by_contra hne
    push Not at hne
    have h12 : L i s ≠ L j t := fun h => hne.1 (L.injective h)
    have h23 : L j t ≠ L k u := fun h => hne.2.1 (L.injective h)
    have h13 : L i s ≠ L k u := fun h => hne.2.2 (L.injective h)
    have hsub : ({L i s, L j t, L k u} : Set _) ⊆
        {p ∈ L.carrier | Diagram.vertProj p = Diagram.vertProj (L j t)} := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨hmem i s, h1⟩
      · exact ⟨hmem j t, rfl⟩
      · exact ⟨hmem k u, h2.symm⟩
    have h3 := (Set.encard_le_encard hsub).trans (h _)
    rw [Set.encard_eq_three.2 ⟨_, _, _, h12, h13, h23, rfl⟩] at h3
    exact absurd h3 (by decide)
  · intro h q
    by_contra hq
    rw [not_le] at hq
    have h3 : 3 ≤ {p ∈ L.carrier | Diagram.vertProj p = q}.encard :=
      Order.add_one_le_of_lt hq
    obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq h3
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 hcard
    obtain ⟨hx, hxq⟩ := ht (Set.mem_insert x _)
    obtain ⟨hy, hyq⟩ := ht (Set.mem_insert_of_mem x (Set.mem_insert y _))
    obtain ⟨hz, hzq⟩ := ht (Set.mem_insert_of_mem x (Set.mem_insert_of_mem y rfl))
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨k, u, rfl⟩ := Set.mem_iUnion.1 hz
    have hne : ∀ {i j : Fin n} {s t : ℝ}, L i s ≠ L j t → ¬ Diagram.SameParam i j s t :=
      fun h1 h2 => h1 (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h2)
    rcases h i j k s t u (hxq.trans hyq.symm) (hyq.trans hzq.symm) with h1 | h1 | h1
    · exact hne hxy h1
    · exact hne hyz h1
    · exact hne hxz h1

/-! ### Examples -/

/-- The projection of the round circle has no triple points. -/
theorem hasNoTriplePoint_unknot : HasNoTriplePoint Knot.unknot := by
  rw [hasNoTriplePoint_iff]
  intro i j k s t u h _
  left
  have h0 : Real.cos s = Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
  exact ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩

/-- The projection of the kinked unknot is a figure eight: two points of the knot lie over the
origin, and no three points lie over one point. -/
theorem hasNoTriplePoint_kinkKnot : ∀ c : ℝ, HasNoTriplePoint (Knot.kinkKnot c) := by
  intro c
  rw [hasNoTriplePoint_iff]
  intro i j k s t u h h'
  have hs : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
  have ht : Real.sin t = Real.sin u := congrFun (congrArg WithLp.ofLp h') 0
  have hs' : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 1
  by_cases h0 : Real.sin t = 0
  · have key : ∀ {a b : ℝ}, Real.sin a = Real.sin b → Real.cos a = Real.cos b →
        Diagram.SameParam (0 : Fin 1) 0 a b := fun h1 h2 =>
      ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h2 h1⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim k 0]
    rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h1 | h1 <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 (hs.trans h0) with h2 | h2 <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 (ht.symm.trans h0) with h3 | h3
    · exact .inl (key hs (h2.trans h1.symm))
    · exact .inl (key hs (h2.trans h1.symm))
    · exact .inr (.inl (key ht (h1.trans h3.symm)))
    · exact .inr (.inr (key (hs.trans ht) (h2.trans h3.symm)))
    · exact .inr (.inr (key (hs.trans ht) (h2.trans h3.symm)))
    · exact .inr (.inl (key ht (h1.trans h3.symm)))
    · exact .inl (key hs (h2.trans h1.symm))
    · exact .inl (key hs (h2.trans h1.symm))
  · left
    rw [hs] at hs'
    exact ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ h0 hs') hs⟩

/-! ### Non-examples -/

/-- The projection of a knot can have a triple point: the points with the parameters `π / 3`, `π`
and `-π / 3` of the knot `t ↦ (cos 2t + cos t, sin 2t - sin t, sin t)` lie over the origin. -/
theorem not_hasNoTriplePoint_triplePointKnot : ¬ HasNoTriplePoint triplePointKnot := by
  intro h
  have key : ∀ t, Real.cos (2 * t) + Real.cos t = 0 → Real.sin (2 * t) - Real.sin t = 0 →
      Diagram.vertProj (triplePointKnot 0 t) = 0 := fun t h0 h1 => by
    ext k
    fin_cases k
    · exact h0
    · exact h1
  have hpos : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h1 : Diagram.vertProj (triplePointKnot 0 (Real.pi / 3)) = 0 := by
    refine key _ ?_ ?_
    · rw [Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
    · rw [Real.sin_two_mul, Real.cos_pi_div_three]; ring
  have h2 : Diagram.vertProj (triplePointKnot 0 Real.pi) = 0 := by
    refine key _ ?_ ?_
    · rw [Real.cos_two_mul, Real.cos_pi]; norm_num
    · rw [Real.sin_two_mul, Real.sin_pi]; norm_num
  have h3 : Diagram.vertProj (triplePointKnot 0 (-(Real.pi / 3))) = 0 := by
    refine key _ ?_ ?_
    · rw [Real.cos_two_mul, Real.cos_neg, Real.cos_pi_div_three]; norm_num
    · rw [Real.sin_two_mul, Real.cos_neg, Real.cos_pi_div_three]; ring
  have hsin : ∀ {s t : ℝ}, Diagram.SameParam (0 : Fin 1) 0 s t → Real.sin s = Real.sin t :=
    fun h => congrFun (congrArg WithLp.ofLp
      (Diagram.PlaneDiagram.link_apply_eq_of_sameParam triplePointKnot h)) 2
  rcases (hasNoTriplePoint_iff _).1 h 0 0 0 _ _ _ (h1.trans h2.symm) (h2.trans h3.symm)
    with h4 | h4 | h4
  · have := hsin h4
    rw [Real.sin_pi] at this
    linarith
  · have := hsin h4
    rw [Real.sin_pi, Real.sin_neg] at this
    linarith
  · have := hsin h4
    rw [Real.sin_neg] at this
    linarith

/-- Points of different components count: three circles one above the other have triple points,
although each of them is projected injectively. -/
theorem not_hasNoTriplePoint_threeCircles : ¬ HasNoTriplePoint threeCircles := by
  intro h
  rcases (hasNoTriplePoint_iff _).1 h 0 1 2 0 0 0 rfl rfl with h | h | h
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)

/-! ### Plane diagrams -/

/-- A link whose projection is a plane diagram has no triple points. -/
theorem hasNoTriplePoint_of_isProjectionOf : ∀ {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n},
    D.IsProjectionOf L → HasNoTriplePoint L := by
  intro n D L h
  rw [hasNoTriplePoint_iff]
  intro i j k s t u h1 h2
  rw [← h.1, ← h.1] at h1 h2
  exact D.no_triple' i j k s t u h1 h2

/-- For a link whose projection is immersed, with transversal branches at its multiple points, the
absence of triple points is what is needed for the projection to be a plane diagram. -/
theorem hasNoTriplePoint_iff_exists_isProjectionOf : ∀ {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
    (∀ i t, Diagram.vertProj (deriv (L i) t) ≠ 0) →
    (∀ i j s t, Diagram.vertProj (L i s) = Diagram.vertProj (L j t) →
      ¬ Diagram.SameParam i j s t → LinearIndependent ℝ
        ![Diagram.vertProj (deriv (L i) s), Diagram.vertProj (deriv (L j) t)]) →
    (HasNoTriplePoint L ↔ ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L) := by
  intro n L himm htrans
  refine ⟨fun h => ?_, fun ⟨D, hD⟩ => hasNoTriplePoint_of_isProjectionOf hD⟩
  exact ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLink L himm htrans
    ((hasNoTriplePoint_iff L).1 h)⟩

end Published3.TriplePointSanity
