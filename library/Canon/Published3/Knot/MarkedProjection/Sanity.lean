/-
Tests for the marked diagram of a link in an interval bundle.
-/
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Links3.Knot.MarkedProjection
import Canon.Published3.Knot.IntervalBundle.Sanity
import Canon.Published3.Knot.MarkedProjection
import Canon.Published3.LinkDiagram.PlaneOfMarked.Sanity

/-!
# Tests for `Published3.IsMarkedProjection`

* A marked diagram in the plane is the projection of the links that the plane diagram for which it
  stands is the projection of.  Two circles, one above the other, are an example.
* A link whose projection is in general position has a marked diagram.  It is unique up to opposite
  corners.
* With a neighbouring corner marked at one vertex, or with other parametrisations of the curves, the
  diagram is not the projection of the link.  No link has a marked diagram for a constant map.
-/

namespace Published3.MarkedProjectionSanity

open scoped Manifold ContDiff
open Diagram PlaneExample

/-- Value. If the plane diagram that a marked diagram stands for is the projection of a link in
space, then the marked diagram is its projection. -/
theorem isMarkedProjection_of_isProjectionOf {n : ℕ}
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : (planeOfMarked D).IsProjectionOf K) :
    IsMarkedProjection D (Manifold.Orientation.euclidean 3) vertProj K := by
  obtain ⟨B, -⟩ := IntervalBundleSanity.exists_intervalBundle_space
  refine (isMarkedProjection_iff B fun _ _ => BoundarylessManifold.isInteriorPoint).2
    ⟨fun i s => (hD.1 i s).symm, fun i j s t h hne => ?_⟩
  rw [IntervalBundleSanity.isPositiveCrossing_iff_crossingSign hD h hne]
  have h1 : (planeOfMarked D).crossingSign ⟨D i s, (planeOfMarked D).mem_crossings h hne⟩ = 1 ↔
      (planeOfMarked D).localWrithe (D i s) = 1 := by
    unfold PlaneDiagram.crossingSign PlaneDiagram.localWrithe
    split_ifs <;> simp
  refine Iff.trans ?_ h1.symm
  rw [PlaneOfMarkedSanity.localWrithe_planeOfMarked D h hne]
  split_ifs with h2 <;> simp [h2]

/-- Example. Two circles in horizontal planes, one above the other, have a marked diagram with two
vertices. -/
theorem isMarkedProjection_stackedLink : IsMarkedProjection (.ofPlane stackedCircles)
    (Manifold.Orientation.euclidean 3) vertProj stackedLink :=
  isMarkedProjection_of_isProjectionOf (by
    rw [PlaneOfMarkedSanity.planeOfMarked_ofPlane]
    exact stackedCircles_isProjectionOf)

/-- Non-example. The projection of a circle that is run through clockwise is not the circle that is
run through counterclockwise. -/
theorem not_isMarkedProjection_reverse : ¬ IsMarkedProjection (.ofPlane circle)
    (Manifold.Orientation.euclidean 3) vertProj Knot.unknot.reverse := fun h => by
  have h1 := congrFun (congrArg WithLp.ofLp (h.proj_eq 0 (Real.pi / 2))) 1
  have h2 : vertProj (Knot.unknot.reverse 0 (Real.pi / 2)) 1 = Real.sin (-(Real.pi / 2)) := rfl
  have h3 : MarkedDiagram.ofPlane circle 0 (Real.pi / 2) 1 = Real.sin (Real.pi / 2) := rfl
  rw [h2, h3, Real.sin_neg, Real.sin_pi_div_two] at h1
  norm_num at h1

section

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {o : Manifold.Orientation I N} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : N → F} {n : ℕ}
  {D D' : MarkedDiagram J F n} {K : Knot.Link I N n}

/-- Property. Two marked diagrams of a link have the same curves, and at every vertex the same
corner or opposite corners are marked. -/
theorem isAhead_iff_isAhead_iff (h : IsMarkedProjection D o p K)
    (h' : IsMarkedProjection D' o p K) :
    (∀ i s, D i s = D' i s) ∧ ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ((D.IsAhead i s ↔ D'.IsAhead i s) ↔ (D.IsAhead j t ↔ D'.IsAhead j t)) := by
  have hc (i : Fin n) (s : ℝ) : D i s = D' i s := (h.proj_eq i s).symm.trans (h'.proj_eq i s)
  refine ⟨hc, fun i j s t hv hne => ?_⟩
  have h1 := h.isAhead_iff hv hne
  have h2 := h'.isAhead_iff (by rw [← hc, ← hc, hv]) hne
  tauto

/-- Non-example. If a neighbouring corner is marked at a vertex, the diagram is no longer the
projection of the link. -/
theorem not_isMarkedProjection (h : IsMarkedProjection D o p K) {i j : Fin n} {s t : ℝ}
    (hv : D i s = D j t) (hne : ¬ SameParam i j s t) (hs : D'.IsAhead i s ↔ D.IsAhead i s)
    (ht : D'.IsAhead j t ↔ ¬ D.IsAhead j t) : ¬ IsMarkedProjection D' o p K := fun h' => by
  have h1 := (isAhead_iff_isAhead_iff h h').2 i j s t hv hne
  tauto

/-- Non-example. A constant map is not the projection of an interval bundle over the plane, and not
even the link without components has a marked diagram for it. -/
theorem not_isMarkedProjection_const {n : ℕ}
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ¬ IsMarkedProjection D (Manifold.Orientation.euclidean 3) (fun _ => 0) K := fun h =>
  let ⟨B⟩ := h.nonempty_intervalBundle
  IntervalBundleSanity.isEmpty_intervalBundle_const.false B

/-- The sign of a crossing of closed curves depends on the points of the circles only. -/
theorem isPositiveCrossing_add_int_mul {c d : ℝ → N} {s t T : ℝ} (hd : Function.Periodic d T)
    (m : ℤ) :
    IsPositiveCrossing o J p c d s (t + m * T) ↔ IsPositiveCrossing o J p c d s t := by
  have h1 : d (t + m * T) = d t := hd.int_mul m t
  have h2 (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) :
      deriv (e ∘ p ∘ d) (t + m * T) = deriv (e ∘ p ∘ d) t := by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext fun u => congrArg (e ∘ p) (hd.int_mul m u)
  simp only [IsPositiveCrossing, h1, h2]

/-- Property. A link in the interior of an interval bundle has a marked diagram if its projection is
in general position, that is, if it consists of the curves of some marked diagram. -/
theorem exists_isMarkedProjection (B : IntervalBundle o J p)
    (hK : ∀ i s, I.IsInteriorPoint (K i s)) (hp : ∀ i s, p (K i s) = D i s) :
    ∃ D' : MarkedDiagram J F n, IsMarkedProjection D' o p K := by
  let r (i : Fin n) (s : ℝ) : Fin n ×ₗ ℝ := toLex (i, toIcoMod Real.two_pi_pos 0 s)
  let A (i : Fin n) (s : ℝ) : Prop := ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t ∧
    (IsPositiveCrossing o J p (K i) (K j) s t ∨ r i s < r j t)
  have hr (i : Fin n) (s : ℝ) (m : ℤ) : r i (s + m * (2 * Real.pi)) = r i s := by
    simp only [r, ← zsmul_eq_mul, toIcoMod_add_zsmul]
  have hA {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) :
      A i s ↔ IsPositiveCrossing o J p (K i) (K j) s t ∨ r i s < r j t := by
    refine ⟨?_, fun h' => ⟨j, t, h, hne, h'⟩⟩
    rintro ⟨k, u, h1, h2, h3⟩
    obtain ⟨rfl, m, hm⟩ : SameParam j k t u := by
      rcases D.no_triple h.symm h1 with h4 | h4 | h4
      exacts [(hne h4.symm).elim, (h2 h4).elim, h4]
    obtain rfl : t = u + m * (2 * Real.pi) := by linarith
    rwa [isPositiveCrossing_add_int_mul (K.periodic j), hr]
  have hne' {i j : Fin n} {s t : ℝ} (hne : ¬ SameParam i j s t) : r i s ≠ r j t := by
    intro h
    obtain ⟨rfl, h1⟩ := Prod.mk.inj (toLex.injective h)
    obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h1
    exact hne ⟨rfl, -m, by rw [zsmul_eq_mul] at hm; push_cast; linarith⟩
  have hA' {i : Fin n} {s : ℝ} (m : ℤ) : A i s → A i (s + m * (2 * Real.pi)) := by
    rintro ⟨j, t, h, hne, h3⟩
    refine ⟨j, t, ((D.periodic i).int_mul m s).trans h, fun ⟨h1, k, hk⟩ =>
      hne ⟨h1, k - m, by push_cast; linarith⟩, ?_⟩
    rwa [isPositiveCrossing_comm, isPositiveCrossing_add_int_mul (K.periodic i),
      isPositiveCrossing_comm, hr]
  refine ⟨{ D with
    IsAhead := A
    isAhead_periodic' := fun i t => ?_
    isAhead_crossing' := fun i s ⟨j, t, h, hne, _⟩ => ⟨j, t, h, hne⟩ },
    (isMarkedProjection_iff B hK).2 ⟨hp, fun i j s t h hne => ?_⟩⟩
  · exact ⟨fun h => by simpa using hA' (-1) h, fun h => by simpa using hA' 1 h⟩
  · change (A i s ↔ A j t) ↔ _
    rw [hA h hne, hA h.symm fun h => hne h.symm, isPositiveCrossing_comm (c := K j)]
    have h1 := lt_or_gt_of_ne (hne' hne)
    have h2 := lt_asymm (a := r i s) (b := r j t)
    tauto

end

end Published3.MarkedProjectionSanity
