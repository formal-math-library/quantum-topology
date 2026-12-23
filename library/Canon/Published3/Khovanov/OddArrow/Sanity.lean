import Canon.Published3.Khovanov.OddArrow
import Canon.Diagram.Witnesses.Standard

/-!
# Tests of the boundary map of circles and arrows

* at the end of an edge that splits a circle, the boundary of its arrow is the official difference
  of the two new circles;
* the boundary of the arrow at the start of an edge vanishes exactly when the edge splits a circle;
* the maps of the edges of the odd cube in terms of the boundary map;
* the coefficients of a boundary add up to zero, and for a connected diagram every combination of
  circles with this property is a boundary;
* reversing an arrow changes the sign;
* values on the two kinks and on the Hopf diagram.
-/

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov

universe u

variable {R : Type u} [CommRing R] {D : PD}

theorem arrowBoundary_single (a : Arrows D) (s : D.State) (c : D.Crossing) :
    arrowBoundary R a s (Finsupp.single c 1) =
      Finsupp.single (D.dartCircle s (arrowTail a s c)) 1 -
        Finsupp.single (D.dartCircle s (arrowHead a s c)) 1 := by
  simp [arrowBoundary]

/-- Property. At the end of an edge, the boundary of the arrow of its crossing is the difference of
circles by which the edge multiplies when it splits a circle. -/
theorem ι_arrowBoundary_target (a : Arrows D) (e : Edge D) :
    ExteriorAlgebra.ι R (arrowBoundary R a e.target (Finsupp.single e.crossing 1)) =
      splitDifference R a e := by
  have h : e.target e.crossing = true := Function.update_self _ _ _
  rw [arrowBoundary_single, arrowTail, arrowHead, if_pos h, if_pos h, map_sub]
  rfl

/-- Property. At the start of an edge, the boundary of the arrow of its crossing is zero exactly
when the edge splits a circle: then both strands lie on that circle. -/
theorem arrowBoundary_source_eq_zero_iff [Nontrivial R] (a : Arrows D) (e : Edge D) :
    arrowBoundary R a e.source (Finsupp.single e.crossing 1) = 0 ↔ e.IsSplit := by
  have h : ¬ e.source e.crossing = true := by simp [e.2]
  rw [arrowBoundary_single, arrowTail, arrowHead, if_neg h, if_neg h, sub_eq_zero,
    Finsupp.single_left_inj one_ne_zero, Edge.IsSplit]
  unfold Arrows.tail Arrows.head
  cases a e.crossing <;> simp [eq_comm]

/-- Property. The map of an edge from `s` to `t` at the crossing `c`, in terms of the boundary map:
it multiplies by `d x_c` at `t` if `d x_c` is zero at `s`, and otherwise only identifies
circles. -/
theorem edgeMap_eq_arrowBoundary [Nontrivial R] (a : Arrows D) (e : Edge D)
    (v : CircleExterior R D e.source) :
    (arrowBoundary R a e.source (Finsupp.single e.crossing 1) = 0 →
      edgeMap R a e v =
        ExteriorAlgebra.ι R (arrowBoundary R a e.target (Finsupp.single e.crossing 1)) *
          transferHom R D e.source e.target v) ∧
    (arrowBoundary R a e.source (Finsupp.single e.crossing 1) ≠ 0 →
      edgeMap R a e v = transferHom R D e.source e.target v) := by
  rw [ι_arrowBoundary_target, Ne, arrowBoundary_source_eq_zero_iff]
  exact ⟨fun h => by rw [edgeMap, if_pos h]; rfl, fun h => by rw [edgeMap, if_neg h]; rfl⟩

/-- Property. Reversing all arrows changes the sign of the boundary map. -/
theorem arrowBoundary_not (a : Arrows D) (s : D.State) :
    arrowBoundary R (fun c => !a c) s = -arrowBoundary R a s := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.lsingle_apply,
    arrowBoundary_single, arrowBoundary_single, neg_sub]
  unfold arrowTail arrowHead Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head
  rcases h : a c with _ | _ <;> simp [h]

/-- Property. The coefficients of a boundary add up to zero. -/
theorem sum_arrowBoundary (a : Arrows D) (s : D.State) (x : D.Crossing →₀ R) :
    ∑ C, arrowBoundary R a s x C = 0 := by
  have h : (Finsupp.linearCombination R fun _ : D.Circle s => (1 : R)) ∘ₗ arrowBoundary R a s = 0 := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp [arrowBoundary_single]
  have h' := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ fun i => by simp] at h'
  simpa using h'

/-- The tail and the head of an arrow lie on the two strands that replace its crossing. -/
theorem dartCircle_eq_arrowTail_or (a : Arrows D) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.dartCircle s (c, i) = D.dartCircle s (arrowTail a s c) ∨
      D.dartCircle s (c, i) = D.dartCircle s (arrowHead a s c) := by
  have key : ∀ j k : ZMod 4, k = j ∨ k = j + 2 ∨
      ((k + 1 = j ∨ k + 1 = j + 2) ∧ (k - 1 = j ∨ k - 1 = j + 2)) := by decide
  have hj : ∃ j : ZMod 4, (arrowTail a s c = (c, j) ∧ arrowHead a s c = (c, j + 2)) := by
    unfold arrowTail arrowHead Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head PD.rot
    cases a c <;> by_cases h : s c = true <;> simp only [h, if_true]
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  obtain ⟨j, ht, hh⟩ := hj
  rw [ht, hh]
  rcases key j i with rfl | rfl | ⟨h₁, h₂⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have h := D.dartCircle_smooth s (c, i)
    unfold PD.smooth at h
    split_ifs at h
    · rcases h₁ with k | k <;> rw [k] at h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rcases h₂ with k | k <;> rw [k] at h
      · exact Or.inl h.symm
      · exact Or.inr h.symm

/-- Property. If the diagram is connected, that is, all its crossings are joined by arcs and it has
no component without crossings, then every combination of circles whose coefficients add up to
zero is a boundary. -/
theorem mem_range_arrowBoundary (a : Arrows D) (s : D.State) (hl : D.loops = 0)
    (hc : ∀ c c' : D.Crossing,
      Relation.ReflTransGen (fun x y => ∃ i, (D.edge (x, i)).1 = y) c c')
    (v : D.Circle s →₀ R) (hv : ∑ C, v C = 0) : v ∈ LinearMap.range (arrowBoundary R a s) := by
  set W := LinearMap.range (arrowBoundary R a s) with hW
  have hcross : ∀ (c : D.Crossing) (i j : ZMod 4),
      Finsupp.single (D.dartCircle s (c, i)) (1 : R) -
        Finsupp.single (D.dartCircle s (c, j)) 1 ∈ W := by
    intro c i j
    have h0 : Finsupp.single (D.dartCircle s (arrowTail a s c)) (1 : R) -
        Finsupp.single (D.dartCircle s (arrowHead a s c)) 1 ∈ W :=
      ⟨_, arrowBoundary_single a s c⟩
    rcases dartCircle_eq_arrowTail_or a s c i with h | h <;>
      rcases dartCircle_eq_arrowTail_or a s c j with h' | h' <;> rw [h, h']
    · simp
    · exact h0
    · rw [← neg_sub]
      exact W.neg_mem h0
    · simp
  have hdart : ∀ c c' : D.Crossing, Finsupp.single (D.dartCircle s (c, 0)) (1 : R) -
      Finsupp.single (D.dartCircle s (c', 0)) 1 ∈ W := by
    intro c c'
    induction hc c c' with
    | refl => simp
    | @tail x y _ hxy ih =>
      obtain ⟨i, rfl⟩ := hxy
      have h1 := hcross x 0 i
      have h2 := hcross (D.edge (x, i)).1 (D.edge (x, i)).2 0
      rw [Prod.mk.eta, D.dartCircle_edge] at h2
      have := W.add_mem ih (W.add_mem h1 h2)
      simpa using this
  have hall : ∀ C C' : D.Circle s,
      Finsupp.single C (1 : R) - Finsupp.single C' 1 ∈ W := by
    intro C C'
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨⟨c, i⟩, rfl⟩ | ⟨l, -⟩
    · rcases D.exists_eq_dartCircle_or_eq_loopCircle s C' with ⟨⟨c', i'⟩, rfl⟩ | ⟨l, -⟩
      · have := W.add_mem (hcross c i 0) (W.add_mem (hdart c c') (hcross c' 0 i'))
        simpa using this
      · exact (Fin.cast hl l).elim0
    · exact (Fin.cast hl l).elim0
  rcases isEmpty_or_nonempty (D.Circle s) with hE | ⟨⟨C₀⟩⟩
  · rw [Subsingleton.elim v 0]
    exact W.zero_mem
  · have hsum : v = ∑ C, v C • (Finsupp.single C (1 : R) - Finsupp.single C₀ 1) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
      conv_lhs => rw [← Finsupp.univ_sum_single v]
      simp
    rw [hsum]
    exact W.sum_mem fun C _ => W.smul_mem _ (hall C C₀)

/-- The boundary of an arrow is zero exactly when it starts and ends on one circle. -/
theorem arrowBoundary_single_eq_zero_iff [Nontrivial R] (a : Arrows D) (s : D.State)
    (c : D.Crossing) : arrowBoundary R a s (Finsupp.single c 1) = 0 ↔
      D.dartCircle s (arrowTail a s c) = D.dartCircle s (arrowHead a s c) := by
  rw [arrowBoundary_single, sub_eq_zero, Finsupp.single_left_inj one_ne_zero]

/-- Value. On the negative kink the arrow starts and ends on one circle in the 0-resolution; in the
1-resolution it joins two circles. -/
theorem arrowBoundary_kinkNeg (a : Arrows Example.kinkNeg) :
    arrowBoundary ℤ a (fun _ => false) (Finsupp.single (0 : Fin 1) 1) = 0 ∧
      arrowBoundary ℤ a (fun _ => true) (Finsupp.single (0 : Fin 1) 1) ≠ 0 := by
  have h : ∀ b : Arrows Example.kinkNeg,
      Example.kinkNeg.dartCircle (fun _ => false) (arrowTail b (fun _ => false) (0 : Fin 1)) =
          Example.kinkNeg.dartCircle (fun _ => false) (arrowHead b (fun _ => false) (0 : Fin 1)) ∧
        Example.kinkNeg.dartCircle (fun _ => true) (arrowTail b (fun _ => true) (0 : Fin 1)) ≠
          Example.kinkNeg.dartCircle (fun _ => true) (arrowHead b (fun _ => true) (0 : Fin 1)) := by
    decide +kernel
  exact ⟨(arrowBoundary_single_eq_zero_iff a _ _).2 (h a).1,
    fun h' => (h a).2 ((arrowBoundary_single_eq_zero_iff a _ _).1 h')⟩

/-- Value. On the Hopf diagram with both crossings 0-resolved, the arrow whose tail is on the strand
through the dart `0` runs from the circle through that dart to the circle through the dart `2`,
and these circles differ. -/
theorem arrowBoundary_hopf :
    arrowBoundary ℤ (fun _ => false : Arrows Example.hopf) (fun _ => false)
        (Finsupp.single (0 : Fin 2) 1) =
      Finsupp.single (Example.hopf.dartCircle (fun _ => false) ((0 : Fin 2), 0)) 1 -
        Finsupp.single (Example.hopf.dartCircle (fun _ => false) ((0 : Fin 2), 2)) 1 ∧
      Example.hopf.dartCircle (fun _ => false) ((0 : Fin 2), 0) ≠
        Example.hopf.dartCircle (fun _ => false) ((0 : Fin 2), 2) :=
  ⟨arrowBoundary_single _ _ _, by decide +kernel⟩

/-- Value. On the Hopf diagram with both crossings 1-resolved, the same arrow has made a quarter
turn counterclockwise: it runs from the circle through the dart `1` to the circle through the dart
`3`. The strand through the dart `0` now lies on the second of these circles. -/
theorem arrowBoundary_hopf_turned :
    arrowBoundary ℤ (fun _ => false : Arrows Example.hopf) (fun _ => true)
        (Finsupp.single (0 : Fin 2) 1) =
      Finsupp.single (Example.hopf.dartCircle (fun _ => true) ((0 : Fin 2), 1)) 1 -
        Finsupp.single (Example.hopf.dartCircle (fun _ => true) ((0 : Fin 2), 3)) 1 ∧
      Example.hopf.dartCircle (fun _ => true) ((0 : Fin 2), 1) ≠
        Example.hopf.dartCircle (fun _ => true) ((0 : Fin 2), 3) ∧
      Example.hopf.dartCircle (fun _ => true) ((0 : Fin 2), 0) =
        Example.hopf.dartCircle (fun _ => true) ((0 : Fin 2), 3) :=
  ⟨arrowBoundary_single _ _ _, by decide +kernel, by decide +kernel⟩

end Published3.OddKhovanov
