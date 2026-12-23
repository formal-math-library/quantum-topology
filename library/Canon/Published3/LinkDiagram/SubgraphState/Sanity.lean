/-
Tests for the Kauffman state of a subgraph of the Tait graph.
-/
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.LinkPoly.JonesPotts
import Canon.Published3.LinkDiagram.SubgraphState
import Canon.Published3.LinkDiagram.TaitGraph.Sanity

/-!
# Tests for the Kauffman state of a subgraph of the Tait graph

* The smoothing merges the black corners of a crossing exactly when the crossing is one of the
  edges; every state belongs to exactly one set of edges.
* For the other Tait graph, of the white regions, the state belongs to the complement of the set.
* Without edges there is one circle for every black region.  In general there are `n` circles with
  `n + v = |S| + 2 k`, for a subgraph with `k` components on `v` vertices; a spanning tree gives one
  circle.
* The two Tait graphs of the trefoil are a triangle and two vertices joined by three edges; the
  numbers of circles of all their states.
-/

namespace Published3.LinkDiagram.SubgraphStateSanity

open Diagram LinkPoly TaitGraphSanity

open scoped Graph

variable {D : PD} {χ : D.Dart → Bool}

/-- The state differs from the state of the colouring, whose circles bound the black regions,
exactly at the edges. -/
theorem subgraphState_eq_checkerFlip (hχ : D.IsCheckerboardColouring χ) (S : Finset D.Crossing) :
    subgraphState D χ S = D.checkerFlip χ S := by
  funext c
  have h := TaitGraphSanity.isPositiveEdge_iff hχ c
  unfold subgraphState PD.checkerFlip
  by_cases hc : c ∈ S <;> cases hs : D.checkerState χ c <;> simp [h, hs, hc]

/-- **Merging along the edges**: at a black corner the smoothing turns away from the corner, so that
the two black corners of the crossing are merged, exactly when the crossing belongs to `S`. -/
theorem smooth_subgraphState_eq_iff (hχ : D.IsCheckerboardColouring χ) (S : Finset D.Crossing)
    {c : D.Crossing} {i : ZMod 4} (hi : χ (c, i) = true) :
    D.smooth (subgraphState D χ S) (c, i) = (c, i + 1) ↔ c ∈ S := by
  have h1 := PD.isOver_eq_xor_checkerboard hχ.1 hχ.2 (c, i)
  have h4 : ∀ i : ZMod 4, i - 1 ≠ i + 1 := by decide
  rw [subgraphState_eq_checkerFlip hχ, PD.smooth, h1, hi, PD.checkerFlip, PD.checkerState]
  by_cases hc : c ∈ S <;> cases (D.isOver (c, 0) != χ (c, 0)) <;> simp [hc, h4]

/-- Every state is the state of exactly one set of edges. -/
theorem subgraphState_bijective (hχ : D.IsCheckerboardColouring χ) :
    Function.Bijective (subgraphState D χ) := by
  have h : subgraphState D χ = (D.checkerEquiv χ).symm :=
    funext fun S => subgraphState_eq_checkerFlip hχ S
  rw [h]
  exact (D.checkerEquiv χ).symm.bijective

/-- Exchanging black and white, the state of a set of edges is that of the complementary set for the
dual graph. -/
theorem subgraphState_not (hχ : D.IsCheckerboardColouring χ) (S : Finset D.Crossing) :
    subgraphState D (fun d => !χ d) S = subgraphState D χ Sᶜ := by
  funext c
  unfold subgraphState
  simp only [isPositiveEdge_not hχ, Finset.mem_compl]
  by_cases hc : c ∈ S <;> simp [hc]

/-! ### The number of circles -/

/-- The black corner beside the arc that ends at a dart. -/
def blackCorner (χ : D.Dart → Bool) (d : D.Dart) : D.Dart :=
  if χ d = true then d else D.edge d

theorem blackCorner_of_true {d : D.Dart} (h : χ d = true) : blackCorner χ d = d :=
  if_pos h

theorem blackCorner_of_false {d : D.Dart} (h : χ d = false) : blackCorner χ d = D.edge d :=
  if_neg (by simp [h])

theorem apply_blackCorner (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) :
    χ (blackCorner χ d) = true := by
  cases h : χ d
  · rw [blackCorner_of_false h, hχ.2, h]
    rfl
  · rw [blackCorner_of_true h, h]

/-- The corner after a black corner is at the other end of an arc of the state without edges. -/
theorem smooth_edge_of_black (hχ : D.IsCheckerboardColouring χ) {x : D.Dart} (hx : χ x = true) :
    D.smooth (D.checkerState χ) (D.edge x) = D.nextCorner x := by
  have h := PD.smooth_checkerState hχ.1 hχ.2 (D.edge x)
  rwa [hχ.2, hx] at h

/-- The black regions are labels of the circles of the state without edges. -/
theorem isCircleLabel_blackCorner (hχ : D.IsCheckerboardColouring χ) :
    D.IsCircleLabel (D.checkerState χ) fun d => regionAt D (blackCorner χ d) := by
  intro d d'
  dsimp only
  constructor
  · intro h
    have hself : ∀ d, StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ))
        (blackCorner χ d) d := fun d => by
      cases hd : χ d
      · rw [blackCorner_of_false hd]
        exact Setoid.symm' _ (StateCircles.circleSetoid_apply_left _ _ d)
      · rw [blackCorner_of_true hd]
    have hpow : ∀ n : ℕ, ∀ x, χ x = true →
        StateCircles.circleSetoid D.edge (D.smooth (D.checkerState χ)) x ((D.nextCorner ^ n) x) ∧
          χ ((D.nextCorner ^ n) x) = true := by
      intro n x hx
      induction n with
      | zero => exact ⟨Setoid.refl' _ x, hx⟩
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hχ.1, ← smooth_edge_of_black hχ ih.2]
        exact ⟨Setoid.trans' _ (Setoid.trans' _ ih.1 (StateCircles.circleSetoid_apply_left _ _ _))
          (StateCircles.circleSetoid_apply_right _ _ _), ih.2⟩
    obtain ⟨n, -, hn⟩ := (regionAt_eq_iff.1 h).exists_pow_eq'
    have h1 := (hpow n _ (apply_blackCorner hχ d)).1
    rw [hn] at h1
    exact Setoid.trans' _ (Setoid.symm' _ (hself d)) (Setoid.trans' _ h1 (hself d'))
  · have hsmooth : ∀ x, χ x = false →
        regionAt D (blackCorner χ (D.smooth (D.checkerState χ) x)) =
          regionAt D (blackCorner χ x) := by
      intro x hx
      have he : χ (D.edge x) = true := by rw [hχ.2, hx]; rfl
      have h := smooth_edge_of_black hχ he
      rw [D.edge_edge] at h
      rw [h, blackCorner_of_true ((hχ.1 _).trans he), blackCorner_of_false hx, regionAt_eq_iff]
      exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
    intro h
    induction h with
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y h =>
      obtain rfl | rfl := h
      · cases hx : χ x
        · rw [blackCorner_of_false hx, blackCorner_of_true (by rw [hχ.2, hx]; rfl)]
        · rw [blackCorner_of_true hx, blackCorner_of_false (by rw [hχ.2, hx]; rfl), D.edge_edge]
      · cases hx : χ x
        · exact (hsmooth x hx).symm
        · have ht := (PD.smooth_checkerState hχ.1 hχ.2 x).trans (if_pos hx)
          have hy : χ (D.smooth (D.checkerState χ) x) = false := by
            have h : χ (x.1, x.2 - 1 + 1) = !χ (x.1, x.2 - 1) :=
              D.checkerboard_rot hχ.1 hχ.2 (x.1, x.2 - 1)
            rw [sub_add_cancel, hx] at h
            rw [ht]
            simpa using h.symm
          have h := hsmooth _ hy
          rwa [D.smooth_involutive (D.checkerState χ) x] at h

/-- The state without edges has one circle for every vertex. -/
theorem numCircles_checkerState (hχ : D.IsCheckerboardColouring χ) :
    D.numCircles (D.checkerState χ) = V(taitGraph D hχ).ncard := by
  let r : D.Dart → ((Finset.univ.filter fun d => χ d = true).image (regionAt D)) := fun d =>
    ⟨regionAt D (blackCorner χ d), Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, apply_blackCorner hχ d⟩)⟩
  have hr : D.IsCircleLabel (D.checkerState χ) r := fun d d' =>
    Subtype.ext_iff.trans (isCircleLabel_blackCorner hχ d d')
  have hs : Function.Surjective r := by
    rintro ⟨x, hx⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨d, Subtype.ext (congrArg (regionAt D)
      (blackCorner_of_true (Finset.mem_filter.1 hd).2))⟩
  rw [ncard_vertexSet, D.numCircles_eq, ← hr.card_eq hs, Fintype.card_coe]

/-- **The number of circles** `n` of the state of a set `S` of edges: if the subgraph with these
edges and all `v` vertices has `k` components, then `n + v = |S| + 2 k`. -/
theorem numCircles_subgraphState (hχ : D.IsCheckerboardColouring χ) (S : Finset D.Crossing) :
    D.numCircles (subgraphState D χ S) + V(taitGraph D hχ).ncard =
      S.card + 2 * Nat.card (Quotient (Relation.EqvGen.setoid fun u v : V(taitGraph D hχ) =>
        ∃ c ∈ S, (taitGraph D hχ).IsLink c u v)) := by
  let r : D.Dart → V(taitGraph D hχ) := fun d =>
    ⟨regionAt D (blackCorner χ d), Or.inl ⟨_, apply_blackCorner hχ d, rfl⟩⟩
  have hr : D.IsCircleLabel (D.checkerState χ) r := fun d d' =>
    Subtype.ext_iff.trans (isCircleLabel_blackCorner hχ d d')
  have hlink : ∀ c, (taitGraph D hχ).IsLink c (r (c, 0)) (r (c, 2)) := by
    intro c
    have h2 : χ (c, 2) = χ (c, 0) := D.checkerboard_opp hχ.1 hχ.2 (c, 0)
    have hrot : ∀ i, χ (c, i) = false → regionAt D (blackCorner χ (c, i)) =
        regionAt D (c, i + 1) := fun i hi => by
      rw [blackCorner_of_false hi, regionAt_eq_iff, ← Equiv.Perm.sameCycle_apply_left]
      change D.nextCorner.SameCycle (D.rot (D.edge (D.edge (c, i)))) _
      rw [D.edge_edge]
      exact Equiv.Perm.SameCycle.refl _ _
    cases h : χ (c, 0)
    · exact ⟨1, (D.checkerboard_rot hχ.1 hχ.2 (c, 0)).trans (by rw [h]; rfl),
        hrot 0 h, hrot 2 (h2.trans h)⟩
    · exact ⟨0, h, congrArg (regionAt D) (blackCorner_of_true h),
        congrArg (regionAt D) (blackCorner_of_true (h2.trans h))⟩
  have hsetoid : (Relation.EqvGen.setoid fun u v : V(taitGraph D hχ) =>
      ∃ c ∈ S, (taitGraph D hχ).IsLink c u v) = Relation.EqvGen.setoid fun u v =>
        ∃ c ∈ S, u = r (c, 0) ∧ v = r (c, 2) := by
    ext u v
    constructor <;> intro h <;> induction h with
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v h =>
      obtain ⟨c, hc, h⟩ := h
      first
      | obtain ⟨rfl, rfl⟩ := h
        exact Relation.EqvGen.rel _ _ ⟨c, hc, hlink c⟩
      | obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h.eq_and_eq_or_eq_and_eq (hlink c)
        · exact Relation.EqvGen.rel _ _ ⟨c, hc, Subtype.ext h1, Subtype.ext h2⟩
        · exact Relation.EqvGen.symm _ _
            (Relation.EqvGen.rel _ _ ⟨c, hc, Subtype.ext h2, Subtype.ext h1⟩)
  have h0 := numCircles_checkerState hχ
  have h1 := PD.numCircles_checkerFlip hχ.1 hχ.2 S
  have h2 := hr.natCard_quotient_add S
  have h3 := D.numCircles_eq (D.checkerState χ)
  rw [Nat.card_coe_set_eq] at h2
  rw [subgraphState_eq_checkerFlip hχ, hsetoid]
  omega

/-- **The state of a spanning tree has one circle**: a tree on `v` vertices is a connected graph
with `v - 1` edges. -/
theorem numCircles_of_spanningTree (hχ : D.IsCheckerboardColouring χ) (S : Finset D.Crossing)
    (hconn : Nat.card (Quotient (Relation.EqvGen.setoid fun u v : V(taitGraph D hχ) =>
      ∃ c ∈ S, (taitGraph D hχ).IsLink c u v)) = 1)
    (hcard : S.card + 1 = V(taitGraph D hχ).ncard) :
    D.numCircles (subgraphState D χ S) = 1 := by
  have h := numCircles_subgraphState hχ S
  omega

/-! ### The trefoil -/

/-- The triangle: with no edge, one, two and three edges the state has three circles, two, one and
two. -/
theorem triangle_numCircles (S : Finset HomflyExample.trefoilLeft.Crossing) :
    HomflyExample.trefoilLeft.numCircles (subgraphState _ HomflyExample.trefoilLeft.isOver S) =
      if S.card = 3 then 2 else 3 - S.card := by
  revert S
  decide

/-- Two vertices joined by three edges: with no edge, one, two and three edges the state has two
circles, one, two and three. -/
theorem theta_numCircles (S : Finset HomflyExample.trefoilLeft.Crossing) :
    HomflyExample.trefoilLeft.numCircles
        (subgraphState _ (fun d => !HomflyExample.trefoilLeft.isOver d) S) =
      if S.card = 0 then 2 else S.card := by
  revert S
  decide

end Published3.LinkDiagram.SubgraphStateSanity
