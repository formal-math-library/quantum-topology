/-
Tests for combinatorial tangle diagrams and their orientations.
-/
import Canon.Tangle.PlanarDiagram
import Canon.Lemmas.Tangle.ExampleCodes
import Canon.Lemmas.Tangle.LinkCode
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic

/-!
# Tests for tangle diagram codes

Tests of `TangleB.PD`, `TangleB.PD.IsPlanar` and `TangleB.PD.Orientation`, in general and on the
example codes of `Canon.Lemmas.Tangle.ExampleCodes`, together with the arcs of four wirings that
are the arcs of no diagram in the strip.
-/

namespace TangleB

namespace PD

open Example ExampleData

variable {a b : ℕ}

/-! ### The structure of a code -/

/-- The number of darts of a code: four at each crossing, and the end points. -/
theorem card_dart (D : PD a b) : Fintype.card D.Dart = 4 * D.numCrossings + (a + b) := by
  simp [Dart, Crossing, Fintype.card_sum, Fintype.card_prod, ZMod.card, Nat.mul_comm]

/-- The arcs pair the darts, so the number of darts is even; hence the number of end points of a
tangle diagram is even. -/
theorem even_endPoints (D : PD a b) : Even (a + b) := by
  classical
  let σ : Equiv.Perm D.Dart := Function.Involutive.toPerm D.edge D.edge_edge
  have h2 : σ ^ 2 = 1 := by
    ext d
    simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact D.edge_edge d
  have hs : σ.support = Finset.univ := by
    ext d
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    exact D.edge_ne d
  have h := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ, card_dart] at h
  have h4 : Even (4 * D.numCrossings) := ⟨2 * D.numCrossings, by omega⟩
  exact (Nat.even_add.mp (even_iff_two_dvd.mpr h)).mp h4

/-- No diagram has exactly one end point. -/
theorem isEmpty_one_zero : IsEmpty (PD 1 0) :=
  ⟨fun D => by have := even_endPoints D; revert this; decide⟩

/-- No diagram has one end point on the bottom line and two on the top line. -/
theorem isEmpty_one_two : IsEmpty (PD 1 2) :=
  ⟨fun D => by have := even_endPoints D; revert this; decide⟩

/-- A code without end points and without crossings consists of closed curves only: it is the
code of as many disjoint closed curves as it has closed components without crossings.  So the
diagram of a single closed curve is the only code without end points and crossings that has one
component. -/
theorem eq_circles_of_numCrossings_eq_zero (D : PD 0 0) (h : D.numCrossings = 0) :
    D = circles D.loops := by
  obtain ⟨n, edge, h1, h2, ov, k, pl⟩ := D
  change n = 0 at h
  subst h
  have he : edge = Sum.map id Sum.swap := by
    funext d
    rcases d with x | x | x
    · exact x.1.elim0
    · exact x.elim0
    · exact x.elim0
  subst he
  have hov : ov = fun _ => false := funext fun c => c.elim0
  subst hov
  rfl

/-- The arc at the far end of an arc is the arc itself, so different darts start different
arcs. -/
theorem edge_injective (D : PD a b) : Function.Injective D.edge :=
  Function.Involutive.injective (f := D.edge) D.edge_edge

/-- In the diagram of vertical strands each bottom end point is joined to the top end point above
it. -/
theorem edge_strands (n : ℕ) (i : Fin n) :
    (strands n).edge (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr i) :=
  rfl

/-- At the crossing, the lower left end is joined to the left bottom end point and the upper
right end to the right top end point. -/
theorem edge_crossing (ov : Bool) :
    (crossing ov).edge (Sum.inr (Sum.inl 0)) = Sum.inl ((0 : Fin 1), (3 : ZMod 4)) ∧
      (crossing ov).edge (Sum.inr (Sum.inr 1)) = Sum.inl ((0 : Fin 1), (1 : ZMod 4)) := by
  revert ov; decide

/-- The arc of the curl that returns to the crossing joins the ends `0` and `1`. -/
theorem edge_curl (ov : Bool) :
    (curl ov).edge (Sum.inl ((0 : Fin 1), (0 : ZMod 4))) = Sum.inl ((0 : Fin 1), (1 : ZMod 4)) := by
  revert ov; decide

/-- The two arcs that exchange their places join the left bottom end point to the right top end
point and the right bottom end point to the left top one. -/
theorem swapEdge_bottom :
    swapEdge (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 1) ∧
      swapEdge (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inr 0) := by
  decide

/-! ### Strands through a crossing -/

/-- The end across the crossing from the end `1` is the end `3`, and from `0` it is `2`. -/
theorem opp_crossing (ov : Bool) :
    (crossing ov).opp ((0 : Fin 1), (1 : ZMod 4)) = ((0 : Fin 1), (3 : ZMod 4)) ∧
      (crossing ov).opp ((0 : Fin 1), (0 : ZMod 4)) = ((0 : Fin 1), (2 : ZMod 4)) := by
  revert ov; decide

/-- Crossing a crossing twice along a strand returns to the same end. -/
theorem opp_opp (D : PD a b) (x : D.Crossing × ZMod 4) : D.opp (D.opp x) = x := by
  obtain ⟨c, i⟩ := x
  have h : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  exact congrArg (Prod.mk c) (h i)

/-- The end across a crossing is a different end. -/
theorem opp_ne (D : PD a b) (x : D.Crossing × ZMod 4) : D.opp x ≠ x := by
  obtain ⟨c, i⟩ := x
  have h : ∀ i : ZMod 4, i + 2 ≠ i := by decide
  exact fun e => h i (congrArg Prod.snd e)

/-- The two ends of one strand at a crossing are both in front or both behind. -/
theorem isOver_opp (D : PD a b) (x : D.Crossing × ZMod 4) : D.isOver (D.opp x) = D.isOver x := by
  obtain ⟨c, i⟩ := x
  have h : ∀ (i : ZMod 4) (v : Bool),
      (decide (i + 2 = 1 ∨ i + 2 = 3) == v) = (decide (i = 1 ∨ i = 3) == v) := by decide
  exact h i (D.oddOver c)

/-- Neighbouring ends at a crossing lie on different strands: one is in front, the other
behind. -/
theorem isOver_succ (D : PD a b) (c : D.Crossing) (i : ZMod 4) :
    D.isOver (c, i + 1) = !D.isOver (c, i) := by
  have h : ∀ (i : ZMod 4) (v : Bool),
      (decide (i + 1 = 1 ∨ i + 1 = 3) == v) = !(decide (i = 1 ∨ i = 3) == v) := by decide
  exact h i (D.oddOver c)

/-- At the crossing with `ov = true` the strand through the ends `1` and `3` is in front; with
`ov = false` it is the strand through `0` and `2`. -/
theorem isOver_crossing :
    (crossing true).isOver ((0 : Fin 1), (1 : ZMod 4)) = true ∧
      (crossing true).isOver ((0 : Fin 1), (3 : ZMod 4)) = true ∧
      (crossing true).isOver ((0 : Fin 1), (0 : ZMod 4)) = false ∧
      (crossing false).isOver ((0 : Fin 1), (0 : ZMod 4)) = true ∧
      (crossing false).isOver ((0 : Fin 1), (2 : ZMod 4)) = true ∧
      (crossing false).isOver ((0 : Fin 1), (1 : ZMod 4)) = false := by
  decide

/-- In the diagram of a strand pushed over another, the left strand, which passes through the
end `3` of the lower crossing and the end `0` of the upper one, is in front at both. -/
theorem isOver_bigon :
    bigon.isOver ((0 : Fin 2), (3 : ZMod 4)) = true ∧
      bigon.isOver ((1 : Fin 2), (0 : ZMod 4)) = true ∧
      bigon.isOver ((0 : Fin 2), (0 : ZMod 4)) = false ∧
      bigon.isOver ((1 : Fin 2), (3 : ZMod 4)) = false := by
  decide

/-! ### Planar pairings -/

/-- The arcs of a diagram code are drawn in the strip. -/
theorem isPlanar_edge (D : PD a b) : IsPlanar D.edge :=
  D.planar

/-- The permutation of the darts along the arcs of a code exchanges the two ends of each arc. -/
theorem edgePerm_apply (D : PD a b) (d : D.Dart) : D.edgePerm d = D.edge d :=
  rfl

/-- Euler's formula for a diagram code drawn on the sphere, the region outside the strip being
contracted to a vertex: `V + F = E + 2 C`. -/
theorem euler (D : PD a b) :
    Diagram.numCycles (rotPerm D.numCrossings a b) +
        Diagram.numCycles (rotPerm D.numCrossings a b * D.edgePerm) =
      Diagram.numCycles D.edgePerm + 2 * numPieces D.edge := by
  obtain ⟨_, h⟩ := D.planar
  exact h

/-- The arcs of a crossing are drawn in the strip. -/
theorem isPlanar_crossingEdge : IsPlanar crossingEdge := by
  decide

/-- The arcs of a closed curve with one crossing beside a vertical strand, a diagram with two
connected pieces, are drawn in the strip. -/
theorem isPlanar_loopStrandEdge : IsPlanar loopStrandEdge := by
  decide

/-- The arcs of a crossing, of a curl, of two strands that cross twice and of the diagram of the
Hopf link are drawn in the strip. -/
theorem isPlanar_crossingEdge_curlEdge_bigonEdge_hopfEdge :
    IsPlanar crossingEdge ∧ IsPlanar curlEdge ∧ IsPlanar bigonEdge ∧ IsPlanar hopfEdge := by
  decide

/-- The arc of a cap, the arc of a cup, and two arcs from the bottom line to the top line with a
cup to their right are drawn in the strip. -/
theorem isPlanar_capEdge_cupEdge_arcsEdge :
    IsPlanar capEdge ∧ IsPlanar cupEdge ∧ IsPlanar arcsEdge := by
  decide

/-- Two arcs that exchange their places without a crossing are not drawn in the strip. -/
theorem not_isPlanar_swapEdge : ¬ IsPlanar swapEdge := by decide

/-- The arcs of a crossing whose lower ends are joined to the bottom end points in the wrong
order are not drawn in the strip: the order of the ends about a crossing and the order of the end
points on the boundary both matter. -/
theorem not_isPlanar_twistedEdge : ¬ IsPlanar twistedEdge := by decide

/-- No diagram code without crossings joins the left bottom end point to the right top end point
and the right bottom end point to the left top one: two strands that exchange their places
cross. -/
theorem not_edge_eq_swapEdge (D : PD 2 2) (h : D.numCrossings = 0) :
    ¬ (D.edge (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 1) ∧
      D.edge (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inr 0)) := by
  obtain ⟨n, edge, h1, h2, ov, k, pl⟩ := D
  change n = 0 at h
  subst h
  rintro ⟨e0, e1⟩
  have he : edge = swapEdge := by
    funext d
    rcases d with x | x | x
    · exact x.1.elim0
    · fin_cases x
      · exact e0
      · exact e1
    · fin_cases x
      · have := congrArg edge e1
        rw [h1] at this
        exact this.symm
      · have := congrArg edge e0
        rw [h1] at this
        exact this.symm
  subst he
  exact not_isPlanar_swapEdge pl

/-- A pairing that is not an involution is not planar: the definition asks for arcs. -/
theorem not_isPlanar_of_not_involutive {n : ℕ}
    (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))
    (h : ¬ ∀ d, edge (edge d) = d) : ¬ IsPlanar edge :=
  fun ⟨h', _⟩ => h h'

/-- The diagram of a crossing, drawn on the sphere, has two vertices (the crossing, and the
region outside the strip), four arcs and four faces, and is connected. -/
theorem counts_crossing (ov : Bool) :
    Diagram.numCycles (rotPerm 1 2 2) = 2 ∧
      Diagram.numCycles (crossing ov).edgePerm = 4 ∧
      Diagram.numCycles (rotPerm 1 2 2 * (crossing ov).edgePerm) = 4 ∧
      numPieces (crossing ov).edge = 1 := by
  revert ov; decide

/-- The diagram of the Hopf link has two vertices, four arcs and four faces, and is connected. -/
theorem counts_hopf :
    Diagram.numCycles (rotPerm 2 0 0) = 2 ∧
      Diagram.numCycles hopf.edgePerm = 4 ∧
      Diagram.numCycles (rotPerm 2 0 0 * hopf.edgePerm) = 4 ∧
      numPieces hopf.edge = 1 := by
  decide

/-- Two vertical strands, drawn on the sphere, are connected through the region outside the
strip, and cut the sphere into three faces. -/
theorem counts_strands_two :
    Diagram.numCycles (rotPerm 0 2 2) = 1 ∧
      Diagram.numCycles (rotPerm 0 2 2 * (strands 2).edgePerm) = 3 ∧
      numPieces (strands 2).edge = 1 := by
  decide

/-- The two arcs that exchange their places would bound a single face, so that `V + F = 2` and
`E + 2 C = 4`. -/
theorem counts_swapEdge :
    Diagram.numCycles (rotPerm 0 2 2) = 1 ∧
      Diagram.numCycles (Function.Involutive.toPerm swapEdge swapEdge_swapEdge) = 2 ∧
      Diagram.numCycles
        (rotPerm 0 2 2 * Function.Involutive.toPerm swapEdge swapEdge_swapEdge) = 1 ∧
      numPieces swapEdge = 1 := by
  decide

/-- A closed curve with one crossing beside a vertical strand is a diagram code with two
connected pieces: drawn on the sphere it has two vertices, three arcs and five faces, and
`2 + 5 = 3 + 2 * 2`.  The count `V + F = E + 2` of a connected diagram fails for it. -/
theorem counts_loopStrand :
    Diagram.numCycles (rotPerm 1 1 1) = 2 ∧
      Diagram.numCycles loopStrand.edgePerm = 3 ∧
      Diagram.numCycles (rotPerm 1 1 1 * loopStrand.edgePerm) = 5 ∧
      numPieces loopStrand.edge = 2 := by
  decide

/-- A closed curve with one crossing beside two arcs that exchange their places is not drawn in
the strip.  The wiring has two connected pieces, two vertices, four arcs and four faces, so that
`V + F = E + 2` holds for it: the number of pieces has to enter Euler's formula. -/
theorem counts_loopSwapEdge :
    Diagram.numCycles (rotPerm 1 2 2) = 2 ∧
      Diagram.numCycles (Function.Involutive.toPerm loopSwapEdge loopSwapEdge_loopSwapEdge) = 4 ∧
      Diagram.numCycles
        (rotPerm 1 2 2 * Function.Involutive.toPerm loopSwapEdge loopSwapEdge_loopSwapEdge) = 4 ∧
      numPieces loopSwapEdge = 2 ∧ ¬ IsPlanar loopSwapEdge := by
  decide

/-- The braid of three strands with three crossings is a wiring of three crossings, of four ends
each, and six end points: eighteen darts, joined in pairs by nine arcs.  Drawn on the sphere it
has four vertices (the crossings, and the region outside the strip) and seven faces, so that
`V + F = E + 2`. -/
theorem counts_braid :
    braid.numCrossings = 3 ∧ Fintype.card braid.Dart = 18 ∧
      Diagram.numCycles braid.edgePerm = 9 ∧
      Diagram.numCycles (rotPerm 3 3 3) = 4 ∧
      Diagram.numCycles (rotPerm 3 3 3 * braid.edgePerm) = 7 := by
  refine ⟨rfl, (card_dart braid).trans rfl, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The arcs of the virtual Hopf link are a wiring of one crossing that no diagram in the plane
has.  The wiring has one vertex, two arcs and one face and is connected, so that the closed
surface on which it can be drawn is a torus: `V + F = E + 2 - 2` in place of `V + F = E + 2`. -/
theorem counts_virtualHopfEdge :
    Diagram.numCycles (rotPerm 1 0 0) = 1 ∧
      Diagram.numCycles
        (Function.Involutive.toPerm virtualHopfEdge virtualHopfEdge_virtualHopfEdge) = 2 ∧
      Diagram.numCycles (rotPerm 1 0 0 *
        Function.Involutive.toPerm virtualHopfEdge virtualHopfEdge_virtualHopfEdge) = 1 ∧
      numPieces virtualHopfEdge = 1 ∧ ¬ IsPlanar virtualHopfEdge := by
  decide

section Pieces

variable {n : ℕ}
  (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))

/-- After as many steps as there are darts, one more step along an arc or about a vertex reaches
no new dart. -/
theorem reachStep_iterate_card (d : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :
    reachStep edge ((reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d}) =
      (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} := by
  have key : ∀ k : ℕ, k + 1 ≤ ((reachStep edge)^[k] {d}).card ∨
      (reachStep edge)^[k + 1] {d} = (reachStep edge)^[k] {d} := by
    intro k
    induction k with
    | zero => exact Or.inl (by simp)
    | succ k ih =>
      rcases ih with h | h
      · by_cases hs : (reachStep edge)^[k + 1 + 1] {d} = (reachStep edge)^[k + 1] {d}
        · exact Or.inr hs
        · refine Or.inl ?_
          have hsub : (reachStep edge)^[k] {d} ⊂ (reachStep edge)^[k + 1] {d} := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun he => hs ?_⟩
            · rw [Function.iterate_succ_apply']
              exact Finset.subset_union_left
            · rw [Function.iterate_succ_apply', ← he,
                ← Function.iterate_succ_apply' (reachStep edge)]
              exact he.symm
          have := Finset.card_lt_card hsub
          omega
      · refine Or.inr ?_
        rw [Function.iterate_succ_apply', h, ← Function.iterate_succ_apply' (reachStep edge)]
        exact h
  rcases key (Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))) with h | h
  · have := Finset.card_le_univ
      ((reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d})
    omega
  · rw [← Function.iterate_succ_apply' (reachStep edge), h]

variable (hedge : ∀ d, edge (edge d) = d)

/-- The darts that `numPieces` reaches from a dart `d` are the darts joined to `d` by a chain of
arcs and of turns about the vertices: those related to `d` by the equivalence relation generated
by lying on one cycle of the turn and being the two ends of an arc. -/
theorem mem_iterate_reachStep_iff (d e : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :
    e ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} ↔
      (Equiv.Perm.SameCycle.setoid (rotPerm n a b) ⊔
        Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm edge hedge)) d e := by
  constructor
  · have key : ∀ (m : ℕ) (e : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
        e ∈ (reachStep edge)^[m] {d} →
        (Equiv.Perm.SameCycle.setoid (rotPerm n a b) ⊔
          Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm edge hedge)) d e := by
      intro m
      induction m with
      | zero =>
        intro e h
        rw [Function.iterate_zero, id, Finset.mem_singleton] at h
        subst h
        exact Setoid.refl' _ _
      | succ m ih =>
        intro e h
        rw [Function.iterate_succ_apply'] at h
        unfold reachStep at h
        simp only [Finset.mem_union, Finset.mem_image] at h
        rcases h with h | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact ih e h
        · exact Setoid.trans' _ (ih x hx)
            ((le_sup_left : Equiv.Perm.SameCycle.setoid (rotPerm n a b) ≤ _) ⟨1, rfl⟩)
        · exact Setoid.trans' _ (ih x hx)
            ((le_sup_right : Equiv.Perm.SameCycle.setoid
              (Function.Involutive.toPerm edge hedge) ≤ _) ⟨1, rfl⟩)
    exact key _ e
  · intro h
    have hstep : ∀ x,
        x ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} →
        rotPerm n a b x ∈
            (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} ∧
          Function.Involutive.toPerm edge hedge x ∈
            (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} := by
      intro x hx
      rw [← reachStep_iterate_card edge d]
      unfold reachStep
      exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
    have hpow : ∀ (g : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))),
        (∀ x, x ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} →
          g x ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d}) →
        ∀ x y, g.SameCycle x y →
          x ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} →
          y ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} := by
      intro g hg x y hxy hx
      obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hg _ (ih ⟨i, rfl⟩)
    have hiff : ∀ x y, (Equiv.Perm.SameCycle.setoid (rotPerm n a b) ⊔
        Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm edge hedge)) x y →
        (x ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d} ↔
          y ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d}) := by
      intro x y hxy
      rw [Setoid.sup_eq_eqvGen] at hxy
      induction hxy with
      | rel x y hr =>
        rcases hr with hr | hr
        · exact ⟨hpow _ (fun z hz => (hstep z hz).1) x y hr,
            hpow _ (fun z hz => (hstep z hz).1) y x hr.symm⟩
        · exact ⟨hpow _ (fun z hz => (hstep z hz).2) x y hr,
            hpow _ (fun z hz => (hstep z hz).2) y x hr.symm⟩
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    refine (hiff d e h).1 ?_
    have : ∀ m : ℕ, d ∈ (reachStep edge)^[m] {d} := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact Finset.mem_union_left _ ih
    exact this _

/-- The number of connected pieces is the number of classes of darts under the equivalence
relation generated by lying on one cycle of the turn about the vertices and being the two ends
of an arc. -/
theorem numPieces_eq_card_quotient :
    numPieces edge = Nat.card (Quotient
      (Equiv.Perm.SameCycle.setoid (rotPerm n a b) ⊔
        Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm edge hedge))) := by
  classical
  let f : Quotient (Equiv.Perm.SameCycle.setoid (rotPerm n a b) ⊔
      Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm edge hedge)) →
      Finset ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) := fun q =>
    Quotient.liftOn' q
      (fun d => (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d}) (by
      intro x y hxy
      ext z
      rw [mem_iterate_reachStep_iff edge hedge, mem_iterate_reachStep_iff edge hedge]
      exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ hxy) h, fun h => Setoid.trans' _ hxy h⟩)
  have hf : Function.Injective f := by
    intro q q' h
    induction q using Quotient.inductionOn' with
    | h x =>
      induction q' using Quotient.inductionOn' with
      | h y =>
        apply Quotient.sound'
        have hy : y ∈ (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {y} :=
          (mem_iterate_reachStep_iff edge hedge y y).2 (Setoid.refl' _ _)
        have h' : (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {x} =
            (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {y} := h
        rw [← h'] at hy
        exact (mem_iterate_reachStep_iff edge hedge x y).1 hy
  have himage : (Finset.univ.image fun d =>
      (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d}) =
      Finset.univ.image f := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Quotient.mk'' x, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn' with
      | h x => exact ⟨x, rfl⟩
  rw [numPieces, himage, Finset.card_image_of_injective _ hf, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- An involution with a fixed point has more orbits than half the number of points. -/
theorem card_lt_two_mul_card_quotient {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α)
    (hg : ∀ x, g (g x) = x) {x₀ : α} (h₀ : g x₀ = x₀) :
    Fintype.card α < 2 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g)) := by
  classical
  have hclass : ∀ x y, g.SameCycle x y → y = x ∨ y = g x := by
    intro x y hxy
    obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih ⟨i, rfl⟩ with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (hg x)
  rw [← Finset.card_univ, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
    Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (Equiv.Perm.SameCycle.setoid g))
      (t := Finset.univ) fun _ _ => Finset.mem_univ _, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_lt_sum ?_ ⟨Quotient.mk _ x₀, Finset.mem_univ _, ?_⟩
  · intro q _
    induction q using Quotient.inductionOn with
    | _ x =>
      refine le_trans (Finset.card_le_card (t := {x, g x}) fun y hy => ?_) Finset.card_le_two
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact hclass x y (Quotient.exact (Finset.mem_filter.1 hy).2).symm
  · refine lt_of_le_of_lt (Finset.card_le_card (t := {x₀}) fun y hy => ?_) (by simp)
    rcases hclass x₀ y (Quotient.exact (Finset.mem_filter.1 hy).2).symm with h | h
    · exact Finset.mem_singleton.2 h
    · exact Finset.mem_singleton.2 (h.trans h₀)

include hedge in
/-- Euler's formula leaves no room for an arc with one end: a pairing that is drawn in the strip
fixes no dart.  With `N` darts of which `f` are fixed there are `(N + f) / 2` arcs, and the genus
inequality bounds `V + F` by `E + 2 C - f`.  So `TangleB.PD.IsPlanar` holds of matchings only,
and `TangleB.PD.edge_ne` is a consequence of `TangleB.PD.planar`. -/
theorem isPlanar_edge_ne (h : IsPlanar edge) (d : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :
    edge d ≠ d := by
  intro hd
  obtain ⟨_, he⟩ := h
  have hgenus := Equiv.Perm.card_cycles_add_le (rotPerm n a b)
    (Function.Involutive.toPerm edge hedge)
  have hfix := card_lt_two_mul_card_quotient (Function.Involutive.toPerm edge hedge) hedge
    (x₀ := d) hd
  rw [numPieces_eq_card_quotient edge hedge] at he
  simp only [Diagram.numCycles, ← Nat.card_eq_fintype_card] at he hfix
  omega

end Pieces

/-- An edge map that leaves some dart fixed is not planar, whether or not it is an involution. -/
theorem not_isPlanar_of_edge_eq_self {n : ℕ}
    (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))
    {d : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)} (h : edge d = d) : ¬ IsPlanar edge :=
  fun hp => isPlanar_edge_ne edge hp.1 hp d h

/-- Four loose ends at one crossing, a loose end point on each of the two lines and the crossing
whose four ends are joined in pairs beside a loose end point: none of these wirings with fixed
darts is drawn in the strip. -/
theorem not_isPlanar_loose_ends :
    ¬ IsPlanar (n := 1) (a := 0) (b := 0) id ∧ ¬ IsPlanar (n := 0) (a := 1) (b := 1) id ∧
      ¬ IsPlanar (n := 1) (a := 1) (b := 0) (Sum.map (fun x => (x.1, 1 - x.2)) id) := by
  decide

/-- The connected components of a diagram without end points are its connected pieces and its
closed components without crossings.  The number of crossings plus the number of connected
components is one only for the diagram of a single closed curve: this is the only diagram of
crossing measure zero, the crossing measure being the number of crossings plus the number of
connected components minus one. -/
theorem crossingMeasure_eq_zero_iff (D : PD 0 0) :
    D.numCrossings + numPieces D.edge + D.loops = 1 ↔ D = circles 1 := by
  constructor
  · intro h
    have h0 : D.numCrossings = 0 := by
      by_contra hne
      have hpos : 0 < D.numCrossings := Nat.pos_of_ne_zero hne
      have hp : 0 < numPieces D.edge := by
        rw [numPieces, Finset.card_pos]
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl (⟨0, hpos⟩, 0)))⟩
      omega
    have hD := eq_circles_of_numCrossings_eq_zero D h0
    have hp : numPieces D.edge = 0 := by
      rw [hD, numPieces, Finset.card_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty_iff]
      exact ⟨fun d => by
        rcases d with x | x | x
        · exact x.1.elim0
        · exact x.elim0
        · exact x.elim0⟩
    have hl : D.loops = 1 := by omega
    rw [hD, hl]
  · rintro rfl
    decide

/-- The crossing measure of the diagram of the Hopf link, which has two crossings and is
connected, is `2`, and so is that of three disjoint closed curves. -/
theorem crossingMeasure_hopf_circles :
    hopf.numCrossings + numPieces hopf.edge + hopf.loops - 1 = 2 ∧
      (circles 3).numCrossings + numPieces (circles 3).edge + (circles 3).loops - 1 = 2 := by
  decide

/-- The end points follow each other clockwise about the region outside the strip: from the
right bottom end point of four to the left bottom one, and on to the left top one. -/
theorem rotPerm_endPoints (n : ℕ) :
    rotPerm n 2 2 (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inl 0) ∧
      rotPerm n 2 2 (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 0) ∧
      rotPerm n 2 2 (Sum.inr (Sum.inr 0)) = Sum.inr (Sum.inr 1) ∧
      rotPerm n 2 2 (Sum.inr (Sum.inr 1)) = Sum.inr (Sum.inl 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

/-- About a crossing the turn goes from each end to the next one counterclockwise. -/
theorem rotPerm_inl (n : ℕ) (c : Fin n) (i : ZMod 4) :
    rotPerm n a b (Sum.inl (c, i)) = Sum.inl (c, i + 1) := by
  have h : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide
  exact congrArg (fun j => Sum.inl (c, j)) (h i)

/-- Planarity does not depend on the names of the ends at the crossings: the crossings may be
numbered in another order, and the counterclockwise list of the four ends at each crossing may
start at any of them. -/
theorem isPlanar_renamed_iff {n : ℕ}
    {edge edge' : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)}
    (f : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))) (σ : Fin n → Fin n) (r : Fin n → ZMod 4)
    (hl : ∀ c i, f (Sum.inl (c, i)) = Sum.inl (σ c, i + r c)) (hr : ∀ p, f (Sum.inr p) = Sum.inr p)
    (h : ∀ d, edge' (f d) = f (edge d)) : IsPlanar edge' ↔ IsPlanar edge := by
  have hrot : ∀ d, rotPerm n a b (f d) = f (rotPerm n a b d) := by
    rintro (⟨c, i⟩ | p)
    · rw [hl, rotPerm_inl, rotPerm_inl, hl, add_right_comm]
    · rw [hr]
      exact (hr _).symm
  have hcyc : ∀ g g' : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)),
      (∀ d, g' (f d) = f (g d)) → Diagram.numCycles g' = Diagram.numCycles g := by
    intro g g' hg
    obtain rfl : g' = f * g * f⁻¹ := Equiv.ext fun d => by simpa using hg (f⁻¹ d)
    simp only [Diagram.numCycles, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Quotient.congr f⁻¹ fun _ _ => Equiv.Perm.sameCycle_conj)
  have hpieces : numPieces edge' = numPieces edge := by
    have hiter : ∀ (k : ℕ) (d),
        (reachStep edge')^[k] {f d} = ((reachStep edge)^[k] {d}).image f := by
      intro k d
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp only [reachStep, Finset.image_union, Finset.image_image, Function.comp_def, hrot, h]
    refine Eq.trans (congrArg Finset.card ?_)
      (Finset.card_image_of_injective _ (Finset.image_injective f.injective))
    ext S
    rw [Finset.image_image, Finset.mem_image, Finset.mem_image, f.surjective.exists]
    simp only [Finset.mem_univ, true_and, hiter, Function.comp_apply]
  have hinv : (∀ d, edge' (edge' d) = d) ↔ ∀ d, edge (edge d) = d :=
    f.surjective.forall.trans (by simp only [h, f.injective.eq_iff])
  have key : ∀ H' H, (Diagram.numCycles (rotPerm n a b) +
        Diagram.numCycles (rotPerm n a b * Function.Involutive.toPerm edge' H') =
      Diagram.numCycles (Function.Involutive.toPerm edge' H') + 2 * numPieces edge') ↔
      (Diagram.numCycles (rotPerm n a b) +
        Diagram.numCycles (rotPerm n a b * Function.Involutive.toPerm edge H) =
      Diagram.numCycles (Function.Involutive.toPerm edge H) + 2 * numPieces edge) := fun H' H => by
    rw [hpieces, hcyc (Function.Involutive.toPerm edge H) (Function.Involutive.toPerm edge' H') h,
      hcyc (rotPerm n a b * Function.Involutive.toPerm edge H)
        (rotPerm n a b * Function.Involutive.toPerm edge' H')
        fun d => (congrArg _ (h d)).trans (hrot _)]
  exact ⟨fun ⟨H, e⟩ => ⟨hinv.1 H, (key _ _).1 e⟩, fun ⟨H, e⟩ => ⟨hinv.2 H, (key _ _).2 e⟩⟩

/-- The strand in front at the crossings and the closed components without crossings of a
diagram code may be changed at will: they do not enter the condition on the arcs. -/
theorem exists_oddOver_loops (D : PD a b) (f : D.Crossing → Bool) (k : ℕ) :
    ∃ D' : PD a b, D'.numCrossings = D.numCrossings ∧ HEq D'.edge D.edge ∧ HEq D'.oddOver f ∧
      D'.loops = k :=
  ⟨{ D with oddOver := f, loops := k }, rfl, HEq.rfl, HEq.rfl, rfl⟩

/-! ### Orientations -/

/-- In an oriented diagram exactly half of the darts are directed away from their crossing or end
point. -/
theorem two_mul_card_out (D : PD a b) (o : D.Orientation) :
    2 * (Finset.univ.filter fun d => o.out d = true).card = 4 * D.numCrossings + (a + b) := by
  classical
  have h1 : (Finset.univ.filter fun d => o.out d = true).card =
      (Finset.univ.filter fun d => ¬ o.out d = true).card := by
    refine Finset.card_bij (fun d _ => D.edge d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [o.out_edge, hd]
      simp
    · intro d _ d' _ h
      exact edge_injective D h
    · intro d hd
      refine ⟨D.edge d, ?_, D.edge_edge d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [o.out_edge]
      simpa using hd
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Dart))
    (fun d => o.out d = true)
  rw [Finset.card_univ, card_dart] at h2
  omega

/-- In an oriented diagram exactly two of the four ends at each crossing are directed away from
the crossing, so half of the ends at crossings are. -/
theorem card_out_inl (D : PD a b) (o : D.Orientation) :
    (Finset.univ.filter fun x : D.Crossing × ZMod 4 => o.out (Sum.inl x) = true).card =
      2 * D.numCrossings := by
  classical
  have h1 : (Finset.univ.filter fun x : D.Crossing × ZMod 4 => o.out (Sum.inl x) = true).card =
      (Finset.univ.filter fun x : D.Crossing × ZMod 4 => ¬ o.out (Sum.inl x) = true).card := by
    refine Finset.card_bij (fun x _ => D.opp x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [o.out_opp, hx]
      simp
    · intro x _ x' _ h
      have := congrArg D.opp h
      rwa [opp_opp, opp_opp] at this
    · intro x hx
      refine ⟨D.opp x, ?_, opp_opp D x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [o.out_opp]
      simpa using hx
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (D.Crossing × ZMod 4))) (fun x => o.out (Sum.inl x) = true)
  have hc : Fintype.card (D.Crossing × ZMod 4) = 4 * D.numCrossings := by
    simp [Crossing, Fintype.card_prod, ZMod.card, Nat.mul_comm]
  rw [Finset.card_univ, hc] at h2
  omega

/-- A strand that enters an oriented diagram leaves it: exactly half of the end points are
starting points of strands. -/
theorem two_mul_card_out_endPoints (D : PD a b) (o : D.Orientation) :
    2 * (Finset.univ.filter fun p : Fin a ⊕ Fin b => o.out (Sum.inr p) = true).card = a + b := by
  classical
  have h1 := two_mul_card_out D o
  have h2 := card_out_inl D o
  have h3 : (Finset.univ.filter fun d : D.Dart => o.out d = true).card =
      (Finset.univ.filter fun x : D.Crossing × ZMod 4 => o.out (Sum.inl x) = true).card +
        (Finset.univ.filter fun p : Fin a ⊕ Fin b => o.out (Sum.inr p) = true).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_sum_type _
  omega

/-- Give an end point of an oriented diagram the sign `1` if the strand is directed upwards there
and `-1` if it is directed downwards.  Then the signs on the bottom line and the signs on the top
line have the same sum. -/
theorem sum_sign_bottom_eq_sum_sign_top (D : PD a b) (o : D.Orientation) :
    ∑ i : Fin a, (if o.out (Sum.inr (Sum.inl i)) = true then (1 : ℤ) else -1) =
      ∑ j : Fin b, (if o.out (Sum.inr (Sum.inr j)) = true then (-1 : ℤ) else 1) := by
  classical
  have h := two_mul_card_out_endPoints D o
  have h3 : (Finset.univ.filter fun p : Fin a ⊕ Fin b => o.out (Sum.inr p) = true).card =
      (Finset.univ.filter fun i : Fin a => o.out (Sum.inr (Sum.inl i)) = true).card +
        (Finset.univ.filter fun j : Fin b => o.out (Sum.inr (Sum.inr j)) = true).card := by
    simp only [Finset.card_filter]
    exact Fintype.sum_sum_type _
  have ha : ∑ i : Fin a, (if o.out (Sum.inr (Sum.inl i)) = true then (1 : ℤ) else -1) =
      2 * ((Finset.univ.filter fun i : Fin a => o.out (Sum.inr (Sum.inl i)) = true).card : ℤ) -
        a := by
    have e : ∀ i : Fin a, (if o.out (Sum.inr (Sum.inl i)) = true then (1 : ℤ) else -1) =
        2 * (if o.out (Sum.inr (Sum.inl i)) = true then (1 : ℤ) else 0) - 1 := by
      intro i; split_ifs <;> norm_num
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have hb : ∑ j : Fin b, (if o.out (Sum.inr (Sum.inr j)) = true then (-1 : ℤ) else 1) =
      b - 2 * ((Finset.univ.filter fun j : Fin b => o.out (Sum.inr (Sum.inr j)) = true).card :
        ℤ) := by
    have e : ∀ j : Fin b, (if o.out (Sum.inr (Sum.inr j)) = true then (-1 : ℤ) else 1) =
        1 - 2 * (if o.out (Sum.inr (Sum.inr j)) = true then (1 : ℤ) else 0) := by
      intro j; split_ifs <;> norm_num
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [ha, hb]
  omega

/-- The diagram of two arcs and a cup, with its first arc directed upwards, its second arc
downwards and its cup from left to right, has the signs `1, -1` on the bottom line and
`1, -1, -1, 1` on the top line: a strand starts at the left bottom end point and at the second and
third top end points. -/
theorem out_arcsOrient :
    (List.ofFn fun i : Fin 2 => arcsOrient.out (Sum.inr (Sum.inl i))) = [true, false] ∧
      (List.ofFn fun j : Fin 4 => arcsOrient.out (Sum.inr (Sum.inr j))) =
        [false, true, true, false] := by
  decide

/-- The two strands at the crossing can be directed independently: every choice of directions at
the two bottom end points belongs to an orientation. -/
theorem exists_orientation_crossing (ov u v : Bool) :
    ∃ o : (crossing ov).Orientation,
      o.out (Sum.inr (Sum.inl 0)) = u ∧ o.out (Sum.inr (Sum.inl 1)) = v := by
  refine ⟨⟨fun d => match d with
    | Sum.inl (_, 0) => !v
    | Sum.inl (_, 1) => u
    | Sum.inl (_, 2) => v
    | Sum.inl (_, 3) => !u
    | Sum.inr (Sum.inl 0) => u
    | Sum.inr (Sum.inl 1) => v
    | Sum.inr (Sum.inr 0) => !v
    | Sum.inr (Sum.inr 1) => !u, ?_, ?_, fun i => i.elim0⟩, rfl, rfl⟩
  · revert ov u v; decide
  · revert ov u v; decide

/-- The direction of an oriented strand at the far end of the crossing: the strand that starts at
the left bottom end point of the crossing ends at the right top end point, and the strand that
starts at the right bottom end point ends at the left top one. -/
theorem out_crossing_top (ov : Bool) (o : (crossing ov).Orientation) :
    o.out (Sum.inr (Sum.inr 1)) = !o.out (Sum.inr (Sum.inl 0)) ∧
      o.out (Sum.inr (Sum.inr 0)) = !o.out (Sum.inr (Sum.inl 1)) := by
  have h1 : o.out (Sum.inl (0, 3)) = !o.out (Sum.inr (Sum.inl 0)) :=
    o.out_edge (Sum.inr (Sum.inl 0))
  have h2 : o.out (Sum.inl (0, 1)) = !o.out (Sum.inl (0, 3)) := o.out_opp (0, 3)
  have h3 : o.out (Sum.inr (Sum.inr 1)) = !o.out (Sum.inl (0, 1)) := o.out_edge (Sum.inl (0, 1))
  have h4 : o.out (Sum.inl (0, 0)) = !o.out (Sum.inr (Sum.inl 1)) :=
    o.out_edge (Sum.inr (Sum.inl 1))
  have h5 : o.out (Sum.inl (0, 2)) = !o.out (Sum.inl (0, 0)) := o.out_opp (0, 0)
  have h6 : o.out (Sum.inr (Sum.inr 0)) = !o.out (Sum.inl (0, 2)) := o.out_edge (Sum.inl (0, 2))
  rw [h3, h2, h1, h6, h5, h4]
  simp

/-- No orientation of the crossing has a strand starting both at the left bottom end point and at
the right top end point: these are the two ends of one strand. -/
theorem not_exists_orientation_crossing (ov : Bool) :
    ¬ ∃ o : (crossing ov).Orientation,
      o.out (Sum.inr (Sum.inl 0)) = true ∧ o.out (Sum.inr (Sum.inr 1)) = true := by
  rintro ⟨o, h0, h1⟩
  rw [(out_crossing_top ov o).1, h0] at h1
  exact absurd h1 (by decide)

/-- An oriented curl is one strand: it starts at one of its two end points and ends at the
other, whatever happens at the crossing. -/
theorem out_curl_top (ov : Bool) (o : (curl ov).Orientation) :
    o.out (Sum.inr (Sum.inr 0)) = !o.out (Sum.inr (Sum.inl 0)) := by
  have h1 : o.out (Sum.inl (0, 3)) = !o.out (Sum.inr (Sum.inl 0)) :=
    o.out_edge (Sum.inr (Sum.inl 0))
  have h2 : o.out (Sum.inl (0, 1)) = !o.out (Sum.inl (0, 3)) := o.out_opp (0, 3)
  have h3 : o.out (Sum.inl (0, 0)) = !o.out (Sum.inl (0, 1)) := o.out_edge (Sum.inl (0, 1))
  have h4 : o.out (Sum.inl (0, 2)) = !o.out (Sum.inl (0, 0)) := o.out_opp (0, 0)
  have h5 : o.out (Sum.inr (Sum.inr 0)) = !o.out (Sum.inl (0, 2)) := o.out_edge (Sum.inl (0, 2))
  rw [h5, h4, h3, h2, h1]
  simp

/-- The curl can be directed upwards. -/
theorem exists_orientation_curl (ov u : Bool) :
    ∃ o : (curl ov).Orientation, o.out (Sum.inr (Sum.inl 0)) = u := by
  refine ⟨⟨fun d => match d with
    | Sum.inl (_, 0) => !u
    | Sum.inl (_, 1) => u
    | Sum.inl (_, 2) => u
    | Sum.inl (_, 3) => !u
    | Sum.inr (Sum.inl 0) => u
    | Sum.inr (Sum.inr 0) => !u, ?_, ?_, fun i => i.elim0⟩, rfl⟩
  · revert ov u; decide
  · revert ov u; decide

/-- Vertical strands can be directed independently of each other. -/
theorem exists_orientation_strands (n : ℕ) (f : Fin n → Bool) :
    ∃ o : (strands n).Orientation, ∀ i, o.out (Sum.inr (Sum.inl i)) = f i := by
  refine ⟨⟨fun d => match d with
    | Sum.inl x => x.1.elim0
    | Sum.inr (Sum.inl i) => f i
    | Sum.inr (Sum.inr i) => !f i, ?_, fun x => x.1.elim0, fun i => i.elim0⟩, fun i => rfl⟩
  rintro (x | i | i)
  · exact x.1.elim0
  · rfl
  · exact (Bool.not_not (f i)).symm

/-- A closed curve without crossings has two orientations, told apart by `loopDir`. -/
theorem exists_orientation_circles (u : Bool) :
    ∃ o : (circles 1).Orientation, o.loopDir 0 = u :=
  ⟨⟨fun _ => true, by rintro (x | x | x) <;> first | exact x.1.elim0 | exact x.elim0,
    fun x => x.1.elim0, fun _ => u⟩, rfl⟩

/-! ### Diagrams without end points are link diagrams -/

/-- The codes of link diagrams are exactly the codes of tangle diagrams without end points. -/
theorem ofLinkCode_bijective : Function.Bijective (ofLinkCode : Diagram.PD → PD 0 0) :=
  ⟨Function.LeftInverse.injective toLinkCode_ofLinkCode,
    Function.RightInverse.surjective ofLinkCode_toLinkCode⟩

/-- The arcs of a link diagram code are planar as arcs of a tangle diagram without end points:
the two notions of planarity agree on link diagrams. -/
theorem isPlanar_ofLinkCode_edge (D : Diagram.PD) : IsPlanar (ofLinkCode D).edge :=
  (ofLinkCode D).planar

/-- No link diagram code with one crossing joins each end at the crossing to the opposite end,
as the diagram of the virtual Hopf link does. -/
theorem edge_ne_virtualHopfEdge (D : PD 0 0) (h : D.numCrossings = 1) :
    ¬ ∀ i : ZMod 4, D.edge (Sum.inl (⟨0, by omega⟩, i)) = Sum.inl (⟨0, by omega⟩, i + 2) := by
  obtain ⟨n, edge, h1, h2, ov, k, pl⟩ := D
  change n = 1 at h
  subst h
  intro he
  have he' : edge = virtualHopfEdge := by
    funext d
    rcases d with ⟨c, i⟩ | x | x
    · have hc : c = 0 := Subsingleton.elim _ _
      subst hc
      exact he i
    · exact x.elim0
    · exact x.elim0
  subst he'
  exact counts_virtualHopfEdge.2.2.2.2 pl

/-- The orientations of a diagram without end points are exactly the orientations of its link
diagram code. -/
theorem orientation_toLinkCode_bijective (D : PD 0 0) :
    Function.Bijective fun o : D.Orientation => o.toLinkCode :=
  Orientation.toLinkCode_bijective D

/-- The link diagram code of the example diagram of the Hopf link is a diagram of a link with two
components, and with the two components directed upwards both crossings are positive. -/
theorem toLinkCode_hopf :
    hopf.toLinkCode.numComponentsB = 2 ∧
      ∀ c, hopf.toLinkCode.sign hopfUp.toLinkCode c = 1 := by
  decide

end PD

end TangleB
