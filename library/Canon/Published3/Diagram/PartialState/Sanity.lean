/-
Tests for the states of a link diagram that keep some of the crossings.
-/
import Canon.Published3.Diagram.PartialState
import Canon.Diagram.Circle
import Canon.Diagram.Component
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Links3.Diagram.PartialResolution

/-!
# Tests for `Published3.PartialState`

* The state that keeps all crossings leaves the diagram itself: its components, orientations and
  writhe are those of the diagram.
* A state that smooths all crossings has the circles of this smoothing as components and writhe `0`.
* The state that smooths a single crossing leaves the diagram with this crossing resolved.
* A state given as a partial resolution has as many components as `numResolvedComponents` counts.
* Every state has an orientation.
* Smoothing one crossing of the left trefoil along the orientation leaves a Hopf link with the two
  remaining signs; the other smoothing leaves an unknot with two crossings of the other sign.
-/

namespace Published3

namespace PartialState

open Diagram

variable {D : PD}

/-- There are three choices at every crossing. -/
theorem card_eq (D : PD) : Fintype.card (PartialState D) = 3 ^ Fintype.card D.Crossing :=
  Fintype.card_fun

/-- At a crossing that is kept, the strand runs on to the opposite end. -/
theorem connect_of_eq_none (s : PartialState D) {d : D.Dart} (h : s d.1 = none) :
    s.connect d = D.opp d := by
  rw [connect, h, Option.elim_none]

/-- At a crossing that is smoothed, an end is connected with its partner in the smoothing. -/
theorem connect_of_eq_some (s : PartialState D) {d : D.Dart} {b : Bool} (h : s d.1 = some b) :
    s.connect d = D.smooth (fun _ => b) d := by
  rw [connect, h, Option.elim_some]

/-! ### All crossings kept -/

/-- Two ends of strands lie on one component of a state exactly if arcs and the ways through the
crossings that the state prescribes lead from one to the other. -/
theorem componentOf_eq_iff (s : PartialState D) (d d' : D.Dart) :
    s.componentOf d = s.componentOf d' ↔
      Relation.EqvGen (fun x y => y = D.edge x ∨ y = s.connect x) d d' :=
  Sum.inl_injective.eq_iff.trans Quotient.eq

/-- **The components of the diagram**: when all crossings are kept, two ends of strands lie on one
component of the state exactly if they lie on one component of the link. -/
theorem componentOf_keepAll_eq_iff (d d' : D.Dart) :
    componentOf (D := D) (fun _ => none) d = componentOf (D := D) (fun _ => none) d' ↔
      D.componentOf d = D.componentOf d' := by
  rw [componentOf_eq_iff, D.componentOf_eq_iff_rel]
  exact Iff.rfl

/-- The components of the state that keeps all crossings are the components of the link. -/
def keepAllComponent (D : PD) : Component (D := D) (fun _ => none) ≃ D.Component :=
  Equiv.refl _

/-- When all crossings are kept, the state has as many components as the link. -/
theorem card_component_keepAll (D : PD) :
    Fintype.card (Component (D := D) fun _ => none) = D.numComponentsB := by
  rw [← D.card_component]
  exact Fintype.card_congr (keepAllComponent D)

/-- When all crossings are kept, an orientation of the state is an orientation of the diagram. -/
def keepAllOrientation (D : PD) : Orientation (D := D) (fun _ => none) ≃ D.Orientation where
  toFun o := ⟨o.out, o.out_edge, o.out_connect, o.loopDir⟩
  invFun o := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The writhe of the diagram** is the writhe of the state that keeps all crossings. -/
theorem writhe_keepAll (o : D.Orientation) :
    writhe (D := D) (fun _ => none) ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ = D.writhe o := by
  unfold writhe PD.writhe
  rw [Finset.filter_true_of_mem fun _ _ => rfl]
  rfl

/-- Values: the left trefoil has writhe `-3`, the right one `3`. -/
theorem writhe_keepAll_trefoil :
    writhe (D := Example.trefoilLeft) (fun _ => none)
        ⟨Example.trefoilLeftOrientation.out, Example.trefoilLeftOrientation.out_edge,
          Example.trefoilLeftOrientation.out_opp, Example.trefoilLeftOrientation.loopDir⟩ = -3 ∧
      writhe (D := Example.trefoilRight) (fun _ => none)
        ⟨Example.trefoilRightOrientation.out, Example.trefoilRightOrientation.out_edge,
          Example.trefoilRightOrientation.out_opp, Example.trefoilRightOrientation.loopDir⟩ =
        3 := by
  decide

/-- Values: each circle of a diagram without crossings is a component. -/
theorem card_component_unlink :
    Fintype.card (Component (D := Example.unlink 0) fun _ => none) = 0 ∧
      Fintype.card (Component (D := Example.unlink 3) fun _ => none) = 3 := by
  decide

/-! ### All crossings smoothed -/

/-- A state of the Kauffman bracket, as a state that keeps no crossing, connects the ends of
strands as its smoothing does. -/
theorem connect_smoothAll (t : D.State) (d : D.Dart) :
    connect (fun c => some (t c)) d = D.smooth t d :=
  rfl

/-- **The circles of a state of the Kauffman bracket** are the components of the state that keeps
no crossing. -/
theorem componentOf_smoothAll_eq_iff (t : D.State) (d d' : D.Dart) :
    componentOf (fun c => some (t c)) d = componentOf (fun c => some (t c)) d' ↔
      D.dartCircle t d = D.dartCircle t d' :=
  (Sum.inl_injective.eq_iff.trans Quotient.eq).trans (D.dartCircle_eq_iff_circleSetoid t d d').symm

/-- **The number of circles** of a state of the Kauffman bracket is the number of components of the
state that keeps no crossing. -/
theorem card_component_smoothAll (t : D.State) :
    Fintype.card (Component fun c => some (t c)) = D.numCircles t := by
  rw [← D.card_circle t]
  refine Fintype.card_of_bijective (f := Sum.elim (Quotient.lift (D.dartCircle t) fun d d' h =>
    (D.dartCircle_eq_iff_circleSetoid t d d').2 h) (D.loopCircle t)) ⟨?_, fun C => ?_⟩
  · rintro (q | l) (q' | l') h
    · induction q using Quotient.inductionOn
      induction q' using Quotient.inductionOn
      exact congrArg Sum.inl (Quotient.sound ((D.dartCircle_eq_iff_circleSetoid t _ _).1 h))
    · induction q using Quotient.inductionOn
      exact absurd h (D.dartCircle_ne_loopCircle t _ l')
    · induction q' using Quotient.inductionOn
      exact absurd h.symm (D.dartCircle_ne_loopCircle t _ l)
    · exact congrArg Sum.inr (D.loopCircle_injective t h)
  · rcases D.exists_eq_dartCircle_or_eq_loopCircle t C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨Sum.inl (Quotient.mk _ d), rfl⟩
    · exact ⟨Sum.inr l, rfl⟩

/-- A state without crossings has writhe `0`. -/
theorem writhe_smoothAll (t : D.State) (o : Orientation fun c => some (t c)) : writhe _ o = 0 := by
  unfold writhe
  rw [Finset.filter_false_of_mem fun _ _ => Option.some_ne_none _, Finset.sum_empty]

/-! ### Partial resolutions -/

/-- The state of a partial resolution `v`, which numbers the smoothings `0` and `1` and keeps a
crossing where `v` is `2`, connects the ends of strands in the same way. -/
theorem connect_eq_join (v : D.Crossing → ZMod 3) (d : D.Dart) :
    connect (fun c => if v c = 2 then none else some (decide (v c = 1))) d =
      PartialResolution.join D v d := by
  unfold connect PartialResolution.join
  split_ifs with h
  · simp [h]
  · simp only [h, if_false, Option.elim_some]
    rfl

/-- The components of such a state are as many as those of the partial resolution. -/
theorem card_component_eq_numResolvedComponents (v : D.Crossing → ZMod 3) :
    Fintype.card (Component fun c => if v c = 2 then none else some (decide (v c = 1))) =
      numResolvedComponents D v := by
  have hne : ∀ d, PartialResolution.join D v d ≠ d := fun d => by
    unfold PartialResolution.join
    split_ifs
    exacts [D.opp_ne d, D.smooth_ne _ d]
  rw [PartialResolution.numResolvedComponents_eq, PartialResolution.numCurves,
    numCycles_mul_eq (α := D.edgePerm) (τ := (PartialResolution.join_involutive D v).toPerm)
      D.edge_edge D.edge_ne (PartialResolution.join_involutive D v) hne,
    Nat.mul_div_cancel_left _ two_pos]
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Quotient _ ⊕ Fin D.loops) = _
  rw [Nat.card_sum, Nat.card_fin]
  unfold componentSetoid
  rw [funext (connect_eq_join v)]
  rfl

/-! ### Orientations -/

/-- The end that a state connects with a given one is a different end. -/
theorem connect_ne (s : PartialState D) (d : D.Dart) : s.connect d ≠ d := by
  rcases h : s d.1 with _ | b
  · rw [s.connect_of_eq_none h]
    exact D.opp_ne d
  · rw [s.connect_of_eq_some h]
    exact D.smooth_ne _ d

/-- **Every state has an orientation.** -/
theorem nonempty_orientation (s : PartialState D) : Nonempty s.Orientation := by
  classical
  let τ : Equiv.Perm D.Dart := Function.Involutive.toPerm s.connect s.connect_connect
  let f : Equiv.Perm D.Dart := τ * D.edgePerm
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (Equiv.Perm.SameCycle.setoid f))
  let c : D.Dart → Fin m := fun d => e (Quotient.mk _ d)
  have hc : ∀ d d', c d = c d' ↔ f.SameCycle d d' := fun d d' =>
    e.apply_eq_iff_eq.trans Quotient.eq
  have hne : ∀ d, c (D.edge d) ≠ c d := fun d h =>
    StateCircles.not_sameCycle_alpha (α := D.edgePerm) (τ := τ) D.edge_edge D.edge_ne
      s.connect_connect s.connect_ne d ((hc _ _).1 h).symm
  have hopp : ∀ d, c (s.connect d) = c (D.edge d) := fun d =>
    (hc _ _).2 ⟨-1, by
      rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]
      show s.connect d = s.connect (D.edge (D.edge d))
      rw [D.edge_edge]⟩
  have hedge : ∀ d, c (D.edge (s.connect d)) = c d := fun d =>
    (hc _ _).2 ⟨1, by
      rw [zpow_one]
      show s.connect (D.edge (D.edge (s.connect d))) = d
      rw [D.edge_edge, s.connect_connect]⟩
  refine ⟨{ out := fun d => decide (c d < c (D.edge d))
            out_edge := fun d => ?_
            out_connect := fun d => ?_
            loopDir := fun _ => false }⟩
  · rw [D.edge_edge]
    by_cases h : c d < c (D.edge d)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne d)]
  · rw [hopp, hedge]
    by_cases h : c d < c (D.edge d)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne d)]

/-- **An orientation chooses a direction on each component**: two orientations that agree at one
end of a strand agree on the whole component. -/
theorem out_eq_of_componentOf_eq {s : PartialState D} (o o' : s.Orientation) {d d' : D.Dart}
    (h : s.componentOf d = s.componentOf d') (h0 : o.out d = o'.out d) : o.out d' = o'.out d' := by
  have key : ∀ x y, Relation.EqvGen (fun x y => y = D.edge x ∨ y = s.connect x) x y →
      (o.out x = o'.out x ↔ o.out y = o'.out y) := fun x y hxy => by
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rw [o.out_edge, o'.out_edge, Bool.not_inj_iff]
      · rw [o.out_connect, o'.out_connect, Bool.not_inj_iff]
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact (key d d' ((componentOf_eq_iff s d d').1 h)).1 h0

/-! ### One crossing smoothed -/

/-- The state that smooths the crossing `c` in the way `b` and keeps all other crossings. -/
def smoothOne (c : D.Crossing) (b : Bool) : PartialState D :=
  Function.update (fun _ => none) c (some b)

/-- An orientation of the state that smooths one crossing gives directions to the strands of the
diagram with this crossing resolved. -/
theorem exists_orientation_resolve {c : D.Crossing} {b : Bool} (o : (smoothOne c b).Orientation) :
    ∃ o' : (D.resolve c b).Orientation, ∀ x, o'.out x = o.out (D.resolveDart c b x) := by
  have hs : ∀ d : D.Dart, d.1 = c → o.out (D.smooth (fun _ => b) d) = !o.out d := fun d hd => by
    have := o.out_connect d
    rwa [connect_of_eq_some _ (show smoothOne c b d.1 = some b by
      rw [hd, smoothOne, Function.update_self])] at this
  have hk : ∀ d : D.Dart, d.1 ≠ c → o.out (D.opp d) = !o.out d := fun d hd => by
    have := o.out_connect d
    rwa [connect_of_eq_none _ (show smoothOne c b d.1 = none by
      rw [smoothOne, Function.update_of_ne hd])] at this
  have he : ∀ d : D.Dart, d.1 ≠ c → o.out (D.resolveEdge c b d) = !o.out d := fun d hd => by
    unfold PD.resolveEdge
    rw [if_neg hd]
    split_ifs with h1 h2
    · exact o.out_edge d
    · rw [o.out_edge, hs _ (not_not.1 h1), o.out_edge, Bool.not_not]
    · rw [o.out_edge, hs _ (not_not.1 h2), o.out_edge, hs _ (not_not.1 h1), o.out_edge,
        Bool.not_not, Bool.not_not]
  refine ⟨⟨fun x => o.out (D.resolveDart c b x), fun x => ?_,
    fun x => hk (D.resolveDart c b x) (PD.skip_ne c x.1), fun _ => false⟩, fun _ => rfl⟩
  have h := he (D.resolveDart c b x) (PD.skip_ne c x.1)
  rwa [← show D.resolveDart c b ((D.resolve c b).edge x) = D.resolveEdge c b (D.resolveDart c b x)
    from Prod.ext (PD.skip_unskip c _ (D.resolveEdge_fst_ne c b _ (PD.skip_ne c x.1))) rfl] at h

/-- **The writhe of the resolved diagram** is the writhe of the state that smooths one crossing. -/
theorem writhe_smoothOne {c : D.Crossing} {b : Bool} (o : (smoothOne c b).Orientation)
    (o' : (D.resolve c b).Orientation) (h : ∀ x, o'.out x = o.out (D.resolveDart c b x)) :
    writhe _ o = (D.resolve c b).writhe o' := by
  symm
  unfold writhe PD.writhe
  refine Finset.sum_bij (fun x _ => PD.skip c x) (fun x _ => ?_)
    (fun x _ y _ e => PD.skip_injective c e) (fun d hd => ?_) (fun x _ => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Function.update_of_ne (PD.skip_ne c x) _ _⟩
  · have hd' : d ≠ c := fun e => by
      have := (Finset.mem_filter.1 hd).2
      rw [e, smoothOne, Function.update_self] at this
      exact absurd this (Option.some_ne_none b)
    exact ⟨PD.unskip c d hd', Finset.mem_univ _, PD.skip_unskip c d hd'⟩
  · unfold PD.sign
    rw [h, h]
    rfl

/-! ### The left trefoil -/

/-- Smoothing one crossing of the left trefoil leaves a link of two components with one of the two
smoothings and a knot with the other one. -/
theorem card_component_trefoilLeft :
    Fintype.card (smoothOne (D := Example.trefoilLeft) (0 : Fin 3) true).Component = 2 ∧
      Fintype.card (smoothOne (D := Example.trefoilLeft) (0 : Fin 3) false).Component = 1 := by
  decide

/-- The smoothing of the first crossing that respects the orientation of the left trefoil, with the
orientation that the trefoil induces. -/
def hopfInTrefoil : (smoothOne (D := Example.trefoilLeft) (0 : Fin 3) true).Orientation :=
  ⟨Example.trefoilLeftOrientation.out, by decide, by decide, fun i => i.elim0⟩

/-- The other smoothing of the first crossing of the left trefoil, oriented: the part of the knot
between the two passages through the crossing is reversed. -/
def unknotInTrefoil : (smoothOne (D := Example.trefoilLeft) (0 : Fin 3) false).Orientation :=
  ⟨fun d : Fin 3 × ZMod 4 => if d.1 = 0 then decide (d.2 = 0 ∨ d.2 = 2)
    else Example.outOf (fun c => if c.1 = 1 then 1 else 3) d, by decide, by decide,
    fun i => i.elim0⟩

/-- **Values**: the two crossings that are kept are negative, as in the trefoil, when the smoothing
respects the orientation, and positive for the other smoothing. -/
theorem writhe_trefoilLeft : writhe _ hopfInTrefoil = -2 ∧ writhe _ unknotInTrefoil = 2 := by
  decide

end PartialState

end Published3
