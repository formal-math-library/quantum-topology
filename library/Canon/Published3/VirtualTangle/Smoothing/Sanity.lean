/-
Tests for the smoothing of a crossing.
-/
import Canon.Diagram.Resolve
import Canon.Lemmas.BarNatan.ArcDiagramExt
import Canon.Lemmas.Diagram.Detach
import Canon.Published3.VirtualTangle.Smoothing

/-!
# Tests for the smoothing of a crossing

* For the diagram of a link in the plane the smoothing of a crossing is `Diagram.PD.resolve`.
* Every crossing of every virtual tangle diagram has both smoothings; the result is one diagram,
  with one crossing less.
* Examples: the two smoothings of a crossing with four ends and of a curl, the virtual Hopf link,
  both of whose smoothings are one circle, and a diagram with a second crossing, which stays.
-/

namespace Published3.VirtualTangleDiagram.SmoothingSanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ}

/-! ### Link diagrams in the plane -/

/-- The virtual tangle diagram without ends of a link diagram in the plane. -/
def ofCode (D : Diagram.PD) : VirtualTangleDiagram 0 where
  numCrossings := D.numCrossings
  arcs :=
    { pair := Sum.map id fun y => ⟨(D.edge (y.1, y.2)).1, (D.edge (y.1, y.2)).2⟩
      pair_pair := by
        rintro (q | ⟨c, i⟩)
        · rfl
        · exact congrArg (fun d : Fin D.numCrossings × ZMod 4 =>
            (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin D.numCrossings) (fun _ => 4) 0)) (D.edge_edge (c, i))
      pair_ne := by
        rintro (q | ⟨c, i⟩) h
        · exact q.elim0
        · have h' := Sigma.mk.inj (Sum.inr_injective h)
          exact D.edge_ne (c, i) (Prod.ext h'.1 (eq_of_heq h'.2))
      loops := D.loops }
  oddOver := D.oddOver

/-- The darts of a link diagram, as the ends of its arcs. -/
def ofDart {n : ℕ} (d : Fin n × ZMod 4) : ArcEnd (Fin n) (fun _ => 4) 0 := .inr ⟨d.1, d.2⟩

theorem ofDart_injective {n : ℕ} : Function.Injective (ofDart (n := n)) := fun _ _ h => by
  have h' := Sigma.mk.inj (Sum.inr_injective h)
  exact Prod.ext h'.1 (eq_of_heq h'.2)

/-- Cutting a pair out of a pairing is compatible with injective maps. -/
theorem detach_map {α β : Type*} [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : Function.Injective φ) {e : α → α} {f : β → β} (h : ∀ x, f (φ x) = φ (e x)) (a b x : α) :
    Diagram.detach f (φ a) (φ b) (φ x) = φ (Diagram.detach e a b x) := by
  simp only [Diagram.detach, h, ← hφ.map_swap]

/-- The darts joined by a smoothing of a crossing of a link diagram in the plane are those that
`Diagram.PD.smooth` joins. -/
theorem smoothed_ofCode (D : Diagram.PD) (c : D.Crossing) (b : Bool) (i : ZMod 4) :
    (ofCode D).smoothed c b i = ofDart (D.smooth (fun _ => b) (c, i)) := by
  have key : ∀ (o b : Bool) (i : Fin 4), (crossingSmoothing o b).pair i =
      if (decide (i = 1 ∨ i = 3) == o) = b then i + 1 else i - 1 := by
    decide
  have h : D.smooth (fun _ => b) (c, i) = (c, (crossingSmoothing (D.oddOver c) b).pair i) := by
    rw [Diagram.PD.smooth, D.isOver_eq c i]
    refine Eq.trans ?_ (congrArg (Prod.mk c) (key (D.oddOver c) b i).symm)
    exact (apply_ite (Prod.mk c) _ _ _).symm
  rw [h]
  rfl

theorem firstJoin_ofCode (D : Diagram.PD) (c : D.Crossing) (b : Bool) (d : D.Dart) :
    (ofCode D).firstJoin c b (ofDart d) =
      ofDart (Diagram.detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0)) d) :=
  (congrArg (fun y => Diagram.detach (ofCode D).arcs.pair (ofDart (c, 0)) y (ofDart d))
    (smoothed_ofCode D c b 0)).trans (detach_map ofDart_injective (fun _ => rfl) _ _ _)

theorem secondJoin_ofCode (D : Diagram.PD) (c : D.Crossing) (b : Bool) (d : D.Dart) :
    (ofCode D).secondJoin c b (ofDart d) = ofDart (D.resolveEdge c b d) := by
  rw [D.resolveEdge_eq_detach]
  exact (congrArg (fun y => Diagram.detach ((ofCode D).firstJoin c b) (ofDart (c, 2)) y (ofDart d))
    (smoothed_ofCode D c b 2)).trans (detach_map ofDart_injective (firstJoin_ofCode D c b) _ _ _)

theorem newCircles_ofCode (D : Diagram.PD) (c : D.Crossing) (b : Bool) :
    (ofCode D).newCircles c b = D.resolveLoops c b := by
  rw [D.resolveLoops_eq_detach]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)
  · exact (Eq.congr rfl (smoothed_ofCode D c b 0)).trans
      (ofDart_injective.eq_iff (a := D.edge (c, 0)))
  · exact (Eq.congr (firstJoin_ofCode D c b (c, 2)) (smoothed_ofCode D c b 2)).trans
      ofDart_injective.eq_iff

/-- The crossings other than `c`. -/
def others {n : ℕ} (c : Fin n) : Fin (n - 1) ≃ {i // i ≠ c} where
  toFun i := ⟨Diagram.PD.skip c i, Diagram.PD.skip_ne c i⟩
  invFun i := Diagram.PD.unskip c i.1 i.2
  left_inv i := Diagram.PD.unskip_skip c i
  right_inv i := Subtype.ext (Diagram.PD.skip_unskip c i.1 i.2)

/-- For a link diagram in the plane the smoothing of a crossing is `Diagram.PD.resolve`. -/
theorem isSmoothing_ofCode (D : Diagram.PD) (c : D.Crossing) (b : Bool) :
    IsSmoothing (ofCode D) c b (ofCode (D.resolve c b)) := by
  refine ⟨?_, others c, ?_, fun i => rfl⟩
  · rw [newCircles_ofCode]
    rfl
  · rintro (q | ⟨j, i⟩)
    · exact q.elim0
    · refine Eq.trans ?_ (secondJoin_ofCode D c b (Diagram.PD.skip c j, i)).symm
      exact congrArg (fun d => ofDart (d, (D.resolveEdge c b (Diagram.PD.skip c j, i)).2))
        (Diagram.PD.skip_unskip c _ (D.resolveEdge_fst_ne c b _ (Diagram.PD.skip_ne c j)))

/-! ### Existence and uniqueness -/

/-- The ends of arcs of a diagram with `m` crossings, which are the crossings of `D` other than `c`,
as ends of arcs of `D`. -/
def lift {n m : ℕ} {c : Fin n} (e : Fin m ≃ {i // i ≠ c}) (x : ArcEnd (Fin m) (fun _ => 4) k) :
    ArcEnd (Fin n) (fun _ => 4) k :=
  Sum.map id (fun y => ⟨e y.1, y.2⟩) x

theorem lift_injective {n m : ℕ} {c : Fin n} (e : Fin m ≃ {i // i ≠ c}) :
    Function.Injective (lift (k := k) e) := by
  refine Function.Injective.sumMap Function.injective_id ?_
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  exact Sigma.ext (e.injective (Subtype.ext h1)) h2

/-- The ends of arcs of `D` that are not darts of `c`. -/
theorem exists_lift_eq {n m : ℕ} {c : Fin n} (e : Fin m ≃ {i // i ≠ c})
    {x : ArcEnd (Fin n) (fun _ => 4) k} (hx : ∀ i, x ≠ .inr ⟨c, i⟩) : ∃ y, lift e y = x := by
  rcases x with q | ⟨j, i⟩
  · exact ⟨.inl q, rfl⟩
  · have hj : j ≠ c := by
      rintro rfl
      exact hx i rfl
    refine ⟨.inr ⟨e.symm ⟨j, hj⟩, i⟩, ?_⟩
    simp [lift]

/-- The other crossings keep their darts: none of them is joined to a dart of the smoothed
crossing. -/
theorem secondJoin_ne (D : VirtualTangleDiagram k) (c : Fin D.numCrossings) (b : Bool)
    {x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k} (hx : ∀ i, x ≠ D.dart c i) (i : Fin 4) :
    D.secondJoin c b x ≠ D.dart c i := by
  have hinj : Function.Injective (D.dart c) := fun i j h =>
    eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2
  have key : ∀ o b : Bool,
      0 ≠ (crossingSmoothing o b).pair 0 ∧ 2 ≠ (crossingSmoothing o b).pair 2 ∧
      (crossingSmoothing o b).pair 0 ≠ 2 ∧ 0 ≠ (crossingSmoothing o b).pair 2 ∧
      (crossingSmoothing o b).pair 0 ≠ (crossingSmoothing o b).pair 2 ∧ ∀ i,
      i = 0 ∨ i = (crossingSmoothing o b).pair 0 ∨ i = 2 ∨ i = (crossingSmoothing o b).pair 2 := by
    decide
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key (D.oddOver c) b
  intro h
  have h7 := Diagram.detach_detach_mem D.arcs.pair_pair D.arcs.pair_ne (hinj.ne h1) (hinj.ne h2)
    (hinj.ne (show (0 : Fin 4) ≠ 2 by decide)) (hinj.ne h4) (hinj.ne h3) (hinj.ne h5) (x := x) (by
      change D.secondJoin c b x = _ ∨ D.secondJoin c b x = _ ∨ D.secondJoin c b x = _ ∨
        D.secondJoin c b x = _
      rw [h]
      rcases h6 i with h8 | h8 | h8 | h8
      · exact .inl (congrArg _ h8)
      · exact .inr (.inl (congrArg _ h8))
      · exact .inr (.inr (.inl (congrArg _ h8)))
      · exact .inr (.inr (.inr (congrArg _ h8))))
  rcases h7 with h7 | h7 | h7 | h7
  exacts [hx _ h7, hx _ h7, hx _ h7, hx _ h7]

/-- Every crossing of every virtual tangle diagram has both smoothings. -/
theorem exists_isSmoothing (D : VirtualTangleDiagram k) (c : Fin D.numCrossings) (b : Bool) :
    ∃ D', IsSmoothing D c b D' := by
  have h : ∀ x, ∃ y, lift (k := k) (others c) y = D.secondJoin c b (lift (others c) x) := fun x =>
    exists_lift_eq _ (secondJoin_ne D c b fun i h => by
      rcases x with q | ⟨j, p⟩
      · exact Sum.inl_ne_inr h
      · exact (others c j).2 (Sigma.mk.inj (Sum.inr_injective h)).1)
  choose f hf using h
  refine ⟨⟨D.numCrossings - 1, ⟨f, fun x => ?_, fun x hx => ?_, D.arcs.loops + D.newCircles c b⟩,
    fun i => D.oddOver (others c i)⟩, rfl, others c, hf, fun _ => rfl⟩
  · apply lift_injective (others c)
    rw [hf, hf]
    exact Diagram.detach_detach (Diagram.detach_detach D.arcs.pair_pair _ _) _ _ _
  · exact Diagram.detach_ne (Diagram.detach_ne D.arcs.pair_ne _ _) _ _ _
      ((hf x).symm.trans (congrArg _ hx))

/-- A smoothing removes one crossing. -/
theorem numCrossings_eq {D D' : VirtualTangleDiagram k} {c : Fin D.numCrossings} {b : Bool}
    (h : IsSmoothing D c b D') : D'.numCrossings + 1 = D.numCrossings := by
  obtain ⟨-, e, -⟩ := h
  have h1 := Fintype.card_congr e
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq] at h1
  have := c.pos
  omega

/-- Two records of the result of a smoothing are records of one diagram. -/
theorem isIso_of_isSmoothing {D D' D'' : VirtualTangleDiagram k} {c : Fin D.numCrossings} {b : Bool}
    (h' : IsSmoothing D c b D') (h'' : IsSmoothing D c b D'') : IsIso D' D'' := by
  obtain ⟨hl', e', hp', ho'⟩ := h'
  obtain ⟨hl'', e'', hp'', ho''⟩ := h''
  have key : ∀ x, lift (k := k) e'' (relabel (e'.trans e''.symm) (fun _ => 0) x) = lift e' x := by
    rintro (q | ⟨i, p⟩)
    · rfl
    · simp [lift, relabel]
  refine ⟨hl'.trans hl''.symm, e'.trans e''.symm, fun _ => 0, fun x => ?_, fun i => ?_⟩
  · apply lift_injective e''
    rw [key]
    exact (hp'' _).trans ((congrArg _ (key x)).trans (hp' x).symm)
  · rw [ho'', ho']
    simp

/-! ### Examples -/

/-- The diagram with one crossing whose arcs are given by a table; the strand through the darts `1`
and `3` is over if `o` is true. -/
def oneCrossing (k : ℕ) (f : Fin (k + 4) → Fin (k + 4)) (o : Bool)
    (h : ∀ x, f (f x) = x := by decide) (h' : ∀ x, f x ≠ x := by decide) : VirtualTangleDiagram k :=
  ⟨1, tableArcs k 1 f h h', fun _ => o⟩

/-- The diagram without crossings whose arcs are given by a table, with `l` circles. -/
def noCrossing (k : ℕ) (f : Fin k → Fin k) (l : ℕ) (h : ∀ x, f (f x) = x := by decide)
    (h' : ∀ x, f x ≠ x := by decide) : VirtualTangleDiagram k :=
  ⟨0, { tableArcs k 0 f h h' with loops := l }, Fin.elim0⟩

/-- The crossing whose four darts are joined to the four ends. -/
def crossing (o : Bool) : VirtualTangleDiagram 4 := oneCrossing 4 ![4, 5, 6, 7, 0, 1, 2, 3] o

/-- A strand with a curl.  It comes from the end `0` to the dart `0`, returns from the dart `2` to
the dart `1`, and leaves from the dart `3` to the end `1`. -/
def curledStrand (o : Bool) : VirtualTangleDiagram 2 := oneCrossing 2 ![2, 5, 0, 4, 3, 1] o

/-- The virtual Hopf link: each of the two strands through one crossing closes up. -/
def virtualHopfLink (o : Bool) : VirtualTangleDiagram 0 := oneCrossing 0 ![2, 3, 0, 1] o

/-- The ends that are joined when the crossing is smoothed. -/
theorem secondJoin_crossing : ∀ q : Fin 4,
    (crossing true).secondJoin (0 : Fin 1) false (.inl q) = .inl (![1, 0, 3, 2] q) ∧
      (crossing true).secondJoin (0 : Fin 1) true (.inl q) = .inl (![3, 2, 1, 0] q) := by
  decide +kernel

/-- One smoothing of the crossing of a curl splits off a circle, and each smoothing of the virtual
Hopf link is a circle. -/
theorem newCircles_examples : ∀ o b : Bool,
    (curledStrand o).newCircles (0 : Fin 1) b = (if o = b then 1 else 0) ∧
      (virtualHopfLink o).newCircles (0 : Fin 1) b = 1 := by
  decide +kernel

/-- If the strand from the end `1` to the end `3` is over, the `0`-smoothing of a crossing joins the
end `0` to `1` and `2` to `3`, and the `1`-smoothing joins `1` to `2` and `3` to `0`.  For the
opposite crossing the two are exchanged. -/
theorem isSmoothing_crossing :
    IsSmoothing (crossing true) (0 : Fin 1) false (noCrossing 4 ![1, 0, 3, 2] 0) ∧
      IsSmoothing (crossing true) (0 : Fin 1) true (noCrossing 4 ![3, 2, 1, 0] 0) ∧
      IsSmoothing (crossing false) (0 : Fin 1) false (noCrossing 4 ![3, 2, 1, 0] 0) ∧
      IsSmoothing (crossing false) (0 : Fin 1) true (noCrossing 4 ![1, 0, 3, 2] 0) := by
  refine ⟨⟨?_, others (0 : Fin 1), ?_, fun i => i.elim0⟩,
    ⟨?_, others (0 : Fin 1), ?_, fun i => i.elim0⟩, ⟨?_, others (0 : Fin 1), ?_, fun i => i.elim0⟩,
    ⟨?_, others (0 : Fin 1), ?_, fun i => i.elim0⟩⟩ <;>
  decide +kernel

/-- One smoothing of the crossing of a curl splits off a circle, the other does not. -/
theorem isSmoothing_curledStrand (o b : Bool) :
    IsSmoothing (curledStrand o) (0 : Fin 1) b (noCrossing 2 ![1, 0] (if o = b then 1 else 0)) := by
  refine ⟨?_, others (0 : Fin 1), ?_, fun i => i.elim0⟩ <;>
  · revert o b
    decide +kernel

/-- Both smoothings of the virtual Hopf link are a single circle. -/
theorem isSmoothing_virtualHopfLink (o b : Bool) :
    IsSmoothing (virtualHopfLink o) (0 : Fin 1) b (noCrossing 0 ![] 1) := by
  refine ⟨?_, others (0 : Fin 1), ?_, fun i => i.elim0⟩ <;>
  · revert o b
    decide +kernel

/-- The virtual Hopf link beside a crossing, which is the second crossing of the diagram. -/
def hopfBesideCrossing (o : Bool) : VirtualTangleDiagram 4 :=
  ⟨2, tableArcs 4 2 ![8, 9, 10, 11, 6, 7, 4, 5, 0, 1, 2, 3] (by decide) (by decide), fun _ => o⟩

/-- When one crossing is smoothed, another crossing keeps its strands and its over strand. -/
theorem isSmoothing_hopfBesideCrossing (o b : Bool) :
    IsSmoothing (hopfBesideCrossing o) (0 : Fin 2) b
      ⟨1, { (crossing o).arcs with loops := 1 }, fun _ => o⟩ := by
  refine ⟨?_, others (0 : Fin 2), ?_, fun i => rfl⟩ <;>
  · revert o b
    decide +kernel

/-- A smoothing changes no crossing into the opposite one. -/
theorem not_isSmoothing_hopfBesideCrossing :
    ¬ IsSmoothing (hopfBesideCrossing true) (0 : Fin 2) true
      ⟨1, { (crossing true).arcs with loops := 1 }, fun _ => false⟩ := by
  rintro ⟨-, e, -, h⟩
  exact Bool.false_ne_true (h (0 : Fin 1))

/-- The two smoothings of a crossing differ, and a circle that splits off is counted. -/
theorem not_isSmoothing :
    ¬ IsSmoothing (crossing true) (0 : Fin 1) true (noCrossing 4 ![1, 0, 3, 2] 0) ∧
      ¬ IsSmoothing (curledStrand true) (0 : Fin 1) true (noCrossing 2 ![1, 0] 0) := by
  refine ⟨fun h => ?_, fun h => absurd h.1 (by decide +kernel)⟩
  exact absurd (isIso_of_isSmoothing h isSmoothing_crossing.2.1) (by decide +kernel)

end Published3.VirtualTangleDiagram.SmoothingSanity
