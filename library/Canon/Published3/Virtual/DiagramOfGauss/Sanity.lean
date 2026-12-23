import Canon.Published3.Virtual.DiagramOfGauss
import Canon.Published3.Virtual.GaussMoves.Sanity
import Canon.Published3.Diagram.AbstractLinkDiagram.Sanity
import Canon.GaussDiagram.RibbonGraph
import Canon.Lemmas.Diagram.TurnOver
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# Tests of the virtual link diagram of a Gauss diagram

* The diagram has the given Gauss diagram, every diagram with this Gauss diagram is the same, and
  every virtual link diagram has a Gauss diagram: the two kinds of diagrams correspond.
* The crossings have the signs of the arrows, and the components are the circles.
* Circles without arrows, the trefoils and the virtual Hopf link.
* The arcs and the cyclic orders at the crossings are those of the ribbon graph of the Gauss
  diagram.
-/

namespace Published3.GaussDiagram

open AbstractLinkDiagram LinkGaussDiagram

variable (A : LinkGaussDiagram) (p : Fin A.m × Bool)

/-! ### The ends of the arcs -/

theorem edge_exit : (toLinkDiagram A).edge (exit A p) = entry A (A.next p) := by
  have h : (if exit A p = exit A (strandOf (exit A p)) then entry A (A.next (strandOf (exit A p)))
      else exit A (A.next.symm (strandOf (exit A p)))) = entry A (A.next p) := by
    rw [strandOf_exit, if_pos rfl]
  exact h

theorem edge_entry : (toLinkDiagram A).edge (entry A p) = exit A (A.next.symm p) := by
  rw [← (toLinkDiagram A).edge_edge (exit A (A.next.symm p)), edge_exit, Equiv.apply_symm_apply]

theorem isOver_exit : (toLinkDiagram A).isOver (exit A p) = !p.2 := by
  have h : (!(strandOf (exit A p)).2) = !p.2 := by rw [strandOf_exit]
  exact h

theorem isOver_entry : (toLinkDiagram A).isOver (entry A p) = !p.2 := by
  have h : (!(strandOf (entry A p)).2) = !p.2 := by rw [strandOf_entry]
  exact h

theorem out_exit : (toLinkDiagram A).out (exit A p) = true :=
  decide_eq_true (congrArg (exit A) (strandOf_exit A p)).symm

theorem out_entry : (toLinkDiagram A).out (entry A p) = false :=
  decide_eq_false (entry_ne_exit A _ _)

/-- The sign of a crossing is the sign of its arrow. -/
theorem sign_toLinkDiagram (a : Fin A.m) :
    AbstractLinkDiagram.Sanity.sign (toLinkDiagram A) a = A.sign a := by
  have e0 : entry A (a, true) = (a, 0) := Prod.ext rfl (by decide : (2 : ZMod 4) + 2 = 0)
  have h0 : (toLinkDiagram A).out (a, 0) = false := e0 ▸ out_entry A (a, true)
  have h1 : (toLinkDiagram A).isOver (a, 1) = true := rfl
  have h2 : (toLinkDiagram A).out (a, 1) = decide (A.sign a = 1) := by
    have key : ∀ s : ℤˣ, (1 = ((s : ℤ) : ZMod 4)) ↔ s = 1 := by decide
    refine decide_eq_decide.2 (Iff.trans ?_ (key (A.sign a)))
    exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
  have h : AbstractLinkDiagram.Sanity.sign (toLinkDiagram A) a =
      if (false == decide (A.sign a = 1)) != true then 1 else -1 := by
    rw [← h0, ← h1, ← h2]
    rfl
  rw [h]
  rcases Int.units_eq_one_or (A.sign a) with h | h <;> rw [h] <;> decide

/-! ### Virtual link diagrams and their Gauss diagrams -/

/-- `A` is the Gauss diagram of the directed diagram `X`, whose crossings are named by the arrows
through `e`: the signs agree, and the arc that leaves the crossing of an arrow end `p`, on the upper
strand for a tail and on the lower one for a head, leads to the strand of the next arrow end. -/
def HasGaussDiagram (X : OrientedAbstractLinkDiagram) (A : LinkGaussDiagram) : Prop :=
  X.loops = A.free ∧ ∃ e : Fin A.m ≃ Fin X.numCrossings,
    (∀ a, AbstractLinkDiagram.Sanity.sign X (e a) = A.sign a) ∧
    ∀ p i, X.out (e p.1, i) = true → X.isOver (e p.1, i) = !p.2 →
      (X.edge (e p.1, i)).1 = e (A.next p).1 ∧ X.isOver (X.edge (e p.1, i)) = !(A.next p).2

/-- **The diagram of a Gauss diagram has this Gauss diagram.** -/
theorem hasGaussDiagram_toLinkDiagram : HasGaussDiagram (toLinkDiagram A) A := by
  refine ⟨rfl, Equiv.refl _, sign_toLinkDiagram A, fun p i ho hi => ?_⟩
  have h1 : ((p.1, i) : Fin A.m × ZMod 4) = exit A (strandOf (p.1, i)) := of_decide_eq_true ho
  have h2 : strandOf ((p.1, i) : Fin A.m × ZMod 4) = p := Prod.ext rfl (Bool.not_inj hi)
  rw [h2] at h1
  have h3 := edge_exit A p
  rw [← h1] at h3
  exact ⟨congrArg Prod.fst h3, (congrArg (toLinkDiagram A).isOver h3).trans (isOver_entry A _)⟩

/-- Two codes of one directed diagram: a renaming of the crossings and a turn of the names of the
four ends at each crossing carry arcs to arcs, over strands to over strands and directions to
directions. -/
def SameDirected (X Y : OrientedAbstractLinkDiagram) : Prop :=
  X.loops = Y.loops ∧ ∃ (φ : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → ZMod 4),
      (∀ c i, Y.edge (φ c, i + r c) =
        (φ (X.edge (c, i)).1, (X.edge (c, i)).2 + r (X.edge (c, i)).1)) ∧
      (∀ c i, Y.isOver (φ c, i + r c) = X.isOver (c, i)) ∧
      ∀ c i, Y.out (φ c, i + r c) = X.out (c, i)

/-- An end is known from its crossing, its strand and its direction. -/
theorem end_eq {X : OrientedAbstractLinkDiagram} {d d' : Fin X.numCrossings × ZMod 4}
    (h : d.1 = d'.1) (hi : X.isOver d = X.isOver d') (ho : X.out d = X.out d') : d = d' := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := d'
  obtain rfl : c = c' := h
  have key : ∀ i j : ZMod 4, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ j = i + 1 := by decide
  rcases key i j with rfl | rfl | rfl | rfl
  · rfl
  · rw [X.isOver_add_one] at hi
    exact absurd hi (Bool.not_ne_self _)
  · rw [X.out_add_two] at ho
    exact absurd ho (Bool.not_ne_self _)
  · rw [X.isOver_add_one] at hi
    exact absurd hi.symm (Bool.not_ne_self _)

/-- The values `a`, `b`, `c`, `d` at the four ends of a crossing, in their order. -/
def around (a b c d : Bool) (i : ZMod 4) : Bool :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem isOver_eq_around (X : OrientedAbstractLinkDiagram) (c : Fin X.numCrossings) (i : ZMod 4) :
    X.isOver (c, i) =
      around (X.isOver (c, 0)) (!X.isOver (c, 0)) (X.isOver (c, 0)) (!X.isOver (c, 0)) i := by
  have h := X.isOver_add_one c
  have h1 : X.isOver (c, 1) = !X.isOver (c, 0) := h 0
  have h2 : X.isOver (c, 2) = X.isOver (c, 0) := (h 1).trans (by rw [h1, Bool.not_not])
  have h3 : X.isOver (c, 3) = !X.isOver (c, 0) := (h 2).trans (by rw [h2])
  have four : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases four i with rfl | rfl | rfl | rfl
  exacts [rfl, h1, h2, h3]

theorem out_eq_around (X : OrientedAbstractLinkDiagram) (c : Fin X.numCrossings) (i : ZMod 4) :
    X.out (c, i) =
      around (X.out (c, 0)) (X.out (c, 1)) (!X.out (c, 0)) (!X.out (c, 1)) i := by
  have h2 : X.out (c, 2) = !X.out (c, 0) := X.out_add_two c 0
  have h3 : X.out (c, 3) = !X.out (c, 1) := X.out_add_two c 1
  have four : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases four i with rfl | rfl | rfl | rfl
  exacts [rfl, rfl, h2, h3]

/-- Crossings of the same sign look the same. -/
theorem exists_turn {X Y : OrientedAbstractLinkDiagram} {c : Fin X.numCrossings}
    {d : Fin Y.numCrossings}
    (h : AbstractLinkDiagram.Sanity.sign X c = AbstractLinkDiagram.Sanity.sign Y d) :
    ∃ r : ZMod 4, ∀ i, Y.isOver (d, i + r) = X.isOver (c, i) ∧ Y.out (d, i + r) = X.out (c, i) := by
  have key : ∀ u o o' v w w' : Bool,
      (if (o == o') != !u then (1 : ℤ) else -1) = (if (w == w') != !v then 1 else -1) →
      ∃ r : ZMod 4, ∀ i, around v (!v) v (!v) (i + r) = around u (!u) u (!u) i ∧
        around w w' (!w) (!w') (i + r) = around o o' (!o) (!o') i := by decide +kernel
  have hs : ∀ (Z : OrientedAbstractLinkDiagram) (c : Fin Z.numCrossings),
      AbstractLinkDiagram.Sanity.sign Z c =
        if (Z.out (c, 0) == Z.out (c, 1)) != !Z.isOver (c, 0) then 1 else -1 := fun Z c => by
    rw [← Z.isOver_add_one c 0]
    rfl
  rw [hs, hs] at h
  obtain ⟨r, hr⟩ := key _ _ _ _ _ _ h
  exact ⟨r, fun i => by
    rw [isOver_eq_around Y, isOver_eq_around X, out_eq_around Y, out_eq_around X]
    exact hr i⟩

/-- **A Gauss diagram determines the virtual link diagram.** -/
theorem HasGaussDiagram.sameDirected {X Y : OrientedAbstractLinkDiagram} {A : LinkGaussDiagram}
    (hX : HasGaussDiagram X A) (hY : HasGaussDiagram Y A) : SameDirected X Y := by
  obtain ⟨hl, e, hs, he⟩ := hX
  obtain ⟨hl', f, hs', hf⟩ := hY
  have hr : ∀ c, ∃ r : ZMod 4, ∀ i, Y.isOver (f (e.symm c), i + r) = X.isOver (c, i) ∧
      Y.out (f (e.symm c), i + r) = X.out (c, i) := fun c =>
    exists_turn (by rw [hs', ← hs, Equiv.apply_symm_apply])
  choose r hr using hr
  have hout : ∀ c i, X.out (c, i) = true → Y.edge (f (e.symm c), i + r c) =
      (f (e.symm (X.edge (c, i)).1), (X.edge (c, i)).2 + r (X.edge (c, i)).1) := by
    intro c i ho
    obtain ⟨h1, h2⟩ := he (e.symm c, !X.isOver (c, i)) i (by simpa using ho) (by simp)
    obtain ⟨h3, h4⟩ := hf (e.symm c, !X.isOver (c, i)) (i + r c) (by simp [(hr c i).2, ho])
      (by simp [(hr c i).1])
    simp only [Equiv.apply_symm_apply] at h1 h2 h3 h4
    refine end_eq (by rw [h3, h1, Equiv.symm_apply_apply]) ?_ ?_
    · rw [(hr _ _).1]
      exact h4.trans h2.symm
    · rw [(hr _ _).2, Y.out_edge, (hr c i).2]
      exact (X.out_edge _).symm
  refine ⟨hl.trans hl'.symm, e.symm.trans f, r, fun c i => ?_, fun c i => (hr c i).1,
    fun c i => (hr c i).2⟩
  by_cases ho : X.out (c, i) = true
  · exact hout c i ho
  · have h1 := hout (X.edge (c, i)).1 (X.edge (c, i)).2 (by
      rw [show ((X.edge (c, i)).1, (X.edge (c, i)).2) = X.edge (c, i) from rfl, X.out_edge]
      simpa using ho)
    rw [show ((X.edge (c, i)).1, (X.edge (c, i)).2) = X.edge (c, i) from rfl, X.edge_edge] at h1
    exact (congrArg Y.edge h1).symm.trans (Y.edge_edge _)

/-- **Every virtual link diagram has a Gauss diagram.** -/
theorem exists_hasGaussDiagram (X : OrientedAbstractLinkDiagram) : ∃ A, HasGaussDiagram X A := by
  have hex : ∀ q : Fin X.numCrossings × Bool,
      ∃ i, X.out (q.1, i) = true ∧ X.isOver (q.1, i) = !q.2 := fun q => by
    have key : ∀ u o o' b : Bool, ∃ i, around o o' (!o) (!o') i = true ∧
        around u (!u) u (!u) i = !b := by decide
    obtain ⟨i, h1, h2⟩ := key (X.isOver (q.1, 0)) (X.out (q.1, 0)) (X.out (q.1, 1)) q.2
    exact ⟨i, (out_eq_around X _ _).trans h1, (isOver_eq_around X _ _).trans h2⟩
  choose i hi using hex
  let next : Fin X.numCrossings × Bool → Fin X.numCrossings × Bool := fun q =>
    ((X.edge (q.1, i q)).1, !X.isOver (X.edge (q.1, i q)))
  have hnext : Function.Injective next := fun q q' h => by
    have h2 : X.edge (q.1, i q) = X.edge (q'.1, i q') :=
      end_eq (congrArg (fun x => x.1) h) (Bool.not_inj (congrArg (fun x => x.2) h))
        (by rw [X.out_edge, X.out_edge, (hi q).1, (hi q').1])
    have h3 : ((q.1, i q) : Fin X.numCrossings × ZMod 4) = (q'.1, i q') := by
      rw [← X.edge_edge (q.1, i q), h2, X.edge_edge]
    have h4 := congrArg X.isOver h3
    rw [(hi q).2, (hi q').2] at h4
    exact Prod.ext (congrArg (fun x => x.1) h3) (Bool.not_inj h4)
  refine ⟨⟨X.numCrossings, Equiv.ofBijective next (Finite.injective_iff_bijective.1 hnext),
    fun c => if AbstractLinkDiagram.Sanity.sign X c = 1 then 1 else -1, X.loops⟩, rfl,
    Equiv.refl _, fun c => ?_, fun q j ho hj => ?_⟩
  · simp only [AbstractLinkDiagram.Sanity.sign, Equiv.refl_apply]
    split_ifs <;> simp_all
  · obtain rfl : j = i q := congrArg (fun x => x.2)
      (end_eq (d := (q.1, j)) (d' := (q.1, i q)) rfl (hj.trans (hi q).2.symm)
        (ho.trans (hi q).1.symm))
    exact ⟨rfl, (Bool.not_not _).symm⟩

theorem HasGaussDiagram.of_isIso {X : OrientedAbstractLinkDiagram} {A B : LinkGaussDiagram}
    (hX : HasGaussDiagram X B) (h : IsIso A B) : HasGaussDiagram X A := by
  obtain ⟨hl, e, hs, he⟩ := hX
  obtain ⟨σ, hσ, hn, hf⟩ := h
  refine ⟨hl.trans hf.symm, σ.trans e, fun a => (hs _).trans (by rw [hσ]), fun p i ho hi => ?_⟩
  have h1 := he (Prod.map σ id p) i ho hi
  rw [hn] at h1
  exact h1

/-- **The diagrams of two Gauss diagrams are the same exactly when the Gauss diagrams are.** -/
theorem sameDirected_iff_isIso {A B : LinkGaussDiagram} :
    SameDirected (toLinkDiagram A) (toLinkDiagram B) ↔ IsIso A B := by
  refine ⟨?_, fun h => (hasGaussDiagram_toLinkDiagram A).sameDirected
    ((hasGaussDiagram_toLinkDiagram B).of_isIso h)⟩
  rintro ⟨hl, φ, r, he, hi, ho⟩
  have hexit : ∀ p : Fin A.m × Bool,
      (φ (exit A p).1, (exit A p).2 + r (exit A p).1) = exit B (Prod.map φ id p) := fun p =>
    end_eq (X := toLinkDiagram B) rfl ((hi _ _).trans ((isOver_exit A p).trans
      (isOver_exit B (Prod.map φ id p)).symm)) ((ho _ _).trans ((out_exit A p).trans
        (out_exit B _).symm))
  have hentry : ∀ p : Fin A.m × Bool,
      (φ (entry A p).1, (entry A p).2 + r (entry A p).1) = entry B (Prod.map φ id p) := fun p =>
    end_eq (X := toLinkDiagram B) rfl ((hi _ _).trans ((isOver_entry A p).trans
      (isOver_entry B (Prod.map φ id p)).symm)) ((ho _ _).trans ((out_entry A p).trans
        (out_entry B _).symm))
  refine ⟨φ, fun a => ?_, fun p => ?_, hl⟩
  · have h1 : (2 : ZMod 4) + r a = 2 := congrArg (fun d => d.2) (hexit (a, true))
    have h2 : ((A.sign a : ℤ) : ZMod 4) + r a = ((B.sign (φ a) : ℤ) : ZMod 4) :=
      congrArg (fun d => d.2) (hexit (a, false))
    have key : ∀ (s t : ℤˣ) (r : ZMod 4), 2 + r = 2 → ((s : ℤ) : ZMod 4) + r = ((t : ℤ) : ZMod 4) →
        t = s := by decide
    exact key _ _ _ h1 h2
  · have h1 := he (exit A p).1 (exit A p).2
    have h2 : (toLinkDiagram A).edge ((exit A p).1, (exit A p).2) = entry A (A.next p) :=
      edge_exit A p
    rw [h2] at h1
    have h3 := (congrArg (toLinkDiagram B).edge (hexit p)).symm.trans (h1.trans (hentry (A.next p)))
    rw [edge_exit] at h3
    exact (strandOf_entry B _).symm.trans ((congrArg strandOf h3).trans (strandOf_entry B _))

/-! ### Components -/

/-- The ends at which the strands leave and those at which they arrive are all ends. -/
theorem bijective_exit_entry : Function.Bijective (Sum.elim (exit A) (entry A)) := by
  refine ⟨?_, fun d => ?_⟩
  · rintro (p | p) (q | q) h
    · rw [← strandOf_exit A p, ← strandOf_exit A q]
      exact congrArg (fun d => Sum.inl (strandOf d)) h
    · exact absurd h.symm (entry_ne_exit A q p)
    · exact absurd h (entry_ne_exit A p q)
    · rw [← strandOf_entry A p, ← strandOf_entry A q]
      exact congrArg (fun d => Sum.inr (strandOf d)) h
  · rcases eq_exit_or_eq_entry A d with h | h
    exacts [⟨.inl _, h.symm⟩, ⟨.inr _, h.symm⟩]

/-- **The components of the diagram are the circles of the Gauss diagram.** -/
theorem numComponents_toLinkDiagram :
    AbstractLinkDiagram.Sanity.numComponents (toLinkDiagram A).toAbstractLinkDiagram =
      A.numCircles := by
  have h : Diagram.numCycles
      (AbstractLinkDiagram.Sanity.across (toLinkDiagram A).toAbstractLinkDiagram *
        Function.Involutive.toPerm (toLinkDiagram A).edge (toLinkDiagram A).edge_edge) =
      Diagram.numCycles (Equiv.Perm.sumCongr A.next A.next⁻¹) := by
    rw [Diagram.numCycles_eq_natCard, Diagram.numCycles_eq_natCard]
    refine (Equiv.Perm.card_cycles_eq_of_equiv (Equiv.ofBijective _ (bijective_exit_entry A))
      fun x => ?_).symm
    rcases x with p | p
    · have h2 : ∀ i : ZMod 4, i = i + 2 + 2 := by decide
      refine Eq.trans ?_ (congrArg (AbstractLinkDiagram.Sanity.across _) (edge_exit A p)).symm
      exact Prod.ext rfl (h2 _)
    · exact (congrArg (AbstractLinkDiagram.Sanity.across _) (edge_entry A p)).symm
  rw [AbstractLinkDiagram.Sanity.numComponents, h, Diagram.numCycles_sumCongr,
    Diagram.numCycles_inv, ← two_mul, Nat.mul_div_cancel_left _ two_pos,
    Diagram.numCycles_eq_natCard]
  rfl

/-! ### Examples -/

/-- The diagram of circles without arrows consists of circles without crossings. -/
theorem toLinkDiagram_circles (n : ℕ) :
    toLinkDiagram (circles n) = OrientedAbstractLinkDiagram.circles n := by
  have key : ∀ X : OrientedAbstractLinkDiagram, X.numCrossings = 0 →
      X = OrientedAbstractLinkDiagram.circles X.loops := by
    rintro ⟨⟨m, e, _, _, o, _, l⟩, d, _, _⟩ (rfl : m = 0)
    obtain rfl : e = id := funext fun x => x.1.elim0
    obtain rfl : o = fun _ => true := funext fun x => x.1.elim0
    obtain rfl : d = fun _ => true := funext fun x => x.1.elim0
    rfl
  exact key _ rfl

instance (X Y : OrientedAbstractLinkDiagram) : Decidable (SameDirected X Y) := by
  unfold SameDirected
  infer_instance

/-- The Gauss diagrams of the trefoils give the trefoils. -/
theorem sameDirected_trefoil :
    SameDirected (toLinkDiagram (trefoil 1)) (AbstractLinkDiagram.Sanity.ofOriented
      (Diagram.BasicTest.trefoil false) (Diagram.BasicTest.trefoilOrientation false)) := by
  decide +kernel

/-- One arrow between two circles gives the virtual Hopf link, positive or negative. -/
theorem sameDirected_virtualHopf :
    SameDirected (toLinkDiagram (virtualHopf 1)) (AbstractLinkDiagram.Sanity.directedHopf true) ∧
      SameDirected (toLinkDiagram (virtualHopf (-1)))
        (AbstractLinkDiagram.Sanity.directedHopf false) := by
  decide +kernel

/-! ### The ribbon graph -/

/-- The half-edges of the ribbon graph of a Gauss diagram are the ends of the arcs of the diagram:
the side after an arrow end is the end at which its strand leaves the crossing, the side before it
the end at which the strand arrives.  The edges are the arcs, and the cyclic orders are the same. -/
theorem ribbonGraph_eq {n : ℕ} (D : GaussDiagramB n) :
    ∃ φ : (Fin D.arrows × Bool) × Bool ≃ Fin D.arrows × ZMod 4,
      (∀ p, φ (p, true) = exit D.toLinkGauss p ∧ φ (p, false) = entry D.toLinkGauss p) ∧
      (∀ x, (toLinkDiagram D.toLinkGauss).edge (φ x) = φ (D.ribbonGraph.flip x)) ∧
      ∀ x, Diagram.quarterTurn D.arrows (φ x) = φ (D.ribbonGraph.next x) := by
  let φ : (Fin D.arrows × Bool) × Bool ≃ Fin D.arrows × ZMod 4 :=
    ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans ((Equiv.sumComm _ _).trans
      (Equiv.ofBijective _ (bijective_exit_entry D.toLinkGauss)))
  refine ⟨φ, fun p => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨p, _ | _⟩
    exacts [edge_entry D.toLinkGauss p, edge_exit D.toLinkGauss p]
  · rintro ⟨⟨a, b⟩, s⟩
    have h1 : ∀ x : (Fin D.arrows × Bool) × Bool, (φ x).1 = x.1.1 := by
      rintro ⟨p, _ | _⟩ <;> rfl
    refine Prod.ext ((h1 _).trans (h1 (D.ribbonGraph.next ((a, b), s))).symm) ?_
    have key : ∀ (u : ℤˣ) (b s : Bool),
        (if s then (if b then 2 else ((u : ℤ) : ZMod 4))
          else (if b then 2 else ((u : ℤ) : ZMod 4)) + 2) + 1 =
        if (GaussDiagramB.crossingTurn u (b, s)).2 then
          (if (GaussDiagramB.crossingTurn u (b, s)).1 then 2 else ((u : ℤ) : ZMod 4))
          else (if (GaussDiagramB.crossingTurn u (b, s)).1 then 2 else ((u : ℤ) : ZMod 4)) + 2 := by
      decide
    have h : ∀ x : (Fin D.arrows × Bool) × Bool, (φ x).2 =
        if x.2 then (if x.1.2 then 2 else ((D.sign x.1.1 : ℤ) : ZMod 4))
          else (if x.1.2 then 2 else ((D.sign x.1.1 : ℤ) : ZMod 4)) + 2 := by
      rintro ⟨p, _ | _⟩ <;> rfl
    exact (congrArg (· + 1) (h _)).trans ((key (D.sign a) b s).trans
      (h (D.ribbonGraph.next ((a, b), s))).symm)

end Published3.GaussDiagram
