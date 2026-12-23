/-
Tests for ribbon graphs with half-twisted edges and local switching.
-/
import Canon.Published3.Combinatorics.TwistedRibbonGraph
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for ribbon graphs with half-twisted edges

The boundary of the surface of a ribbon graph with half-twisted edges consists of the sides of the
bands and of the arcs of the discs between two neighbouring bands.  The side of the band of a
half-edge `h` on which the next half-edge lies is written `(h, true)`, the other side `(h, false)`.

* Going along a side of a band and going along an arc of a disc are involutions; together they run
  through the boundary circles.
* One vertex with one loop is an annulus, with two boundary circles, if the loop is flat, and a
  Möbius band, with one boundary circle, if it is half-twisted.
* Local switching keeps the boundary circles: it only exchanges the names of the two sides at the
  vertices that are switched.
* Switching at `S` and then at `T` is switching at the vertices that lie in exactly one of them; so
  switching twice at the same vertices changes nothing.
* The twist of a loop is not changed by a switching, so a Möbius band never becomes flat; a
  half-twisted edge with two different ends becomes flat by switching at one of them.
* Ribbon graphs are the case without half-twisted edges; the number of ends of half-twisted edges is
  even.
* The theta graph with one half-twisted edge, switched at one of its vertices.
-/

namespace Published3.Combinatorics.TwistedRibbonGraphSanity

open TwistedRibbonGraph

variable {V H : Type*} [Finite V] [Finite H]

/-- Going along a side of a band, from the end `h` of its edge to the other end. -/
def band (G : TwistedRibbonGraph V H) (x : H × Bool) : H × Bool :=
  (G.flip x.1, xor x.2 (!G.twisted x.1))

/-- Going along the boundary of the disc of a vertex, from a side of a band to the side of the
neighbouring band. -/
def corner (G : TwistedRibbonGraph V H) (x : H × Bool) : H × Bool :=
  if x.2 then (G.next x.1, false) else (G.next.symm x.1, true)

/-- The two sides lie on one boundary circle of the surface. -/
def OnOneCircle (G : TwistedRibbonGraph V H) : H × Bool → H × Bool → Prop :=
  Relation.EqvGen fun x y => y = band G x ∨ y = corner G x

/-- **Going along a side of a band and back** leads to the side where one started. -/
theorem band_band (G : TwistedRibbonGraph V H) (x : H × Bool) : band G (band G x) = x := by
  obtain ⟨h, ε⟩ := x
  simp [band, G.flip_flip, G.twisted_flip]

/-- Going along an arc of a disc and back leads to the side where one started. -/
theorem corner_corner (G : TwistedRibbonGraph V H) (x : H × Bool) :
    corner G (corner G x) = x := by
  obtain ⟨h, ε⟩ := x
  cases ε <;> simp [corner]

/-- **The ends of half-twisted edges come in pairs**, so their number is even. -/
theorem even_card_twisted (G : TwistedRibbonGraph V H) :
    Even (Nat.card {h // G.twisted h = true}) := by
  classical
  have := Fintype.ofFinite {h // G.twisted h = true}
  let f : {h // G.twisted h = true} → {h // G.twisted h = true} := fun h =>
    ⟨G.flip h, by rw [G.twisted_flip, h.2]⟩
  have hf : Function.Involutive f := fun h => Subtype.ext (G.flip_flip h)
  have h2 : hf.toPerm ^ 2 = 1 := Equiv.ext fun h => hf h
  have hs : hf.toPerm.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun h =>
    Equiv.Perm.mem_support.2 fun h0 => G.flip_ne h (congrArg Subtype.val h0)
  have hd := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ] at hd
  rw [Nat.card_eq_fintype_card]
  exact (even_iff_two_dvd).2 hd

/-! ### Switching -/

/-- **Switching keeps the surface**: with the two sides exchanged at the switched vertices, the
bands and the arcs of the discs are the same as before. -/
theorem switch_band_corner (G : TwistedRibbonGraph V H) (S : V → Bool) (h : H) (ε : Bool) :
    band (G.switch S) (h, xor ε (S (G.vert h))) =
        ((band G (h, ε)).1, xor (band G (h, ε)).2 (S (G.vert (band G (h, ε)).1))) ∧
      corner (G.switch S) (h, xor ε (S (G.vert h))) =
        ((corner G (h, ε)).1, xor (corner G (h, ε)).2 (S (G.vert (corner G (h, ε)).1))) := by
  constructor
  · simp only [band, switch, Prod.mk.injEq, true_and]
    cases ε <;> cases G.twisted h <;> cases S (G.vert h) <;> cases S (G.vert (G.flip h)) <;> rfl
  · cases ε <;> by_cases hS : S (G.vert h) <;>
      simp [corner, switch, switchNext, hS, G.vert_next_symm, G.vert_next]

/-- The half-edge after `h` once the cyclic orders at the vertices in `S` are reversed. -/
theorem switchNext_apply (G : TwistedRibbonGraph V H) (S : V → Bool) (h : H) :
    G.switchNext S h = if S (G.vert h) then G.next.symm h else G.next h :=
  rfl

/-- Two ribbon graphs with half-twisted edges are equal when their data are. -/
theorem eq_of_data {G G' : TwistedRibbonGraph V H} (hv : G.vert = G'.vert) (hf : G.flip = G'.flip)
    (hn : G.next = G'.next) (ht : G.twisted = G'.twisted) : G = G' := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩ := G
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _⟩ := G'
  simp only at hv hf hn ht
  subst hv hf hn ht
  rfl

/-- **Two switchings** at `S` and at `T` are one switching, at the vertices that lie in exactly one
of the two sets; the switching at no vertex changes nothing. -/
theorem switch_switch (G : TwistedRibbonGraph V H) (S T : V → Bool) :
    (G.switch S).switch T = G.switch (fun v => xor (S v) (T v)) ∧
      G.switch (fun _ => false) = G := by
  constructor
  · refine eq_of_data rfl rfl (Equiv.ext fun h => ?_) (funext fun h => ?_)
    · have h1 : (G.switchNext S).symm h =
          if S (G.vert h) then G.next h else G.next.symm h := rfl
      by_cases hS : S (G.vert h) <;> by_cases hT : T (G.vert h) <;>
        simp [switch, switchNext_apply, h1, hS, hT]
    · simp only [switch]
      cases G.twisted h <;> cases S (G.vert h) <;> cases T (G.vert h) <;>
        cases S (G.vert (G.flip h)) <;> cases T (G.vert (G.flip h)) <;> rfl
  · refine eq_of_data rfl rfl (Equiv.ext fun h => ?_) (funext fun h => ?_)
    · simp [switch, switchNext]
    · simp [switch]

/-- Two sides on one boundary circle lie on one boundary circle after a switching. -/
theorem onOneCircle_switch (G : TwistedRibbonGraph V H) (S : V → Bool) {x y : H × Bool}
    (h : OnOneCircle G x y) :
    OnOneCircle (G.switch S) (x.1, xor x.2 (S (G.vert x.1))) (y.1, xor y.2 (S (G.vert y.1))) := by
  induction h with
  | rel x y hxy =>
    refine Relation.EqvGen.rel _ _ ?_
    have h1 := switch_band_corner G S x.1 x.2
    rcases hxy with rfl | rfl
    · exact Or.inl h1.1.symm
    · exact Or.inr h1.2.symm
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **Switching keeps the boundary circles**: two sides lie on one boundary circle exactly when they
do so after the switching. -/
theorem onOneCircle_switch_iff (G : TwistedRibbonGraph V H) (S : V → Bool) (x y : H × Bool) :
    OnOneCircle (G.switch S) (x.1, xor x.2 (S (G.vert x.1))) (y.1, xor y.2 (S (G.vert y.1))) ↔
      OnOneCircle G x y := by
  refine ⟨fun h => ?_, onOneCircle_switch G S⟩
  have h1 := onOneCircle_switch (G.switch S) S h
  rw [(switch_switch G S S).1] at h1
  simp only [bne_self_eq_false] at h1
  rw [(switch_switch G S S).2] at h1
  simpa [switch] using h1

/-- The twist of a loop is not changed by a switching. -/
theorem switch_twisted_of_loop (G : TwistedRibbonGraph V H) (S : V → Bool) {h : H}
    (hh : G.vert (G.flip h) = G.vert h) : (G.switch S).twisted h = G.twisted h := by
  simp [switch, hh]

/-- An edge with two different ends becomes flat by a switching at one of them, or at none. -/
theorem exists_switch_twisted_eq_false (G : TwistedRibbonGraph V H) {h : H}
    (hh : G.vert (G.flip h) ≠ G.vert h) : ∃ S, (G.switch S).twisted h = false := by
  classical
  refine ⟨fun v => G.twisted h && decide (v = G.vert h), ?_⟩
  simp [switch, hh]

/-! ### Ribbon graphs without half-twisted edges -/

/-- **Ribbon graphs are the case without half-twisted edges**: every ribbon graph is the underlying
ribbon graph of exactly one ribbon graph with half-twisted edges that has none. -/
theorem existsUnique_flat (G : _root_.Combinatorics.RibbonGraph V H) :
    ∃! G' : TwistedRibbonGraph V H, G'.toRibbonGraph = G ∧ ∀ h, G'.twisted h = false := by
  refine ⟨{ G with twisted := fun _ => false, twisted_flip := fun _ => rfl }, ⟨rfl, fun _ => rfl⟩,
    ?_⟩
  rintro G' ⟨rfl, h⟩
  exact eq_of_data rfl rfl rfl (funext h)

/-! ### Annulus and Möbius band -/

/-- One vertex with one loop, flat for `t = false` and half-twisted for `t = true`. -/
def loop (t : Bool) : TwistedRibbonGraph Unit (Fin 2) where
  vert := fun _ => ()
  flip := Equiv.swap 0 1
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.swap 0 1
  vert_next := fun _ => rfl
  exists_pow_next_eq := fun h h' _ => ⟨(h' - h).val, by revert h h'; decide⟩
  twisted := fun _ => t
  twisted_flip := fun _ => rfl

/-- **The annulus**: with a flat loop the two sides of the band lie on different boundary
circles. -/
theorem loop_false_not_onOneCircle : ¬ OnOneCircle (loop false) (0, true) (0, false) := by
  have key : ∀ x y, OnOneCircle (loop false) x y →
      ((x = (0, true) ∨ x = (1, false)) ↔ (y = (0, true) ∨ y = (1, false))) := by
    intro x y h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · revert x
        decide
      · revert x
        decide
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  intro h
  exact absurd ((key _ _ h).1 (Or.inl rfl)) (by decide)

/-- **The Möbius band**: with a half-twisted loop there is one boundary circle. -/
theorem loop_true_onOneCircle (x y : Fin 2 × Bool) : OnOneCircle (loop true) x y := by
  have h1 : ∀ x, OnOneCircle (loop true) x (band (loop true) x) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have h2 : ∀ x, OnOneCircle (loop true) x (corner (loop true) x) := fun x =>
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have key : ∀ x : Fin 2 × Bool, x = (0, true) ∨ x = band (loop true) (0, true) ∨
      x = corner (loop true) (0, true) ∨
      x = band (loop true) (corner (loop true) (0, true)) := by decide
  have h3 : ∀ x, OnOneCircle (loop true) (0, true) x := by
    intro x
    rcases key x with rfl | rfl | rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact h1 _
    · exact h2 _
    · exact (h2 _).trans _ _ _ (h1 _)
  exact (h3 x).symm.trans _ _ _ (h3 y)

/-- **A Möbius band does not become flat** by switching. -/
theorem switch_loop_true (S : Unit → Bool) (h : Fin 2) : ((loop true).switch S).twisted h = true :=
  switch_twisted_of_loop _ S rfl

/-! ### The theta graph -/

/-- Two vertices joined by three edges, of which the first one is half-twisted. -/
def theta : TwistedRibbonGraph (Fin 2) (Fin 2 × Fin 3) where
  vert := Prod.fst
  flip := fun p => (p.1 + 1, p.2)
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.prodCongr (Equiv.refl _) (finRotate 3)
  vert_next := by decide
  exists_pow_next_eq := fun h h' _ => ⟨(h'.2 - h.2).val, by revert h h'; decide⟩
  twisted := fun p => p.2 = 0
  twisted_flip := by decide

/-- **Example.** Switching at the first vertex reverses the cyclic order there and keeps that of the
second vertex; the first edge becomes flat and the two others half-twisted. -/
theorem theta_switch :
    (∀ i, (theta.switch fun v => v = 0).next (0, i) = (0, i - 1)) ∧
      (∀ i, (theta.switch fun v => v = 0).next (1, i) = (1, i + 1)) ∧
      ∀ h, (theta.switch fun v => v = 0).twisted h = !theta.twisted h := by
  decide

end Published3.Combinatorics.TwistedRibbonGraphSanity
