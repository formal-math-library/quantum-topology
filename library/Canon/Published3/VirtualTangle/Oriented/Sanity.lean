/-
Tests for oriented virtual tangle diagrams.
-/
import Canon.Published3.VirtualTangle.Oriented
import Canon.Published3.VirtualTangle.Diagram.Sanity
import Canon.Published3.Diagram.AbstractLinkDiagram.Sanity

/-!
# Tests for oriented virtual tangle diagrams

* Examples: the positive and the negative crossing, and the virtual Hopf link with its four
  directions, one crossing being its only one.
* Every virtual tangle diagram can be directed, as many strands come in as go out, and the signs of
  the crossings may be prescribed: they determine the over strands.
* The oriented tangle diagrams in a disk are oriented virtual tangle diagrams, with the same signs.
* To be records of one diagram is an equivalence relation that keeps the signs; the directions and
  the over strands count.
-/

namespace Published3.OrientedVirtualTangleDiagram.Sanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ}

/-! ### Examples -/

/-- The crossing of two strands that come in at the ends `0` and `1` and go out at the ends `2` and
`3`; the strand from `1` to `3` is over if `o` is true. -/
def crossing (o : Bool) : OrientedVirtualTangleDiagram 4 where
  toVirtualTangleDiagram := ⟨1, ArcDiagram.radial 4, fun _ => o⟩
  start := Sum.elim ![true, true, false, false] fun x => ![false, false, true, true] x.2
  start_pair := by decide +revert
  start_opp := by decide +revert

/-- The crossing is positive if the strand from the end `0` to the end `2` is over, and negative if
the strand from `1` to `3` is over. -/
theorem sign_crossing : (∀ c, sign (crossing false) c = 1) ∧ ∀ c, sign (crossing true) c = -1 := by
  decide

/-- The virtual Hopf link, with its two components directed as `a` and `b` say. -/
def virtualHopfLink (a b : Bool) : OrientedVirtualTangleDiagram 0 where
  toVirtualTangleDiagram := VirtualTangleDiagram.Sanity.virtualHopfLink
  start := Sum.elim Fin.elim0 fun x => ![a, b, !a, !b] x.2
  start_pair := by revert a b; decide
  start_opp := by revert a b; decide

/-- The only crossing of the virtual Hopf link has both signs, according to the directions. -/
theorem sign_virtualHopfLink :
    ∀ a b c, sign (virtualHopfLink a b) c = if a = b then -1 else 1 := by
  decide

/-! ### Directions and signs -/

/-- Every virtual tangle diagram can be directed. -/
theorem exists_directed (D : VirtualTangleDiagram k) :
    ∃ X : OrientedVirtualTangleDiagram k, X.toVirtualTangleDiagram = D := by
  obtain ⟨m, rfl⟩ := VirtualTangleDiagram.Sanity.nonempty_iff_even.1 ⟨D⟩
  have h2 : ∀ p : Fin 4, p + 2 + 2 = p ∧ p + 2 ≠ p := by decide
  let t : ArcEnd (Fin D.numCrossings) (fun _ => 4) (m + m) → ArcEnd _ (fun _ => 4) (m + m) :=
    Sum.map Fin.rev fun x => ⟨x.1, x.2 + 2⟩
  have ht : ∀ x, t (t x) = x := by
    rintro (q | ⟨c, p⟩)
    · simp [t]
    · simp [t, (h2 p).1]
  have ht' : ∀ x, t x ≠ x := by
    rintro (q | ⟨c, p⟩) h
    · have h1 := congrArg Fin.val (Sum.inl_injective h)
      rw [Fin.val_rev] at h1
      omega
    · simp [t, (h2 p).2] at h
  obtain ⟨f, h3, h4⟩ := AbstractLinkDiagram.Sanity.exists_alternating
    (α := Function.Involutive.toPerm D.arcs.pair D.arcs.pair_pair)
    (τ := Function.Involutive.toPerm t ht) D.arcs.pair_pair D.arcs.pair_ne ht ht'
  exact ⟨⟨D, f, h3, fun c p => h4 (Sum.inr ⟨c, p⟩)⟩, rfl⟩

/-- As many strands come in at the ends as go out. -/
theorem card_in_eq_card_out (X : OrientedVirtualTangleDiagram k) :
    (Finset.univ.filter fun q : Fin k => X.start (Sum.inl q) = true).card =
      (Finset.univ.filter fun q : Fin k => ¬ X.start (Sum.inl q) = true).card := by
  let s : Bool → ℤ := fun b => if b = true then 1 else -1
  have hs : ∀ b, s (!b) = -s b := by decide
  have h1 : ∑ x, s (X.start x) = 0 := by
    have h : ∑ x, s (X.start (X.arcs.pair x)) = ∑ x, s (X.start x) :=
      Equiv.sum_comp (Function.Involutive.toPerm X.arcs.pair X.arcs.pair_pair)
        fun x => s (X.start x)
    simp only [X.start_pair, hs, Finset.sum_neg_distrib] at h
    omega
  have h2 : ∀ c, ∑ p : Fin 4, s (X.start (Sum.inr ⟨c, p⟩)) = 0 := fun c => by
    have h := Equiv.sum_comp (Equiv.addRight (2 : Fin 4)) fun p => s (X.start (Sum.inr ⟨c, p⟩))
    simp only [Equiv.coe_addRight, X.start_opp, hs, Finset.sum_neg_distrib] at h
    omega
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_zero fun c _ => h2 c, add_zero] at h1
  simp only [s, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1
  omega

/-- The signs of the crossings can be prescribed, and they determine the over strands. -/
theorem existsUnique_oddOver (X : OrientedVirtualTangleDiagram k) (ε : Fin X.numCrossings → ℤˣ) :
    ∃! o : Fin X.numCrossings → Bool,
      ∀ c, sign ⟨⟨X.numCrossings, X.arcs, o⟩, X.start, X.start_pair, X.start_opp⟩ c = ε c := by
  have key : ∀ (a b : Bool) (u : ℤˣ),
      ∃! o : Bool, (if (a == b) != o then (1 : ℤ) else -1) = u := by
    unfold ExistsUnique
    decide
  choose o ho ho' using fun c => key (X.start (Sum.inr ⟨c, 0⟩)) (X.start (Sum.inr ⟨c, 1⟩)) (ε c)
  exact ⟨o, ho, fun o' h => funext fun c => ho' c _ (h c)⟩

/-- The diagram with all directions reversed. -/
def reverse (X : OrientedVirtualTangleDiagram k) : OrientedVirtualTangleDiagram k where
  toVirtualTangleDiagram := X.toVirtualTangleDiagram
  start x := !X.start x
  start_pair x := by rw [X.start_pair]
  start_opp c p := by rw [X.start_opp]

/-- Reversing all directions keeps the signs of the crossings. -/
theorem sign_reverse (X : OrientedVirtualTangleDiagram k) (c : Fin X.numCrossings) :
    sign (reverse X) c = sign X c := by
  have key : ∀ a b o : Bool, (if ((!a) == !b) != o then (1 : ℤ) else -1) =
      if (a == b) != o then 1 else -1 := by
    decide
  exact key _ _ _

/-! ### Planar diagrams and diagrams without ends -/

/-- The oriented virtual tangle diagram of an oriented tangle diagram in the disk. -/
def ofPlanar {s : List Bool} (T : OrientedTangleDiagram s) :
    OrientedVirtualTangleDiagram s.length :=
  ⟨⟨T.numCrossings, T.arcs, T.oddOver⟩, T.start, T.start_pair, T.start_opp⟩

/-- The signs of the crossings are those of the tangle diagram in the disk. -/
theorem sign_ofPlanar {s : List Bool} (T : OrientedTangleDiagram s) (c : Fin T.numCrossings) :
    sign (ofPlanar T) c = T.sign c := rfl

/-- Link. Two records of one oriented tangle diagram in the plane, in the sense of
`BarNatan.OrientedTangleDiagram.Iso`, are records of one oriented virtual tangle diagram. -/
theorem isIso_ofPlanar {s : List Bool} {T T' : BarNatan.OrientedTangleDiagram s} (h : T.Iso T') :
    IsIso (ofPlanar T) (ofPlanar T') := by
  obtain ⟨e, r, eL, -, hpair, hover, hstart, -⟩ := h
  exact ⟨Fin.equiv_iff_eq.mp ⟨eL⟩, e, r, hpair, hover, hstart⟩

open VirtualTangleDiagram.Sanity in
/-- The oriented virtual tangle diagrams without ends are the oriented abstract link diagrams. -/
def closedEquiv : OrientedVirtualTangleDiagram 0 ≃ OrientedAbstractLinkDiagram where
  toFun X :=
    { toAbstractLinkDiagram := VirtualTangleDiagram.Sanity.closedEquiv X.toVirtualTangleDiagram
      out := fun d => X.start ((darts _).symm d)
      out_edge := fun d => by
        rw [← X.start_pair]
        exact congrArg X.start ((darts _).symm_apply_apply _)
      out_add_two := fun c i => X.start_opp c i }
  invFun Y :=
    { toVirtualTangleDiagram := VirtualTangleDiagram.Sanity.closedEquiv.symm Y.toAbstractLinkDiagram
      start := fun x => Y.out (darts _ x)
      start_pair := fun x => by
        rw [← Y.out_edge]
        exact congrArg Y.out ((darts _).apply_symm_apply _)
      start_opp := fun c i => Y.out_add_two c i }
  left_inv X := (OrientedVirtualTangleDiagram.mk.injEq _ _ _ _ _ _ _ _).mpr
    ⟨VirtualTangleDiagram.Sanity.closedEquiv.symm_apply_apply X.toVirtualTangleDiagram,
      heq_of_eq (funext fun x => congrArg X.start ((darts _).symm_apply_apply x))⟩
  right_inv Y := (OrientedAbstractLinkDiagram.mk.injEq _ _ _ _ _ _ _ _).mpr
    ⟨VirtualTangleDiagram.Sanity.closedEquiv.apply_symm_apply Y.toAbstractLinkDiagram,
      heq_of_eq (funext fun d => congrArg Y.out ((darts _).apply_symm_apply d))⟩

/-! ### Two records of one diagram -/

/-- To be records of one diagram is an equivalence relation. -/
theorem equivalence_isIso : Equivalence (IsIso (k := k)) where
  refl D := ⟨rfl, Equiv.refl _, fun _ => 0, fun x => by
    rw [relabel_refl_zero, relabel_refl_zero], fun c => by
      rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
      rfl, fun x => by rw [relabel_refl_zero]⟩
  symm := by
    rintro D D' ⟨hl, e, r, h, ho, hs⟩
    have key : ∀ (a b : Bool) (i : Fin 4), b = (a != decide (i = 1 ∨ i = 3)) →
        a = (b != decide (-i = 1 ∨ -i = 3)) := by
      decide
    refine ⟨hl.symm, e.symm, fun c => -r (e.symm c), fun x => ?_, fun c => key _ _ _ ?_,
      fun x => ?_⟩
    · have h1 := h (relabel e.symm (fun c => -r (e.symm c)) x)
      rw [relabel_relabel_symm] at h1
      rw [h1, relabel_symm_relabel]
    · rw [← ho, Equiv.apply_symm_apply]
    · rw [← hs, relabel_relabel_symm]
  trans := by
    rintro D D' D'' ⟨hl, e, r, h, ho, hs⟩ ⟨hl', e', r', h', ho', hs'⟩
    have key : ∀ (a b c : Bool) (i j : Fin 4), b = (a != decide (i = 1 ∨ i = 3)) →
        c = (b != decide (j = 1 ∨ j = 3)) → c = (a != decide (i + j = 1 ∨ i + j = 3)) := by
      decide
    exact ⟨hl.trans hl', e.trans e', fun c => r c + r' (e c),
      fun x => by rw [relabel_trans, relabel_trans, h', h],
      fun c => key _ _ _ _ _ (ho c) (ho' (e c)), fun x => by rw [relabel_trans, hs', hs]⟩

/-- Two records of one diagram have the same signs at corresponding crossings. -/
theorem exists_sign_eq_of_isIso {X Y : OrientedVirtualTangleDiagram k} (h : IsIso X Y) :
    ∃ e : Fin X.numCrossings ≃ Fin Y.numCrossings, ∀ c, sign Y (e c) = sign X c := by
  obtain ⟨-, e, r, -, ho, hs⟩ := h
  have key : ∀ f : Fin 4 → Bool, (∀ p, f (p + 2) = !f p) → ∀ (i : Fin 4) (o : Bool),
      (if (f 0 == f 1) != (o != decide (i = 1 ∨ i = 3)) then (1 : ℤ) else -1) =
        if (f (0 + i) == f (1 + i)) != o then 1 else -1 := by
    decide
  refine ⟨e, fun c => ?_⟩
  have h1 := key (fun p => Y.start (Sum.inr ⟨e c, p⟩)) (Y.start_opp (e c)) (r c) (X.oddOver c)
  rw [← ho] at h1
  exact h1.trans (by rw [sign, ← hs, ← hs]; rfl)

/-- The directions and the over strands count. -/
theorem not_isIso_crossing : ¬ IsIso (crossing true) (reverse (crossing true)) ∧
    ¬ IsIso (crossing true) (crossing false) := by
  decide +kernel

end Published3.OrientedVirtualTangleDiagram.Sanity
