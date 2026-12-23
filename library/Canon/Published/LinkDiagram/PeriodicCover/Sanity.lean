/-
Tests for periodic link diagrams.
-/
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.Raw.Checkerboard
import Canon.Lemmas.Links.LinkDiagram.RotationInvariant
import Canon.Published.Diagram.Trefoil
import Canon.Published.LinkDiagram.PeriodicCover

/-!
# Tests for periodic link diagrams

* `nonempty_trefoil`, `isEmpty_trefoil`: the standard diagram of the trefoil has period three, not
  period two.
* `nonempty_iff_of_numCrossings_eq_zero`: diagrams without crossings.
* `isEmpty_twoHopf`: two Hopf links side by side do not have period four.
* `nonempty_one_iff`: period one.
* `exists_of_isRotationInvariant`: the code of a plane diagram that a rotation carries to itself.
* `numCrossings_eq`, `exists_writhe_eq`: crossings and writhe are multiplied by the period.
-/

namespace Published.LinkDiagram.PeriodicCoverSanity

open _root_.Diagram

variable {p : ℕ} {D Q : PD}

/-- The image of an end does not change under the rotation. -/
theorem proj_turn_pow (h : PeriodicCover p D Q) (k : ℕ) (d : D.Dart) :
    h.proj ((h.turn ^ k) d) = h.proj d :=
  ((h.proj_eq_iff _ _).2 ⟨k, rfl⟩).symm

/-- The four ends at a crossing lie above the four ends at one crossing, in the same order. -/
theorem proj_apply (h : PeriodicCover p D Q) (c : D.Crossing) (i : ZMod 4) :
    h.proj (c, i) = ((h.proj (c, 0)).1, i + (h.proj (c, 0)).2) := by
  have key : ∀ n : ℕ, h.proj (c, n) = ((h.proj (c, 0)).1, n + (h.proj (c, 0)).2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h.proj_rot (c, n)
      rw [ih] at h1
      refine (congrArg (fun j => h.proj (c, j)) (Nat.cast_succ n)).trans (h1.trans ?_)
      refine Prod.ext rfl ?_
      change (n : ZMod 4) + _ + 1 = _
      push_cast
      ring
  simpa using key i.val

/-- Every end of the quotient diagram has `p` ends above it. -/
theorem card_fiber (h : PeriodicCover p D Q) (e : Q.Dart) :
    (Finset.univ.filter fun d => h.proj d = e).card = p := by
  obtain ⟨d, rfl⟩ := h.proj_surjective e
  have h1 : (Finset.univ.filter fun d' => h.proj d' = h.proj d) =
      (Finset.range p).image fun k => (h.turn ^ k) d := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := (h.proj_eq_iff d d').1 hd.symm
      refine ⟨k % p, Nat.mod_lt _ h.pos, ?_⟩
      have h2 : (h.turn ^ (p * (k / p))) d = d := (h.turn_pow_eq_iff _ _).2 (dvd_mul_right _ _)
      calc (h.turn ^ (k % p)) d = (h.turn ^ (k % p)) ((h.turn ^ (p * (k / p))) d) := by rw [h2]
        _ = (h.turn ^ (k % p + p * (k / p))) d := by rw [pow_add]; rfl
        _ = d' := by rw [Nat.mod_add_div, hk]
    · rintro ⟨k, -, rfl⟩
      exact proj_turn_pow h k d
  have h2 : ∀ k l, k ≤ l → l < p → (h.turn ^ k) d = (h.turn ^ l) d → k = l := by
    intro k l hkl hl he
    have h3 : (h.turn ^ (l - k)) d = d := (h.turn ^ k).injective (by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hkl, he])
    have h4 := Nat.eq_zero_of_dvd_of_lt ((h.turn_pow_eq_iff _ _).1 h3) (by omega)
    omega
  rw [h1, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk l hl he
  rw [Finset.coe_range, Set.mem_Iio] at hk hl
  rcases le_total k l with hkl | hkl
  · exact h2 k l hkl hl he
  · exact (h2 l k hkl hk he.symm).symm

/-- A periodic diagram has `p` times as many crossings as its quotient. -/
theorem numCrossings_eq (h : PeriodicCover p D Q) : D.numCrossings = p * Q.numCrossings := by
  have h1 : Fintype.card D.Dart = Fintype.card Q.Dart * p := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := h.proj) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _),
      Finset.sum_congr rfl fun e _ => card_fiber h e,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card] at h1
  linarith

/-- The quotient has at most as many components without crossings as the diagram. -/
theorem loops_le (h : PeriodicCover p D Q) : Q.loops ≤ D.loops := by
  have h1 := Nat.le_mul_of_pos_left (Q.loops - h.around) h.pos
  have h2 := h.around_le
  have h3 := h.loops_eq
  omega

/-- The arcs of the diagram with one crossing, which join its ends `0` and `1`, and `2` and `3`. -/
def curlArc : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (c, 0) => (c, 1)
  | (c, 1) => (c, 0)
  | (c, 2) => (c, 3)
  | (c, 3) => (c, 2)

instance : Fact (IsPlanarPairing curlArc) := ⟨by decide⟩

/-- The two diagrams of the unknot with one crossing. -/
def curl (right : Bool) : PD where
  numCrossings := 1
  edge := curlArc
  isOver := PD.overOfOdd fun _ => right
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

/-- The rotation of the standard diagram of the trefoil by a third of a full turn. -/
def thirdTurn : Equiv.Perm (Fin 3 × ZMod 4) := (Equiv.addRight 1).prodCongr (Equiv.refl _)

theorem thirdTurn_pow_apply (k : ℕ) (d : Fin 3 × ZMod 4) :
    (thirdTurn ^ k) d = (d.1 + Fin.ofNat 3 k, d.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    refine Prod.ext (Fin.ext ?_) rfl
    simp only [thirdTurn, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Fin.val_add,
      Fin.ofNat]
    have h : ((1 : Fin 3) : ℕ) = 1 := rfl
    omega

theorem thirdTurn_pow_eq_iff (k : ℕ) (d : Fin 3 × ZMod 4) : (thirdTurn ^ k) d = d ↔ 3 ∣ k := by
  rw [thirdTurn_pow_apply, Prod.ext_iff, and_iff_left rfl, add_eq_left, Fin.ext_iff]
  exact (Nat.dvd_iff_mod_eq_zero (m := 3)).symm

theorem exists_thirdTurn_pow_iff (d d' : Fin 3 × ZMod 4) :
    (∃ k : ℕ, (thirdTurn ^ k) d = d') ↔ d.2 = d'.2 := by
  refine ⟨?_, fun h => ⟨(d'.1 - d.1 : Fin 3), ?_⟩⟩
  · rintro ⟨k, rfl⟩
    rw [thirdTurn_pow_apply]
  · rw [thirdTurn_pow_apply]
    refine Prod.ext ?_ h
    simp

/-- The standard diagram of a trefoil knot has period three, and its quotient is a diagram with one
crossing. -/
theorem nonempty_trefoil (right : Bool) :
    Nonempty (PeriodicCover 3 (Diagram.trefoilCode right) (curl right)) := by
  have hb : ∀ c c' : (Diagram.trefoilCode right).Crossing,
      c' ∈ (Diagram.trefoilCode right).ball c (Diagram.trefoilCode right).numCrossings := by
    cases right <;> decide
  exact ⟨{
    pos := by decide
    turn := thirdTurn
    proj := fun d => ((0 : Fin 1), d.2)
    turn_rot := fun d => rfl
    turn_edge := by cases right <;> decide
    turn_pow_eq_iff := thirdTurn_pow_eq_iff
    turn_mem_ball := fun _ _ _ _ => hb _ _
    proj_surjective := fun e =>
      ⟨((0 : Fin 3), e.2), Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl⟩
    proj_eq_iff := fun d d' =>
      ⟨fun h => (exists_thirdTurn_pow_iff d d').2 (Prod.ext_iff.1 h).2,
        fun h => Prod.ext rfl ((exists_thirdTurn_pow_iff d d').1 h)⟩
    proj_rot := fun d => rfl
    proj_edge := by cases right <;> decide
    isOver_proj := by cases right <;> decide
    around := 0
    around_le := le_rfl
    loops_eq := rfl }⟩

/-- The standard diagram of a trefoil knot does not have period two. -/
theorem isEmpty_trefoil (right : Bool) (Q : PD) :
    IsEmpty (PeriodicCover 2 (Diagram.trefoilCode right) Q) := by
  refine ⟨fun h => ?_⟩
  have h1 : 3 = 2 * Q.numCrossings := numCrossings_eq h
  omega

/-- Without crossings a diagram covers another one exactly when some of the components of the latter
surround the centre, with one component above each, and the others have `p` components above
them. -/
theorem nonempty_iff_of_numCrossings_eq_zero (hp : 0 < p) (hD : D.numCrossings = 0)
    (hQ : Q.numCrossings = 0) :
    Nonempty (PeriodicCover p D Q) ↔ ∃ a b, Q.loops = a + b ∧ D.loops = a + p * b := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.around, Q.loops - h.around, (Nat.add_sub_cancel' h.around_le).symm, h.loops_eq⟩
  · rintro ⟨a, b, hQl, hDl⟩
    have : IsEmpty D.Crossing := by rw [PD.Crossing, hD]; infer_instance
    have : IsEmpty Q.Crossing := by rw [PD.Crossing, hQ]; infer_instance
    exact ⟨{
      pos := hp
      turn := 1
      proj := isEmptyElim
      turn_rot := isEmptyElim
      turn_edge := isEmptyElim
      turn_pow_eq_iff := fun _ => isEmptyElim
      turn_mem_ball := fun _ => isEmptyElim
      proj_surjective := isEmptyElim
      proj_eq_iff := isEmptyElim
      proj_rot := isEmptyElim
      proj_edge := isEmptyElim
      isOver_proj := isEmptyElim
      around := a
      around_le := by omega
      loops_eq := by rw [hDl, hQl, Nat.add_sub_cancel_left] }⟩

/-- Period one means that the codes differ by a relabelling. -/
theorem nonempty_one_iff : Nonempty (PeriodicCover 1 D Q) ↔ D.Iso Q := by
  constructor
  · rintro ⟨h⟩
    have hinj : Function.Injective h.proj := fun d d' hd => by
      obtain ⟨k, hk⟩ := (h.proj_eq_iff d d').1 hd
      rw [← hk, (h.turn_pow_eq_iff k d).2 (one_dvd k)]
    have he : Function.Bijective fun c : D.Crossing => (h.proj (c, 0)).1 := by
      refine ⟨fun c c' hc => ?_, fun c => ?_⟩
      · have h1 : h.proj (c', (h.proj (c, 0)).2 - (h.proj (c', 0)).2) = h.proj (c, 0) := by
          rw [proj_apply, sub_add_cancel]
          exact Prod.ext hc.symm rfl
        exact (congrArg Prod.fst (hinj h1)).symm
      · obtain ⟨d, hd⟩ := h.proj_surjective (c, 0)
        exact ⟨d.1, by rw [← Prod.mk.eta (p := d), proj_apply] at hd; exact congrArg Prod.fst hd⟩
    refine ⟨by rw [h.loops_eq, one_mul, Nat.add_sub_cancel' h.around_le],
      Equiv.ofBijective _ he, fun c => (h.proj (c, 0)).2, fun c i => ?_, fun c i => ?_⟩
    · exact ((congrArg Q.edge (proj_apply h c i)).symm.trans (h.proj_edge (c, i)).symm).trans
        (proj_apply h _ _)
    · exact (congrArg Q.isOver (proj_apply h c i)).symm.trans (h.isOver_proj (c, i))
  · rintro ⟨hl, e, r, he, ho⟩
    refine ⟨{
      pos := one_pos
      turn := 1
      proj := fun d => (e d.1, d.2 + r d.1)
      turn_rot := fun _ => rfl
      turn_edge := fun _ => rfl
      turn_pow_eq_iff := fun k d => by simp
      turn_mem_ball := fun k d h => absurd (one_dvd k) h
      proj_surjective := fun d => ⟨(e.symm d.1, d.2 - r (e.symm d.1)), by simp⟩
      proj_eq_iff := fun d d' => ?_
      proj_rot := fun d => Prod.ext rfl (add_right_comm _ _ _)
      proj_edge := fun d => (he d.1 d.2).symm
      isOver_proj := fun d => ho d.1 d.2
      around := Q.loops
      around_le := le_rfl
      loops_eq := by rw [Nat.sub_self, hl]; rfl }⟩
    constructor
    · intro h
      have h1 := Prod.ext_iff.1 h
      have h2 : d.1 = d'.1 := e.injective h1.1
      refine ⟨0, Prod.ext h2 ?_⟩
      have h3 := h1.2
      rw [h2] at h3
      exact add_right_cancel h3
    · rintro ⟨k, hk⟩
      rw [one_pow] at hk
      rw [← hk]
      rfl

/-- The code of a plane diagram that the rotation by `2π / p` about the origin carries to itself has
period `p`. -/
theorem exists_of_isRotationInvariant {n : ℕ} {P : PlaneDiagram n} (hP : P.IsRotationInvariant p)
    {o : D.Orientation} (h : D.Presents o P) : ∃ Q : PD, Nonempty (PeriodicCover p D Q) :=
  exists_periodicCover hP h

/-- An orientation of the quotient gives one of the periodic diagram, with `p` times the writhe. -/
theorem exists_writhe_eq (h : PeriodicCover p D Q) (o : Q.Orientation) :
    ∃ o' : D.Orientation, (∀ d, o'.out d = o.out (h.proj d)) ∧ D.writhe o' = p * Q.writhe o := by
  let o' : D.Orientation :=
    { out := fun d => o.out (h.proj d)
      out_edge := fun d => by rw [h.proj_edge, o.out_edge]
      out_opp := fun d => by
        rw [← o.out_opp]
        refine congrArg o.out ((proj_apply h _ _).trans ?_)
        rw [PD.opp, ← Prod.mk.eta (p := d), proj_apply h d.1 d.2]
        exact Prod.ext rfl (add_right_comm _ _ _)
      loopDir := fun _ => true }
  refine ⟨o', fun _ => rfl, ?_⟩
  have h1 : ∀ d : D.Dart, D.sign o' d.1 = Q.sign o (h.proj d).1 := fun d => by
    have h2 : ∀ i, ((h.proj d).1, i + (h.proj (d.1, 0)).2) = h.proj (d.1, i) := fun i => by
      rw [proj_apply h d.1 i, ← Prod.mk.eta (p := d), proj_apply h d.1 d.2]
    refine (PD.sign_eq_of_dart_eq o' o d.1 (h.proj d).1 (h.proj (d.1, 0)).2 (fun i => ?_)
      fun i => ?_).symm
    · rw [h2, h.isOver_proj]
    · exact congrArg o.out (h2 i)
  have h2 : ∑ d : D.Dart, D.sign o' d.1 = p * ∑ e : Q.Dart, Q.sign o e.1 := by
    rw [Finset.sum_congr rfl fun d _ => h1 d, Finset.mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := h.proj) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_congr rfl fun d hd => congrArg (fun x : Q.Dart => Q.sign o x.1)
      (Finset.mem_filter.1 hd).2, Finset.sum_const, card_fiber, nsmul_eq_mul]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.mul_sum] at h2
  unfold PD.writhe
  push_cast at h2
  linarith

/-- No power of the rotation short of a full turn fixes a crossing. -/
theorem turn_pow_fst_ne (h : PeriodicCover p D Q) {k : ℕ} (hk : ¬ p ∣ k) (d : D.Dart) :
    ((h.turn ^ k) d).1 ≠ d.1 := fun hd => by
  refine hk ((h.turn_pow_eq_iff k d).1 (Prod.ext hd ?_))
  have h1 := proj_turn_pow h k d
  rw [← Prod.mk.eta (p := (h.turn ^ k) d), hd, proj_apply h, ← Prod.mk.eta (p := d),
    proj_apply h d.1 d.2] at h1
  exact add_right_cancel (Prod.ext_iff.1 h1).2

/-- The arcs of two copies of the standard diagram of the Hopf link. -/
def twoHopfArc (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 := (![1, 0, 3, 2] d.1, 2 - d.2)

instance : Fact (IsPlanarPairing twoHopfArc) := ⟨by decide⟩

/-- The standard diagram of the Hopf link and a copy of it beside it. -/
def twoHopf : PD where
  numCrossings := 4
  edge := twoHopfArc
  isOver := PD.overOfOdd ![true, false, true, false]
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

/-- Two Hopf links side by side have no period four, although each of them has period two and they
can be exchanged: a rotation of order four whose square carries each diagram to itself would have
its centre inside both. -/
theorem isEmpty_twoHopf (Q : PD) : IsEmpty (PeriodicCover 4 twoHopf Q) := by
  refine ⟨fun h => ?_⟩
  let b : twoHopf.Crossing → Bool := fun c => c.val < 2
  have hb : ∀ c c', c' ∈ twoHopf.ball c twoHopf.numCrossings ↔ b c' = b c := by decide
  have he : ∀ d, b (twoHopf.edge d).1 = b d.1 := by decide
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hr : ∀ c i, (h.turn (c, i)).1 = (h.turn (c, 0)).1 := fun c i => by
    have h1 := fun j : ZMod 4 => congrArg Prod.fst (h.turn_rot (c, j))
    rcases h4 i with rfl | rfl | rfl | rfl
    · rfl
    · exact h1 0
    · exact (h1 1).trans (h1 0)
    · exact (h1 2).trans ((h1 1).trans (h1 0))
  have ht : ∀ d, b (h.turn (twoHopf.edge d)).1 = b (h.turn d).1 := fun d => by
    rw [h.turn_edge, he]
  let c0 : twoHopf.Crossing := (0 : Fin 4)
  let c2 : twoHopf.Crossing := (2 : Fin 4)
  have hc : ∀ d, b (h.turn d).1 = if b d.1 then b (h.turn (c0, 0)).1 else b (h.turn (c2, 0)).1 := by
    rintro ⟨c, i⟩
    have h1 : b (h.turn (c, 0)).1 =
        if b c then b (h.turn (c0, 0)).1 else b (h.turn (c2, 0)).1 := by
      have h5 : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
      rcases h5 c with rfl | rfl | rfl | rfl
      · rfl
      · exact (ht (c0, 2)).trans (congrArg b (hr c0 2))
      · rfl
      · exact (ht (c2, 2)).trans (congrArg b (hr c2 2))
    rw [hr c i]
    exact h1
  have h2 : b (h.turn (c0, 0)).1 ≠ b (h.turn (c2, 0)).1 := fun heq => by
    have h1 : ∀ d : twoHopf.Dart, b d.1 = b (h.turn (c0, 0)).1 := fun d => by
      rw [← h.turn.apply_symm_apply d, hc, ← heq, ite_self]
    exact absurd ((h1 (c0, 0)).trans (h1 (c2, 0)).symm) (by decide)
  have n1 : ∀ d, (h.turn d).1 ≠ d.1 := turn_pow_fst_ne h (k := 1) (by decide)
  have n2 : ∀ d, (h.turn (h.turn d)).1 ≠ d.1 := turn_pow_fst_ne h (k := 2) (by decide)
  by_cases h3 : b (h.turn (c0, 0)).1 = true
  · have h1 : ∀ d, b (h.turn d).1 = b d.1 := fun d => by
      rw [h3] at h2
      rw [hc, h3, Bool.eq_false_of_not_eq_true (Ne.symm h2)]
      cases b d.1 <;> rfl
    have key : ∀ x y : Fin 4, decide (x.val < 2) = true → decide (y.val < 2) = true →
        x ≠ 0 → y ≠ 0 → y = x := by decide
    exact n1 _ (key _ _ (h1 (c0, 0)) ((h1 _).trans (h1 (c0, 0))) (n1 (c0, 0)) (n2 (c0, 0)))
  · have h5 : b (h.turn (h.turn (c0, 0))).1 = b c0 := by
      rw [hc, Bool.eq_false_of_not_eq_true h3]
      rw [Bool.eq_false_of_not_eq_true h3] at h2
      exact Bool.eq_true_of_not_eq_false (Ne.symm h2)
    have h6 : ∀ d, b ((h.turn ^ 2) d).1 = b d.1 → b (h.turn d).1 = b d.1 := fun d hd =>
      (hb _ _).1 (h.turn_mem_ball 2 d (by decide) ((hb _ _).2 hd))
    exact h3 (h6 (c0, 0) h5)

end Published.LinkDiagram.PeriodicCoverSanity
