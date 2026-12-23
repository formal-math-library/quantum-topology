import Canon.Published3.PolyhedralGluing.Weight
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for surfaces made of parallel copies of given discs

* With weight one the number of arcs is what it says, and it does not depend on the order of the
  sides.
* A system of discs is one copy of itself. The copies of a system have the expected number of arcs,
  and when they form a surface, their numbers solve the matching equations.
* In the lens space `L(n, k)` the discs at the corners `i` of the equator match when their numbers
  have the period `k`.
* Two parallel spheres around the vertex of the 3-sphere `L(1, 0)`.
-/

namespace Published3.PolyhedralGluing.DiscSystem.Sanity

variable {D : Type*} [Finite D] [DecidableEq D] {G : PolyhedralGluing D} (A : G.DiscSystem)

omit [DecidableEq D] in
private theorem disc_arc (p : Crossing A.count) : A.disc (A.arc p) = A.disc p :=
  (Quot.sound (Or.inl rfl) : A.disc p = A.disc (A.arc p)).symm

omit [DecidableEq D] in
private theorem disc_reverse (p : Crossing A.count) :
    A.disc (p.reverse G.flip A.count_flip) = A.disc p :=
  (Quot.sound (Or.inr rfl) : A.disc p = A.disc (p.reverse G.flip A.count_flip)).symm

omit [DecidableEq D] in
/-- Value. In the lens space `L(n, k)` the link of the vertices has `n` discs, one at each corner of
the equator. -/
theorem card_disc_vertexLink (n : ℕ) [NeZero n] (k : ZMod n) :
    Nat.card (lens n k).vertexLink.Disc = n := by
  let f (p : Crossing fun _ : ZMod n × Bool => 2) : ZMod n :=
    if xor p.1.2 (p.2 == 1) then p.1.1 - 1 else p.1.1
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hf : ∀ p q : Crossing fun _ : ZMod n × Bool => 2,
      q = (lens n k).vertexLink.arc p ∨
        q = p.reverse (lens n k).flip (lens n k).vertexLink.count_flip → f p = f q := by
    rintro ⟨⟨i, b⟩, j⟩ q (rfl | rfl)
    · obtain rfl | rfl := h01 j <;> cases b
      · exact (add_sub_cancel_right i 1).symm
      · rfl
      · rfl
      · exact (add_sub_cancel_right i 1).symm
    · obtain rfl | rfl := h01 j <;> cases b <;> rfl
  refine (Nat.card_congr
    { toFun := Quot.lift f hf
      invFun := fun i => (lens n k).vertexLink.disc ⟨(i, true), (1 : Fin 2)⟩
      left_inv := ?_
      right_inv := fun _ => rfl }).trans (Nat.card_zmod n)
  let A := (lens n k).vertexLink.toDiscSystem
  rintro ⟨⟨⟨i, b⟩, j⟩⟩
  obtain rfl | rfl := h01 j <;> cases b
  · exact disc_reverse A ⟨(i, false), (0 : Fin 2)⟩
  · exact disc_arc A ⟨(i, true), (0 : Fin 2)⟩
  · exact (disc_arc A ⟨(i, true), (0 : Fin 2)⟩).trans (disc_reverse A ⟨(i, false), (1 : Fin 2)⟩)
  · rfl

/-- Value. When every disc is taken once, `arcWeight` is the number of the arcs from `d` to `e`. -/
theorem arcWeight_one (d e : D) :
    A.arcWeight (fun _ => 1) d e = Nat.card {i // (A.arc ⟨d, i⟩).1 = e} := by
  rw [arcWeight, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Property. There are as many arcs from `d` to `e` as from `e` to `d`. -/
theorem arcWeight_comm {R : Type*} [AddCommMonoid R] (x : A.Disc → R) (d e : D) :
    A.arcWeight x d e = A.arcWeight x e d := by
  have hmk (d e : D) (i : Fin (A.count d)) (h : (A.arc ⟨d, i⟩).1 = e) :
      (⟨e, (A.arc ⟨d, i⟩).2.cast (congrArg A.count h)⟩ : Crossing A.count) = A.arc ⟨d, i⟩ :=
    Crossing.ext_val h.symm rfl
  refine Finset.sum_bij' (fun i hi => (A.arc ⟨d, i⟩).2.cast
    (congrArg A.count (Finset.mem_filter.1 hi).2)) (fun i hi => (A.arc ⟨e, i⟩).2.cast
    (congrArg A.count (Finset.mem_filter.1 hi).2)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, hmk _ _ _ (Finset.mem_filter.1 hi).2, A.arc_arc]
    exact ⟨Finset.mem_univ _, rfl⟩
  · intro i hi
    rw [Finset.mem_filter, hmk _ _ _ (Finset.mem_filter.1 hi).2, A.arc_arc]
    exact ⟨Finset.mem_univ _, rfl⟩
  · exact fun i hi => Fin.ext ((congrArg (fun p => (A.arc p).2.1)
      (hmk _ _ _ (Finset.mem_filter.1 hi).2)).trans
      (congrArg (fun p : Crossing A.count => p.2.1) (A.arc_arc ⟨d, i⟩)))
  · exact fun i hi => Fin.ext ((congrArg (fun p => (A.arc p).2.1)
      (hmk _ _ _ (Finset.mem_filter.1 hi).2)).trans
      (congrArg (fun p : Crossing A.count => p.2.1) (A.arc_arc ⟨e, i⟩)))
  · intro i hi
    rw [hmk _ _ _ (Finset.mem_filter.1 hi).2]
    exact congrArg x (disc_arc A _).symm

omit [DecidableEq D] in
/-- Example. A system of discs consists of one copy of each of its discs. -/
theorem isParallelCopies_one : A.IsParallelCopies (fun _ => 1) A :=
  ⟨id, fun _ => rfl, fun _ _ _ h => h, fun _ => rfl, fun q => by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun p r => Subtype.ext (p.2.trans r.2.symm)⟩, ⟨q, rfl⟩⟩⟩

/-- Property. The parallel copies have the number of arcs that `arcWeight` says. -/
theorem arcWeight_eq_of_isParallelCopies {x : A.Disc → ℕ} {S : G.DiscSystem}
    (h : A.IsParallelCopies x S) (d e : D) :
    S.arcWeight (fun _ => 1) d e = A.arcWeight x d e := by
  obtain ⟨π, h1, -, h2, h3⟩ := h
  let f (i : Fin (S.count d)) : Fin (A.count d) := (π ⟨d, i⟩).2.cast (congrArg A.count (h1 _))
  have hf (i : Fin (S.count d)) : (⟨d, f i⟩ : Crossing A.count) = π ⟨d, i⟩ :=
    Crossing.ext_val (h1 ⟨d, i⟩).symm rfl
  have h4 (i : Fin (S.count d)) : (A.arc ⟨d, f i⟩).1 = (S.arc ⟨d, i⟩).1 := by
    rw [hf, ← h2, h1]
  rw [arcWeight, Finset.sum_const, smul_eq_mul, mul_one, arcWeight,
    Finset.card_eq_sum_card_fiberwise (f := f)
      (t := Finset.univ.filter fun i => (A.arc ⟨d, i⟩).1 = e)
      (fun i hi => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (h4 i).trans (Finset.mem_filter.1 hi).2⟩)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← h3]
  refine (Nat.subtype_card (p := fun i => f i = j) _ fun i => ?_).symm.trans
    (Nat.card_congr (Equiv.ofBijective (fun i => ⟨⟨d, i.1⟩, by rw [← hf, i.2]⟩) ⟨?_, ?_⟩))
  · rw [Finset.mem_filter, Finset.mem_filter, ← h4]
    exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, h ▸ (Finset.mem_filter.1 hj).2⟩, h⟩⟩
  · exact fun i i' h => Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
  · rintro ⟨⟨d', i⟩, hp⟩
    obtain rfl : d' = d := (h1 ⟨d', i⟩).symm.trans (congrArg Sigma.fst hp)
    exact ⟨⟨i, eq_of_heq (Sigma.mk.inj ((hf i).trans hp)).2⟩, rfl⟩

/-- Non-example. The link of the vertices of `L(3, 0)` does not consist of two copies of each of its
discs: it has only one arc from each side to the next. -/
theorem not_isParallelCopies_two : ¬ (lens 3 0).vertexLink.IsParallelCopies (fun _ => 2)
    (lens 3 0).vertexLink.toDiscSystem := by
  intro h
  have h1 : 1 = 2 := arcWeight_eq_of_isParallelCopies _ h (0, true) (1, true)
  exact absurd h1 (by decide)

/-- Property. The discs of a surface, all taken equally often, solve the matching equations. -/
theorem const_mem_matchingSolutions {R : Type*} [Semiring R] (S : G.Surface) (c : R) :
    (fun _ => c) ∈ S.matchingSolutions R := by
  intro d e hd
  simp only [arcWeight, Finset.sum_const]
  refine congrArg (· • c)
    (Finset.card_equiv (Fin.revPerm.trans (finCongr (S.count_glue d))) fun i => ?_)
  have h1 := congrArg Sigma.fst (S.arc_glue ⟨d, i.rev.cast (S.count_glue d)⟩ hd)
  rw [show Crossing.reverse G.glue S.count_glue ⟨d, i.rev.cast (S.count_glue d)⟩ =
    ⟨G.glue d, i⟩ from Crossing.ext_val rfl (by
      have h2 := S.count_glue d
      have h3 := i.2
      simp only [Crossing.reverse, Fin.val_cast, Fin.val_rev]
      omega)] at h1
  rw [Finset.mem_filter, Finset.mem_filter, h1]
  exact ⟨fun h => ⟨Finset.mem_univ _, G.glue.injective h.2⟩,
    fun h => ⟨Finset.mem_univ _, congrArg G.glue h.2⟩⟩

/-- Property. When parallel copies of the discs fit together to a surface, their numbers solve the
matching equations. -/
theorem mem_matchingSolutions_of_isParallelCopies {x : A.Disc → ℕ} {S : G.Surface}
    (h : A.IsParallelCopies x S.toDiscSystem) : x ∈ A.matchingSolutions ℕ := by
  intro d e hd
  rw [← arcWeight_eq_of_isParallelCopies A h, ← arcWeight_eq_of_isParallelCopies A h]
  exact const_mem_matchingSolutions S 1 d e hd

/-- Value. When the faces have at least three sides, the numbers of the discs that cut off the
corners of the polyhedra solve the matching equations if and only if corners that meet at a glued
face have equal numbers. -/
theorem mem_matchingSolutions_vertexLink_iff {R : Type*} [Semiring R]
    (hG : ∀ d, G.next (G.next d) ≠ d) (x : G.vertexLink.Disc → R) :
    x ∈ G.vertexLink.matchingSolutions R ↔ ∀ d, G.glue d ≠ d →
      x (G.vertexLink.disc ⟨G.glue d, (0 : Fin 2)⟩) = x (G.vertexLink.disc ⟨d, (1 : Fin 2)⟩) := by
  have h1 (d e : D) : G.vertexLink.arcWeight x d e =
      (if G.next.symm d = e then x (G.vertexLink.disc ⟨d, (0 : Fin 2)⟩) else 0) +
        if G.next d = e then x (G.vertexLink.disc ⟨d, (1 : Fin 2)⟩) else 0 := by
    rw [arcWeight, Finset.sum_filter]
    exact Fin.sum_univ_two _
  have h2 (d e : D) (hd : G.glue d ≠ d) : G.vertexLink.arcWeight x (G.glue d) (G.glue e) =
      (if G.next.symm d = e then x (G.vertexLink.disc ⟨G.glue d, (1 : Fin 2)⟩) else 0) +
        if G.next d = e then x (G.vertexLink.disc ⟨G.glue d, (0 : Fin 2)⟩) else 0 := by
    have h3 : G.next.symm (G.glue d) = G.glue (G.next d) := by
      rw [Equiv.symm_apply_eq, G.next_glue_next d hd]
    simp only [h1, h3, G.next_glue hd, G.glue.injective.eq_iff]
    exact add_comm _ _
  constructor
  · intro h d hd
    have h3 := h d (G.next d) hd
    have h4 : G.next.symm d ≠ G.next d := fun h4 => hG d ((Equiv.symm_apply_eq _).1 h4).symm
    rwa [h2 _ _ hd, h1, if_neg h4, if_neg h4, zero_add, zero_add, if_pos rfl, if_pos rfl] at h3
  · intro h d e hd
    have h3 := h (G.glue d) (by rw [G.glue_glue]; exact hd.symm)
    rw [G.glue_glue] at h3
    rw [h2 _ _ hd, h1, h d hd, h3]

/-- Two parallel spheres around the vertex of the 3-sphere `L(1, 0)`, which is a ball whose surface
is cut by one loop into two faces that are glued. -/
def twoSpheres : (lens 1 0).DiscSystem where
  count _ := 4
  arc p := ⟨p.1, p.2.rev⟩
  count_flip _ := rfl
  arc_arc := by decide
  arc_ne := by decide
  sameCycle_arc _ := Equiv.Perm.SameCycle.refl _ _
  passes_arc := by
    have h1 : ∀ p : Crossing fun _ : ZMod 1 × Bool => 4, ∃ j < 5,
        ((lens 1 0).nextPlace fun _ => 4)^[j] p.place = Crossing.place ⟨p.1, p.2.rev⟩ := by decide
    intro p q
    rw [passes_iff _ (h1 p), passes_iff _ (h1 p)]
    revert p q
    decide

/-- Example. These are two copies of each disc of the link of the vertex. -/
theorem isParallelCopies_twoSpheres :
    (lens 1 0).vertexLink.IsParallelCopies (fun _ => 2) twoSpheres := by
  let π (p : Crossing fun _ : ZMod 1 × Bool => 4) : Crossing fun _ : ZMod 1 × Bool => 2 :=
    ⟨p.1, ⟨p.2.1 / 2, Nat.div_lt_of_lt_mul p.2.2⟩⟩
  have h1 : ∀ (d : ZMod 1 × Bool) (i : Fin 4),
      d = ((lens 1 0).vertexLink.arc (π ⟨d, i⟩)).1 ∧
        i.rev.1 / 2 = ((lens 1 0).vertexLink.arc (π ⟨d, i⟩)).2.1 := by decide
  have h2 : ∀ q, (Finset.univ.filter fun p => π p = q).card = 2 := by decide
  have h3 (q : Crossing fun _ : ZMod 1 × Bool => 2) : Nat.card {p // π p = q} = 2 :=
    (Nat.subtype_card _ fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans
      (h2 q)
  exact ⟨π, fun _ => rfl, fun _ _ _ h => Nat.div_le_div_right h,
    fun p => Crossing.ext_val (h1 p.1 p.2).1 (h1 p.1 p.2).2, h3⟩

end Published3.PolyhedralGluing.DiscSystem.Sanity
