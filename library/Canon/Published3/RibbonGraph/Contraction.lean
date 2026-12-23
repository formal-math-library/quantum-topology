/-
Deletion and contraction of an edge of a ribbon graph.
-/
import Canon.Combinatorics.RibbonGraph
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Deletion and contraction of an edge of a ribbon graph

An edge `e` of a ribbon graph `G` can be deleted, and when its ends lie at two different vertices
it can be contracted.  Deletion leaves out the two half-edges of `e` from the cyclic orders at
their vertices.  Contraction turns `e` and its two vertices into one vertex, whose cyclic order
runs through the other half-edges at the first vertex and then through those at the second.

An edge is given by one of its half-edges `h`; the other one is `G.flip h`.

## Main definitions

* `Published3.RibbonGraph.delete`: the ribbon graph `G - e`.
* `Published3.RibbonGraph.contract`: the ribbon graph `G / e`.
-/

namespace Published3

namespace RibbonGraph

open Combinatorics

section Perm

variable {H : Type*} [DecidableEq H] {σ : Equiv.Perm H} {a b x y : H}

/-- The permutation `σ` with the point `a` taken out of its cycle: `a` becomes a fixed point, and
the point that `σ` sends to `a` goes to `σ a` instead. -/
def takeOut (σ : Equiv.Perm H) (a : H) : Equiv.Perm H :=
  Equiv.swap a (σ a) * σ

theorem takeOut_self : takeOut σ a a = a := by
  simp [takeOut]

theorem takeOut_apply (hx : x ≠ a) : takeOut σ a x = if σ x = a then σ a else σ x := by
  have h : σ x ≠ σ a := fun h => hx (σ.injective h)
  by_cases hσ : σ x = a
  · simp [takeOut, hσ]
  · simp [takeOut, hσ, Equiv.swap_apply_of_ne_of_ne hσ h]

/-- Two points of a cycle stay on one cycle when a third point is taken out of it. -/
theorem exists_pow_takeOut (hy : y ≠ a) (n : ℕ) :
    ∀ x, x ≠ a → (σ ^ n) x = y → ∃ m : ℕ, (takeOut σ a ^ m) x = y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h
    rcases n with - | n
    · exact ⟨0, h⟩
    rw [pow_succ, Equiv.Perm.mul_apply] at h
    by_cases hσ : σ x = a
    · rcases n with - | n
      · exact absurd (h.symm.trans hσ) hy
      rw [hσ, pow_succ, Equiv.Perm.mul_apply] at h
      have ha : σ a ≠ a := fun ha => hx (σ.injective (hσ.trans ha.symm))
      obtain ⟨m, hm⟩ := ih n (by omega) (σ a) ha h
      exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, takeOut_apply hx, if_pos hσ, hm]⟩
    · obtain ⟨m, hm⟩ := ih n (by omega) (σ x) hσ h
      exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, takeOut_apply hx, if_neg hσ, hm]⟩

/-- A function that is constant on the cycles of `σ` is constant on those of `takeOut σ a`. -/
theorem comp_takeOut {V : Type*} {f : H → V} (hf : ∀ x, f (σ x) = f x) (a x : H) :
    f (takeOut σ a x) = f x := by
  by_cases hx : x = a
  · rw [hx, takeOut_self]
  · rw [takeOut_apply hx]
    split_ifs with h
    · rw [hf, ← h, hf]
    · exact hf x

/-- The permutation that `σ` induces on the points other than `a` and `b`, both of which are taken
out of their cycles. -/
def induced (σ : Equiv.Perm H) (a b : H) : Equiv.Perm {x // x ≠ a ∧ x ≠ b} :=
  (takeOut (takeOut σ a) b).subtypePerm fun x => by
    have ha : takeOut (takeOut σ a) b a = a := by
      by_cases hab : a = b
      · rw [hab, takeOut_self]
      · rw [takeOut_apply hab, takeOut_self, if_neg hab]
    refine and_congr (not_congr ⟨fun h => ?_, fun h => h ▸ ha⟩)
      (not_congr ⟨fun h => ?_, fun h => h ▸ takeOut_self⟩)
    · exact (takeOut (takeOut σ a) b).injective (h.trans ha.symm)
    · exact (takeOut (takeOut σ a) b).injective (h.trans takeOut_self.symm)

theorem exists_pow_induced (x y : {x // x ≠ a ∧ x ≠ b}) (h : ∃ n : ℕ, (σ ^ n) x = y) :
    ∃ n : ℕ, (induced σ a b ^ n) x = y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := exists_pow_takeOut y.2.1 n x x.2.1 hn
  obtain ⟨k, hk⟩ := exists_pow_takeOut y.2.2 m x x.2.2 hm
  refine ⟨k, Subtype.ext ?_⟩
  rw [induced, Equiv.Perm.subtypePerm_pow]
  exact hk

end Perm

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H) {h : H}

/-- The other end of an edge that is not the edge of `h` is not an end of the edge of `h`. -/
theorem flip_ne_and_ne {x : H} (hx : x ≠ h ∧ x ≠ G.flip h) :
    G.flip x ≠ h ∧ G.flip x ≠ G.flip h :=
  ⟨fun e => hx.2 (by rw [← e, G.flip_flip]),
    fun e => hx.1 (by rw [← G.flip_flip x, e, G.flip_flip])⟩

/-- The ribbon graph `G - e` obtained from the ribbon graph `G` by deleting the edge `e` with the
half-edges `h` and `flip h`.  The vertices and the other edges stay, and the two half-edges of `e`
are left out of the cyclic orders at their vertices: a half-edge that was followed by one of them
is now followed by the next half-edge that remains.

See more: dfkls-jones-polynomial-graphs p.8
Convention: the edge is given by one of its two half-edges; it may be a loop; a vertex may become isolated. -/
def delete [DecidableEq H] (h : H) : RibbonGraph V {x // x ≠ h ∧ x ≠ G.flip h} where
  vert x := G.vert x
  flip x := ⟨G.flip x, flip_ne_and_ne G x.2⟩
  flip_flip x := Subtype.ext (G.flip_flip x)
  flip_ne x e := G.flip_ne x (congrArg Subtype.val e)
  next := induced G.next h (G.flip h)
  vert_next x := comp_takeOut (comp_takeOut G.vert_next h) (G.flip h) x
  exists_pow_next_eq x y e := exists_pow_induced x y (G.exists_pow_next_eq x y e)

/-- Exchanging the successors of two half-edges at different vertices makes one cycle of the cyclic
orders at these vertices. -/
theorem exists_pow_mul_swap [DecidableEq H] {a b x y : H} (hab : G.vert a ≠ G.vert b)
    (e : G.vert x = G.vert y ∨
      (G.vert x = G.vert a ∨ G.vert x = G.vert b) ∧ (G.vert y = G.vert a ∨ G.vert y = G.vert b)) :
    ∃ n : ℕ, ((G.next * Equiv.swap a b) ^ n) x = y := by
  set ρ := G.next * Equiv.swap a b with hρ
  have hρa : ρ a = G.next b := by simp [hρ]
  have hρb : ρ b = G.next a := by simp [hρ]
  have hρx : ∀ z, z ≠ a → z ≠ b → ρ z = G.next z := fun z h1 h2 => by
    simp [hρ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hvert : ∀ (n : ℕ) (z : H), G.vert ((G.next ^ n) z) = G.vert z := fun n z => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, G.vert_next, ih]
  -- the half-edges at the vertex of `b` lie on the cycle of `a`
  have h1 : ∀ n : ℕ, ρ.SameCycle a ((G.next ^ (n + 1)) b) := by
    intro n
    induction n with
    | zero => rw [zero_add, pow_one, ← hρa]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set z := (G.next ^ (n + 1)) b with hz
      have hza : z ≠ a := fun e => hab ((congrArg G.vert e).symm.trans (hvert _ _))
      by_cases hzb : z = b
      · rw [hzb, ← hρa]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      · rw [← hρx z hza hzb]; exact Equiv.Perm.sameCycle_apply_right.2 ih
  have h2 : ρ.SameCycle a b := by
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq (G.next b) b (G.vert_next _)
    have := h1 n
    rwa [pow_succ, Equiv.Perm.mul_apply, hn] at this
  have h3 : ∀ z, ρ.SameCycle z (G.next z) := fun z => by
    by_cases hza : z = a
    · rw [hza, ← hρb]; exact Equiv.Perm.sameCycle_apply_right.2 h2
    by_cases hzb : z = b
    · rw [hzb, ← hρa]; exact Equiv.Perm.sameCycle_apply_right.2 h2.symm
    · rw [← hρx z hza hzb]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  have h4 : ∀ z w, G.vert z = G.vert w → ρ.SameCycle z w := fun z w hzw => by
    obtain ⟨n, rfl⟩ := G.exists_pow_next_eq z w hzw
    clear hzw
    induction n with
    | zero => exact .refl _ _
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (h3 _)
  refine Equiv.Perm.SameCycle.exists_nat_pow_eq ?_
  rcases e with e | ⟨e | e, e' | e'⟩
  · exact h4 x y e
  · exact h4 x y (e.trans e'.symm)
  · exact (h4 x _ e).trans (h2.trans (h4 _ y e'.symm))
  · exact (h4 x _ e).trans (h2.symm.trans (h4 _ y e'.symm))
  · exact h4 x y (e.trans e'.symm)

variable [DecidableEq V]

/-- The vertex of `G / e` that comes from the vertex `v` of `G`, for the edge `e` of the half-edge
`h`: the two ends of `e` go to one vertex, named by the vertex of `h`, and the other vertices
stay. -/
def contractVert (hh : G.vert h ≠ G.vert (G.flip h)) (v : V) : {v // v ≠ G.vert (G.flip h)} :=
  if hv : v = G.vert (G.flip h) then ⟨G.vert h, hh⟩ else ⟨v, hv⟩

theorem contractVert_vert_flip (hh : G.vert h ≠ G.vert (G.flip h)) :
    contractVert G hh (G.vert (G.flip h)) = contractVert G hh (G.vert h) := by
  simp [contractVert, hh]

theorem eq_or_of_contractVert_eq (hh : G.vert h ≠ G.vert (G.flip h)) {v w : V}
    (e : contractVert G hh v = contractVert G hh w) :
    v = w ∨ (v = G.vert h ∨ v = G.vert (G.flip h)) ∧ (w = G.vert h ∨ w = G.vert (G.flip h)) := by
  unfold contractVert at e
  split_ifs at e with h1 h2 h2
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr ⟨Or.inr h1, Or.inl (congrArg Subtype.val e).symm⟩
  · exact Or.inr ⟨Or.inl (congrArg Subtype.val e), Or.inr h2⟩
  · exact Or.inl (congrArg Subtype.val e)

/-- The ribbon graph `G / e` obtained from the ribbon graph `G` by contracting the edge `e` with the
half-edges `h` and `flip h`, whose ends lie at two different vertices.  The edge and its two
vertices become one vertex.  The half-edges that now meet there are the other half-edges at the two
vertices, and their cyclic order is made of the two old ones: from the half-edge before `h` one goes
on to the half-edge after `flip h`, and from the half-edge before `flip h` to the half-edge after
`h`.  The other vertices, the other edges and the cyclic orders at the other vertices stay.

See more: dfkls-jones-polynomial-graphs p.8
Convention: the edge is given by one of its two half-edges `h`, and the vertex to which it is contracted keeps the name of the vertex of `h`; the edge is not a loop. -/
def contract [DecidableEq H] (h : H) (hh : G.vert h ≠ G.vert (G.flip h)) :
    RibbonGraph {v // v ≠ G.vert (G.flip h)} {x // x ≠ h ∧ x ≠ G.flip h} where
  vert x := contractVert G hh (G.vert x)
  flip x := ⟨G.flip x, flip_ne_and_ne G x.2⟩
  flip_flip x := Subtype.ext (G.flip_flip x)
  flip_ne x e := G.flip_ne x (congrArg Subtype.val e)
  next := induced (G.next * Equiv.swap h (G.flip h)) h (G.flip h)
  vert_next x := by
    have key : ∀ y, contractVert G hh (G.vert ((G.next * Equiv.swap h (G.flip h)) y)) =
        contractVert G hh (G.vert y) := fun y => by
      rw [Equiv.Perm.mul_apply, G.vert_next]
      rcases eq_or_ne y h with rfl | h1
      · rw [Equiv.swap_apply_left, contractVert_vert_flip]
      rcases eq_or_ne y (G.flip h) with rfl | h2
      · rw [Equiv.swap_apply_right, contractVert_vert_flip]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact comp_takeOut (f := fun y => contractVert G hh (G.vert y))
      (comp_takeOut (f := fun y => contractVert G hh (G.vert y)) key h) (G.flip h) x
  exists_pow_next_eq x y e :=
    exists_pow_induced x y (exists_pow_mul_swap G hh (eq_or_of_contractVert_eq G hh e))

end RibbonGraph

end Published3
