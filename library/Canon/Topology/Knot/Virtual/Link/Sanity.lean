import Canon.Topology.Knot.Virtual.Link
import Canon.Topology.Knot.Virtual.Link.Widening.ExampleEmptyGaussDiagram
import Canon.Lemmas.Perm.CycleImage
import Canon.Lemmas.Perm.StepParity
import Canon.Lemmas.GaussDiagram.ToLinkGauss
import Canon.Virtual.VirtualLink
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.List
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests for Gauss diagrams on several circles and virtual links

Gauss diagrams of the unknot, of unlinks, of the trefoil, of the Hopf link and of closed braids,
and diagrams that no plane diagram gives; their numbers of circles; adjacency of arrow ends;
deletion of arrows; the sign rule of the third move; each of the three moves on examples; and
invariants of the moves that separate virtual links: the number of circles, the mixed writhe
and the odd writhe, which tells the virtual trefoil from the unknot and from the trefoil.
-/

namespace LinkGaussDiagram

open Equiv

/-! ### Counting circles -/

/-- The number of cycles of a permutation of arrow ends, fixed points included, in a form that
can be evaluated. -/
abbrev cycleCount {m : ℕ} (f : Perm (Fin m × Bool)) : ℕ :=
  (Finset.univ.image fun p => Finset.univ.filter fun q => f.SameCycle p q).card

/-- The circles are the cycles of `next` and the free circles. -/
theorem numCircles_eq (A : LinkGaussDiagram) : A.numCircles = cycleCount A.next + A.free := by
  unfold numCircles
  rw [Perm.card_cycles_eq_card_image]

/-- The Gauss diagram with `m` arrows whose circles with ends are given by the cyclic words
`words` of arrow ends, read along the circles, and which has `free` circles without ends. -/
abbrev ofWords (m : ℕ) (words : List (List (Fin m × Bool))) (sign : Fin m → ℤˣ) (free : ℕ) :
    LinkGaussDiagram :=
  ⟨m, (words.map List.formPerm).prod, sign, free⟩

theorem numCircles_ofWords (m : ℕ) (words : List (List (Fin m × Bool))) (sign : Fin m → ℤˣ)
    (free : ℕ) :
    (ofWords m words sign free).numCircles = cycleCount (words.map List.formPerm).prod + free :=
  numCircles_eq _

/-! ### Examples -/

/-- The Gauss diagram of `n` disjoint round circles: no arrow. -/
abbrev unlink (n : ℕ) : LinkGaussDiagram := ofWords 0 [] (fun a => a.elim0) n

/-- The Gauss diagram of a circle with one kink, a crossing of sign `s`. -/
abbrev kink (s : ℤˣ) : LinkGaussDiagram := ofWords 1 [[(0, false), (0, true)]] (fun _ => s) 0

/-- The Gauss diagram of the standard diagram of a trefoil whose three crossings have the sign
`s`: along the knot one meets the crossings 0, 1, 2, 0, 1, 2, alternately above and below. -/
abbrev trefoil (s : ℤˣ) : LinkGaussDiagram :=
  ofWords 3 [[(0, false), (1, true), (2, false), (0, true), (1, false), (2, true)]] (fun _ => s) 0

/-- The Gauss diagram of the Hopf link with two crossings of sign `s`: each circle passes once
above and once below the other. -/
abbrev hopf (s : ℤˣ) : LinkGaussDiagram :=
  ofWords 2 [[(0, false), (1, true)], [(0, true), (1, false)]] (fun _ => s) 0

/-- One arrow of sign `s` from one circle to another.  No plane diagram has this Gauss diagram:
two circles in the plane cross an even number of times. -/
abbrev virtualHopf (s : ℤˣ) : LinkGaussDiagram := ofWords 1 [] (fun _ => s) 0

/-- Two arrows that cross each other on one circle.  For equal signs this is the Gauss diagram
of the virtual trefoil, which no plane diagram gives. -/
abbrev crossed (s t : ℤˣ) : LinkGaussDiagram :=
  ofWords 2 [[(0, false), (1, false), (0, true), (1, true)]] ![s, t] 0

/-- Two arrows side by side on one circle: tails next to each other, heads next to each other,
and the arrows do not cross.  With opposite signs this is a circle pushed over itself. -/
abbrev bigon (s t : ℤˣ) : LinkGaussDiagram :=
  ofWords 2 [[(0, false), (1, false), (1, true), (0, true)]] ![s, t] 0

/-- Two arrows from one circle to another, tails next to each other and heads next to each
other.  With opposite signs this is one circle pushed over another. -/
abbrev overlap (s t : ℤˣ) : LinkGaussDiagram :=
  ofWords 2 [[(0, false), (1, false)], [(0, true), (1, true)]] ![s, t] 0

/-- Two kinks on one circle, one after the other. -/
abbrev twoKinks (s t : ℤˣ) : LinkGaussDiagram :=
  ofWords 2 [[(0, false), (0, true), (1, false), (1, true)]] ![s, t] 0

/-- The trefoil diagram with one more kink, the arrow `3` of sign `t`, on the arc between the
head of the arrow `2` and the tail of the arrow `0`; along the circle the tail of the new arrow
comes first if `d = false`, and its head if `d = true`. -/
abbrev kinkedTrefoil (s t : ℤˣ) (d : Bool) : LinkGaussDiagram :=
  ofWords 4 [[(0, false), (1, true), (2, false), (0, true), (1, false), (2, true), (3, d), (3, !d)]]
    ![s, s, s, t] 0

/-- The Gauss diagram of the closure of the three-strand braid `σ₁σ₂σ₁`, all crossings of sign
`s`.  The arrows `0`, `1`, `2` are the crossings in this order.  The first strand passes over the
other two, and closes up with the third, which passes under the other two; the second strand is a
circle of its own. -/
abbrev braid121 (s : Fin 3 → ℤˣ) : LinkGaussDiagram :=
  ofWords 3 [[(0, false), (1, false), (1, true), (2, true)], [(0, true), (2, false)]] s 0

/-- The Gauss diagram of the closure of the braid `σ₂σ₁σ₂`, with the crossings numbered as the
crossings of the same pairs of strands in `braid121`. -/
abbrev braid212 (s : Fin 3 → ℤˣ) : LinkGaussDiagram :=
  ofWords 3 [[(1, false), (0, false), (2, true), (1, true)], [(2, false), (0, true)]] s 0

/-- Three circles that cross in pairs, once each: the circle `0` carries the tails of the arrows
`2` and `1`, the circle `1` the head of `2` and the tail of `0`, the circle `2` the heads of `1`
and `0`.  Every circle has two ends, so each end comes right before and right after the other. -/
abbrev threeCircles (s : Fin 3 → ℤˣ) : LinkGaussDiagram :=
  ofWords 3 [[(2, false), (1, false)], [(2, true), (0, false)], [(1, true), (0, true)]] s 0

/-! ### The number of circles -/

theorem numCircles_unlink (n : ℕ) : (unlink n).numCircles = n :=
  (numCircles_ofWords _ _ _ _).trans (by
    have : cycleCount ((([] : List (List (Fin 0 × Bool))).map List.formPerm).prod) = 0 := by decide
    rw [this, Nat.zero_add])

theorem numCircles_kink (s : ℤˣ) : (kink s).numCircles = 1 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_trefoil (s : ℤˣ) : (trefoil s).numCircles = 1 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

/-- The Hopf link has two components. -/
theorem numCircles_hopf (s : ℤˣ) : (hopf s).numCircles = 2 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

/-- An arrow between two circles that carry nothing else: each end is a circle by itself. -/
theorem numCircles_virtualHopf (s : ℤˣ) : (virtualHopf s).numCircles = 2 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_crossed (s t : ℤˣ) : (crossed s t).numCircles = 1 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_bigon (s t : ℤˣ) : (bigon s t).numCircles = 1 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_overlap (s t : ℤˣ) : (overlap s t).numCircles = 2 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_twoKinks (s t : ℤˣ) : (twoKinks s t).numCircles = 1 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_kinkedTrefoil (s t : ℤˣ) (d : Bool) : (kinkedTrefoil s t d).numCircles = 1 :=
  (numCircles_ofWords _ _ _ _).trans (by revert d; decide)

/-- The closure of `σ₁σ₂σ₁` has two components. -/
theorem numCircles_braid121 (s : Fin 3 → ℤˣ) : (braid121 s).numCircles = 2 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_braid212 (s : Fin 3 → ℤˣ) : (braid212 s).numCircles = 2 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

theorem numCircles_threeCircles (s : Fin 3 → ℤˣ) : (threeCircles s).numCircles = 3 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

/-- Free circles are counted: a kink beside two round circles is a diagram on three circles. -/
theorem numCircles_kink_free (s : ℤˣ) :
    (ofWords 1 [[(0, false), (0, true)]] (fun _ => s) 2).numCircles = 3 :=
  (numCircles_ofWords _ _ _ _).trans (by decide)

/-- The round circle is a Gauss diagram: there need not be an arrow. -/
theorem exists_no_arrow_one_circle : ∃ A : LinkGaussDiagram, A.m = 0 ∧ A.numCircles = 1 :=
  ⟨unlink 1, rfl, numCircles_unlink 1⟩

/-- An arrow may join two circles that carry nothing else: each of them then has a single end. -/
theorem exists_one_arrow_two_circles :
    ∃ A : LinkGaussDiagram, A.m = 1 ∧ A.free = 0 ∧ A.numCircles = 2 :=
  ⟨virtualHopf 1, rfl, rfl, numCircles_virtualHopf 1⟩

theorem free_le_numCircles (A : LinkGaussDiagram) : A.free ≤ A.numCircles :=
  Nat.le_add_left _ _

/-- Each circle that is not free carries an end, and there are `2 * m` ends. -/
theorem numCircles_le (A : LinkGaussDiagram) : A.numCircles ≤ 2 * A.m + A.free := by
  unfold numCircles
  have h : Nat.card (Quotient (Perm.SameCycle.setoid A.next)) ≤ Nat.card (Fin A.m × Bool) :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have hb : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  rw [Nat.card_prod, Nat.card_fin, hb] at h
  omega

/-- A diagram with an arrow has a circle that is not free. -/
theorem free_lt_numCircles (A : LinkGaussDiagram) (h : 0 < A.m) : A.free < A.numCircles := by
  unfold numCircles
  have : Nonempty (Quotient (Perm.SameCycle.setoid A.next)) := ⟨Quotient.mk _ (⟨0, h⟩, false)⟩
  have := Nat.card_pos (α := Quotient (Perm.SameCycle.setoid A.next))
  omega

/-- A diagram without arrows is a family of circles. -/
theorem eq_unlink_of_m_eq_zero (A : LinkGaussDiagram) (h : A.m = 0) : A = unlink A.free := by
  obtain ⟨m, next, sign, free⟩ := A
  dsimp only at h
  subst h
  have h1 : next = (([] : List (List (Fin 0 × Bool))).map List.formPerm).prod :=
    Subsingleton.elim _ _
  have h2 : sign = fun a => a.elim0 := funext fun a => a.elim0
  rw [h1, h2]

/-- The only diagram without circles is the diagram without arrows and without free circles, so
all other diagrams are Gauss diagrams on one or more circles. -/
theorem numCircles_eq_zero_iff (A : LinkGaussDiagram) : A.numCircles = 0 ↔ A = unlink 0 := by
  constructor
  · intro h
    have hm : A.m = 0 := by
      by_contra hm
      have := A.free_lt_numCircles (Nat.pos_of_ne_zero hm)
      omega
    have hf : A.free = 0 := by
      have := A.free_le_numCircles
      omega
    have := A.eq_unlink_of_m_eq_zero hm
    rwa [hf] at this
  · intro h
    rw [h]
    exact numCircles_unlink 0

/-- If every end is alone on its circle, there are two circles for each arrow. -/
theorem numCircles_next_one (m : ℕ) (sign : Fin m → ℤˣ) (free : ℕ) :
    (⟨m, 1, sign, free⟩ : LinkGaussDiagram).numCircles = 2 * m + free := by
  rw [numCircles_eq]
  congr 1
  unfold cycleCount
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
  · intro p q h
    have hq : q ∈ Finset.univ.filter fun r => (1 : Perm (Fin m × Bool)).SameCycle q r :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Perm.SameCycle.refl _ q⟩
    have h' : (Finset.univ.filter fun r => (1 : Perm (Fin m × Bool)).SameCycle p r) =
        Finset.univ.filter fun r => (1 : Perm (Fin m × Bool)).SameCycle q r := h
    rw [← h'] at hq
    exact Perm.sameCycle_one.1 (Finset.mem_filter.1 hq).2

/-! ### Adjacent ends -/

theorem adjacent_comm (A : LinkGaussDiagram) (p q : Fin A.m × Bool) :
    A.Adjacent p q ↔ A.Adjacent q p :=
  or_comm

/-- An end has at most two neighbours: the end after it and the end before it. -/
theorem adjacent_iff (A : LinkGaussDiagram) (p q : Fin A.m × Bool) :
    A.Adjacent p q ↔ q = A.next p ∨ q = A.next⁻¹ p := by
  unfold Adjacent
  rw [Perm.eq_inv_iff_eq, eq_comm (a := A.next p)]

/-- An end is adjacent to itself only if it is alone on its circle. -/
theorem adjacent_self_iff (A : LinkGaussDiagram) (p : Fin A.m × Bool) :
    A.Adjacent p p ↔ A.next p = p :=
  or_self_iff

/-- Adjacent ends lie on one circle. -/
theorem Adjacent.sameCycle {A : LinkGaussDiagram} {p q : Fin A.m × Bool} (h : A.Adjacent p q) :
    A.next.SameCycle p q := by
  rcases h with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨-1, by rw [← h]; simp⟩

/-- Along the trefoil the tail of the arrow `0` is followed by the head of the arrow `1`. -/
theorem adjacent_trefoil (s : ℤˣ) : (trefoil s).Adjacent (0, false) (1, true) := by
  unfold Adjacent
  decide +revert

/-- In the trefoil diagram no arrow has its two ends next to each other. -/
theorem not_adjacent_trefoil (s : ℤˣ) (a : Fin 3) : ¬ (trefoil s).Adjacent (a, false) (a, true) := by
  unfold Adjacent
  decide +revert

/-- On a circle with two ends each of them comes right after the other. -/
theorem adjacent_hopf (s : ℤˣ) :
    (hopf s).Adjacent (0, false) (1, true) ∧ (hopf s).next (0, false) = (1, true) ∧
      (hopf s).next (1, true) = (0, false) := by
  unfold Adjacent
  decide +revert

/-! ### Deleting arrows -/

/-- A criterion for deletion that can be checked on examples: for each end `p` of `B` one gives
the number `k p` of steps along the circle in `A` from `p` to the end that follows it in `B`. -/
theorem isDeletion_of_steps {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (e : Fin B.m ↪ Fin A.m) (k : Fin B.m × Bool → ℕ)
    (hrange : ∀ a, a ∈ S ↔ ∀ b, e b ≠ a)
    (hsign : ∀ b, B.sign b = A.sign (e b))
    (hpos : ∀ p, 0 < k p)
    (hnext : ∀ p, (A.next ^ k p) (Prod.map e id p) = Prod.map e id (B.next p))
    (hskip : ∀ p, ∀ j < k p, 0 < j → ((A.next ^ j) (Prod.map e id p)).1 ∈ S)
    (hcircles : B.numCircles = A.numCircles) : A.IsDeletion S B := by
  have hnotS : ∀ r : Fin B.m × Bool, (Prod.map e id r).1 ∉ S := fun r hr =>
    (hrange _).1 hr r.1 rfl
  refine ⟨e, ?_, hsign, ?_, hcircles⟩
  · ext a
    simp only [Set.mem_range, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
    rw [hrange a]
    simp only [ne_eq, not_forall, not_not]
  · exact Perm.apply_eq_iff_exists_pow_of_steps A.next B.next (Prod.map e id)
      (Function.Injective.prodMap e.injective Function.injective_id) (fun a => a.1 ∈ S) hnotS k
      hpos hnext hskip

/-- Deleting no arrow is renumbering the arrows: a bijection between the arrows that keeps the
signs and the successor of every end, between diagrams with equally many circles without ends.
This is the identification of Gauss diagrams that a homeomorphism of the circles carries to each
other. -/
theorem isDeletion_empty_iff {A B : LinkGaussDiagram} :
    A.IsDeletion ∅ B ↔ ∃ σ : Fin B.m ≃ Fin A.m, (∀ b, B.sign b = A.sign (σ b)) ∧
      (∀ p, Prod.map σ id (B.next p) = A.next (Prod.map σ id p)) ∧ B.free = A.free := by
  constructor
  · rintro ⟨e, hrange, hsign, hnext, hcircles⟩
    have hsurj : Function.Surjective e := by
      intro a
      have : a ∈ Set.range e := by rw [hrange]; simp
      exact this
    let σ : Fin B.m ≃ Fin A.m := Equiv.ofBijective e ⟨e.injective, hsurj⟩
    have hσ : ∀ p, Prod.map σ id (B.next p) = A.next (Prod.map σ id p) := by
      intro p
      obtain ⟨k, hk0, hk, hmid⟩ := (hnext p (B.next p)).1 rfl
      have hk1 : k = 1 := by
        by_contra hne
        exact absurd (hmid 1 Nat.one_pos (by omega)) (Finset.notMem_empty _)
      subst hk1
      rw [pow_one] at hk
      exact hk.symm
    refine ⟨σ, hsign, hσ, ?_⟩
    have hc := Perm.card_cycles_eq_of_equiv (Equiv.prodCongr σ (Equiv.refl Bool)) (f := B.next)
      (g := A.next) hσ
    unfold numCircles at hcircles
    omega
  · rintro ⟨σ, hsign, hσ, hfree⟩
    refine isDeletion_of_steps σ.toEmbedding (fun _ => 1) ?_ hsign (fun _ => Nat.one_pos) ?_ ?_ ?_
    · intro a
      simp only [Finset.notMem_empty, false_iff, not_forall, not_not]
      exact ⟨σ.symm a, σ.apply_symm_apply a⟩
    · intro p
      rw [pow_one]
      exact (hσ p).symm
    · intro p j hj1 hj0
      omega
    · have hc := Perm.card_cycles_eq_of_equiv (Equiv.prodCongr σ (Equiv.refl Bool)) (f := B.next)
        (g := A.next) hσ
      unfold numCircles
      rw [hc, hfree]

/-- A Gauss diagram is a renumbering of itself. -/
theorem isDeletion_empty_self (A : LinkGaussDiagram) : A.IsDeletion ∅ A :=
  isDeletion_empty_iff.2 ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Renumbering is symmetric. -/
theorem IsDeletion.empty_symm {A B : LinkGaussDiagram} (h : A.IsDeletion ∅ B) :
    B.IsDeletion ∅ A := by
  obtain ⟨σ, hsign, hσ, hfree⟩ := isDeletion_empty_iff.1 h
  refine isDeletion_empty_iff.2 ⟨σ.symm, fun a => ?_, fun p => ?_, hfree.symm⟩
  · rw [hsign, σ.apply_symm_apply]
  · have h1 := hσ (Prod.map σ.symm id p)
    have h2 : Prod.map σ id (Prod.map σ.symm id p) = p := by
      ext <;> simp
    rw [h2] at h1
    rw [← h1]
    ext <;> simp

/-- Renumbering is transitive. -/
theorem IsDeletion.empty_trans {A B C : LinkGaussDiagram} (h : A.IsDeletion ∅ B)
    (h' : B.IsDeletion ∅ C) : A.IsDeletion ∅ C := by
  obtain ⟨σ, hsign, hσ, hfree⟩ := isDeletion_empty_iff.1 h
  obtain ⟨σ', hsign', hσ', hfree'⟩ := isDeletion_empty_iff.1 h'
  refine isDeletion_empty_iff.2 ⟨σ'.trans σ, fun c => ?_, fun p => ?_, hfree'.trans hfree⟩
  · rw [hsign', hsign]; rfl
  · have h1 := hσ' p
    have h2 := hσ (Prod.map σ' id p)
    rw [← h1] at h2
    exact h2

/-- Deleting the arrows in `S` lowers the number of arrows by the size of `S`. -/
theorem IsDeletion.m_add_card {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) : B.m + S.card = A.m := by
  obtain ⟨e, hrange, -⟩ := h
  have h1 : Finset.univ.map e = Sᶜ := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, hrange]
  have h2 := congrArg Finset.card h1
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_compl, Fintype.card_fin]
    at h2
  have := Finset.card_le_univ S
  rw [Fintype.card_fin] at this
  omega

/-- Deleting arrows takes their signs out of the sum of all signs. -/
theorem IsDeletion.sum_sign {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) :
    ∑ b, (B.sign b : ℤ) + ∑ a ∈ S, (A.sign a : ℤ) = ∑ a, (A.sign a : ℤ) := by
  obtain ⟨e, hrange, hsign, -⟩ := h
  have h1 : Finset.univ.map e = Sᶜ := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, hrange]
  have h2 : ∑ b, (B.sign b : ℤ) = ∑ a ∈ Sᶜ, (A.sign a : ℤ) := by
    rw [← h1, Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => by rw [hsign]
  rw [h2, add_comm]
  exact Finset.sum_add_sum_compl S _

/-- After a deletion two ends lie on one circle exactly if they did before. -/
theorem IsDeletion.exists_sameCycle_iff {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) :
    ∃ e : Fin B.m ↪ Fin A.m, Set.range e = ↑Sᶜ ∧ (∀ b, B.sign b = A.sign (e b)) ∧
      ∀ p q, B.next.SameCycle p q ↔ A.next.SameCycle (Prod.map e id p) (Prod.map e id q) := by
  obtain ⟨e, hrange, hsign, hnext, -⟩ := h
  have hnotS : ∀ r : Fin B.m × Bool, (Prod.map e id r).1 ∉ S := by
    intro r hr
    have : e r.1 ∈ Set.range e := ⟨r.1, rfl⟩
    rw [hrange] at this
    exact Finset.mem_compl.1 (Finset.mem_coe.1 this) hr
  have hstep : ∀ p, A.next.SameCycle (Prod.map e id p) (Prod.map e id (B.next p)) := by
    intro p
    obtain ⟨k, -, hk, -⟩ := (hnext p (B.next p)).1 rfl
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩
  refine ⟨e, hrange, hsign, fun p q => ⟨fun hpq => ?_, fun hpq => ?_⟩⟩
  · obtain ⟨n, rfl⟩ := hpq.exists_nat_pow_eq
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (ih ⟨n, by rw [zpow_natCast]⟩).trans (hstep _)
  · obtain ⟨n, hn⟩ := hpq.exists_nat_pow_eq
    clear hpq
    induction n using Nat.strong_induction_on generalizing p with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        rw [pow_zero, Perm.one_apply] at hn
        rw [Function.Injective.prodMap e.injective Function.injective_id hn]
      · obtain ⟨k, hk0, hk, hmid⟩ := (hnext p (B.next p)).1 rfl
        have hkn : k ≤ n := by
          by_contra hlt
          exact hnotS q (by rw [← hn]; exact hmid n h0 (by omega))
        have h1 : (A.next ^ (n - k)) (Prod.map e id (B.next p)) = Prod.map e id q := by
          rw [← hk, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn, hn]
        have h2 := ih (n - k) (by omega) (B.next p) h1
        exact (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ p)).trans h2

/-- The diagram that a deletion leaves is determined up to renumbering. -/
theorem IsDeletion.unique {A B B' : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) (h' : A.IsDeletion S B') : B.IsDeletion ∅ B' := by
  obtain ⟨e, hrange, hsign, hnext, hcircles⟩ := h
  obtain ⟨e', hrange', hsign', hnext', hcircles'⟩ := h'
  have hex : ∀ b', ∃ b, e b = e' b' := by
    intro b'
    have : e' b' ∈ Set.range e := by rw [hrange, ← hrange']; exact ⟨b', rfl⟩
    exact this
  choose τ hτ using hex
  have hinj : Function.Injective τ := by
    intro b₁ b₂ h12
    apply e'.injective
    rw [← hτ b₁, ← hτ b₂, h12]
  have hsurj : Function.Surjective τ := by
    intro b
    have : e b ∈ Set.range e' := by rw [hrange', ← hrange]; exact ⟨b, rfl⟩
    obtain ⟨b', hb'⟩ := this
    exact ⟨b', e.injective ((hτ b').trans hb')⟩
  let σ : Fin B'.m ≃ Fin B.m := Equiv.ofBijective τ ⟨hinj, hsurj⟩
  have hmap : ∀ p : Fin B'.m × Bool, Prod.map e id (Prod.map σ id p) = Prod.map e' id p := by
    intro p
    exact Prod.ext (hτ p.1) rfl
  have hσ : ∀ p, Prod.map σ id (B'.next p) = B.next (Prod.map σ id p) := by
    intro p
    symm
    rw [hnext, hmap, hmap]
    exact (hnext' p (B'.next p)).1 rfl
  refine isDeletion_empty_iff.2 ⟨σ, fun b' => ?_, hσ, ?_⟩
  · rw [hsign', hsign]
    exact congrArg A.sign (hτ b').symm
  · have hc := Perm.card_cycles_eq_of_equiv (Equiv.prodCongr σ (Equiv.refl Bool)) (f := B'.next)
      (g := B.next) hσ
    unfold numCircles at hcircles hcircles'
    omega

/-- Deleting the arrow of a kink leaves a round circle. -/
theorem isDeletion_kink (s : ℤˣ) : (kink s).IsDeletion {0} (unlink 1) :=
  isDeletion_of_steps ⟨fun b => b.elim0, fun b => b.elim0⟩ (fun _ => 1) (by decide +revert)
    (fun b => b.elim0) (fun _ => Nat.one_pos) (fun p => p.1.elim0) (fun p => p.1.elim0)
    ((numCircles_unlink 1).trans (numCircles_kink s).symm)

/-- Deleting one arrow of the trefoil diagram, which makes a crossing virtual, leaves the two
other arrows crossing each other: the end after the tail of the arrow `2` is found two steps
further, past the head of the deleted arrow. -/
theorem isDeletion_trefoil_crossed (s : ℤˣ) : (trefoil s).IsDeletion {0} (crossed s s) :=
  isDeletion_of_steps ⟨![2, 1], by decide +revert⟩ (fun p => if p.1 = 0 then 2 else 1)
    (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
    (by decide +revert)
    ((numCircles_crossed s s).trans (numCircles_trefoil s).symm)

/-- Deleting one arrow of the Hopf diagram leaves one arrow between two circles. -/
theorem isDeletion_hopf_virtualHopf (s : ℤˣ) : (hopf s).IsDeletion {0} (virtualHopf s) :=
  isDeletion_of_steps ⟨![1], by decide +revert⟩ (fun _ => 2)
    (by decide +revert) (by decide +revert) (fun _ => Nat.two_pos) (by decide +revert)
    (by decide +revert)
    ((numCircles_virtualHopf s).trans (numCircles_hopf s).symm)

/-- Deleting both arrows of the Hopf diagram leaves two circles: a circle that loses its ends is
not lost. -/
theorem isDeletion_hopf_unlink (s : ℤˣ) : (hopf s).IsDeletion {0, 1} (unlink 2) :=
  isDeletion_of_steps ⟨fun b => b.elim0, fun b => b.elim0⟩ (fun _ => 1) (by decide +revert)
    (fun b => b.elim0) (fun _ => Nat.one_pos) (fun p => p.1.elim0) (fun p => p.1.elim0)
    ((numCircles_unlink 2).trans (numCircles_hopf s).symm)

/-- Deleting both arrows of the Hopf diagram does not leave one circle, or three. -/
theorem not_isDeletion_hopf_unlink (s : ℤˣ) (n : ℕ) (hn : n ≠ 2) :
    ¬ (hopf s).IsDeletion {0, 1} (unlink n) := by
  rintro ⟨e, -, -, -, h⟩
  rw [numCircles_unlink, numCircles_hopf] at h
  exact hn h

/-- Deleting one arrow of the trefoil diagram leaves two arrows, not one. -/
theorem not_isDeletion_trefoil_kink (s t : ℤˣ) (a : Fin 3) :
    ¬ (trefoil s).IsDeletion {a} (kink t) := by
  intro h
  have := h.m_add_card
  rw [Finset.card_singleton] at this
  exact absurd this (show ¬ (1 + 1 = 3) by decide)

/-- A deletion keeps the signs of the arrows that stay. -/
theorem not_isDeletion_trefoil_crossed (a : Fin 3) :
    ¬ (trefoil 1).IsDeletion {a} (crossed (-1) (-1)) := by
  intro h
  have h1 := h.sum_sign
  clear h
  revert h1 a
  decide

/-- A deletion keeps the cyclic order of the ends that stay: deleting an arrow of the trefoil
diagram never leaves two arrows side by side. -/
theorem not_isDeletion_trefoil_bigon (s : ℤˣ) : ¬ (trefoil s).IsDeletion {0} (bigon s s) := by
  intro h
  have h2 := (isDeletion_trefoil_crossed s).unique h
  obtain ⟨σ, -, hσ, -⟩ := isDeletion_empty_iff.1 h2
  clear h h2
  revert hσ σ
  decide +revert

/-! ### The sign rule of the third move -/

/-- The sign rule for three arrow signs `s₀`, `s₁`, `s₂` and three orders `f₀`, `f₁`, `f₂`,
solved for the signs: there is one free sign `ε`. -/
theorem sign_rule_iff (s₀ s₁ s₂ f₀ f₁ f₂ : ℤˣ) :
    (s₂ * 1 * f₀ * -f₁ = s₀ * 1 * f₁ * -f₂ ∧ s₀ * 1 * f₁ * -f₂ = s₁ * (-1) * f₂ * -f₀) ↔
      ∃ ε : ℤˣ, s₂ = -ε * f₀ * f₁ ∧ s₁ = ε * f₀ * f₂ ∧ s₀ = -ε * f₁ * f₂ := by
  revert s₀ s₁ s₂ f₀ f₁ f₂
  decide

/-- `IsTriangle` spelled out.  The strand `0` carries the tails of the arrows `x 2` and `x 1`,
the strand `1` the head of `x 2` and the tail of `x 0`, the strand `2` the heads of `x 1` and
`x 0`; `f` gives the three orders.  The signs are those of three oriented lines in the plane, the
strand `0` above the strand `1` above the strand `2`: there is a sign `ε`, the orientation of the
triangle that the lines bound, which fixes the sign of each crossing through the orders in which
its two lines meet the others. -/
theorem isTriangle_iff (A : LinkGaussDiagram) (x : Fin 3 → Fin A.m) (f : Fin 3 → ℤˣ) :
    A.IsTriangle x f ↔
      Function.Injective x ∧
      (f 0 = 1 → A.next (x 2, false) = (x 1, false)) ∧
      (f 0 = -1 → A.next (x 1, false) = (x 2, false)) ∧
      (f 1 = 1 → A.next (x 0, false) = (x 2, true)) ∧
      (f 1 = -1 → A.next (x 2, true) = (x 0, false)) ∧
      (f 2 = 1 → A.next (x 1, true) = (x 0, true)) ∧
      (f 2 = -1 → A.next (x 0, true) = (x 1, true)) ∧
      ∃ ε : ℤˣ, A.sign (x 2) = -ε * f 0 * f 1 ∧ A.sign (x 1) = ε * f 0 * f 2 ∧
        A.sign (x 0) = -ε * f 1 * f 2 := by
  have key := sign_rule_iff (A.sign (x 0)) (A.sign (x 1)) (A.sign (x 2)) (f 0) (f 1) (f 2)
  constructor
  · rintro ⟨h, hinj, hq⟩
    exact ⟨hinj, (h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2, key.1 hq⟩
  · rintro ⟨hinj, a1, a2, b1, b2, c1, c2, hε⟩
    refine ⟨?_, hinj, key.2 hε⟩
    intro i
    fin_cases i
    exacts [⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩]

/-- A triangle has three different arrows. -/
theorem IsTriangle.three_le {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m} {f : Fin 3 → ℤˣ}
    (h : A.IsTriangle x f) : 3 ≤ A.m := by
  have hx := ((isTriangle_iff A x f).1 h).1
  simpa using Fintype.card_le_of_injective x hx

/-- On three circles that cross in pairs, where the orders on the arcs are not constrained, the
sign rule alone decides: for each of the eight choices of the signs there are exactly two
patterns of orders, opposite to each other, one for each side of the move. -/
theorem isTriangle_threeCircles_iff (s f : Fin 3 → ℤˣ) :
    (threeCircles s).IsTriangle ![0, 1, 2] f ↔
      f = ![s 2 * s 0, -(s 2 * s 1), 1] ∨ f = ![-(s 2 * s 0), s 2 * s 1, -1] := by
  simp only [IsTriangle]
  decide +revert

/-- In the closure of `σ₁σ₂σ₁` the three arrows form a triangle exactly if the signs are those
of a picture in the plane: the two crossings with the middle strand, which is a circle of its own,
have the same sign.  Then the orders are those of the picture; reversing the middle circle changes
these two signs and the order on it. -/
theorem isTriangle_braid121_iff (s f : Fin 3 → ℤˣ) :
    (braid121 s).IsTriangle ![2, 1, 0] f ↔ s 0 = s 2 ∧ f = ![1, -(s 0 * s 1), 1] := by
  simp only [IsTriangle]
  decide +revert

/-- With the braid's own signs, all equal, the orders are: on the top strand the crossing with
the middle strand first, on the middle strand the crossing with the top strand first, on the
bottom strand the crossing with the top strand first. -/
theorem isTriangle_braid121 (s : ℤˣ) :
    (braid121 fun _ => s).IsTriangle ![2, 1, 0] ![1, -1, 1] := by
  simp only [IsTriangle]
  decide +revert

/-- The three arrows cannot play other roles: the arrow from the top strand to the middle one is
the arrow `0`. -/
theorem not_isTriangle_braid121 (s : ℤˣ) (x : Fin 3 → Fin 3) (f : Fin 3 → ℤˣ)
    (h : (braid121 fun _ => s).IsTriangle x f) : x = ![2, 1, 0] := by
  simp only [IsTriangle] at h
  revert h
  decide +revert

/-- If the crossing of the middle and bottom strands gets the other sign, no three arrows form a
triangle: this is not the picture of three strands in the plane. -/
theorem not_isTriangle_braid121_of_sign (s : ℤˣ) (x : Fin 3 → Fin 3) (f : Fin 3 → ℤˣ) :
    ¬ (braid121 ![s, s, -s]).IsTriangle x f := by
  simp only [IsTriangle]
  decide +revert

/-- The trefoil diagram has no triangle: no third move applies to it. -/
theorem not_isTriangle_trefoil (s : ℤˣ) (x : Fin 3 → Fin 3) (f : Fin 3 → ℤˣ) :
    ¬ (trefoil s).IsTriangle x f := by
  simp only [IsTriangle]
  decide +revert

/-! ### The three moves on examples -/

/-- Renumbering the arrows is a step, and so is doing nothing. -/
theorem move_self (A : LinkGaussDiagram) : A.Move A :=
  Or.inl (isDeletion_empty_self A)

/-- A step changes the number of arrows by nothing, one or two. -/
theorem Move.m_cases {A B : LinkGaussDiagram} (h : A.Move B) :
    B.m = A.m ∨ B.m + 1 = A.m ∨ B.m + 2 = A.m := by
  rcases h with h | ⟨a, -, h⟩ | ⟨a, b, hab, -, -, -, h⟩ | ⟨x, f, -, h⟩
  · have := h.m_add_card
    rw [Finset.card_empty] at this
    exact Or.inl this
  · have := h.m_add_card
    rw [Finset.card_singleton] at this
    exact Or.inr (Or.inl this)
  · have := h.m_add_card
    rw [Finset.card_pair hab] at this
    exact Or.inr (Or.inr this)
  · exact Or.inl (by rw [h])

/-- A step that removes one arrow is a first move: the two ends of the arrow are adjacent. -/
theorem Move.of_m_add_one {A B : LinkGaussDiagram} (h : A.Move B) (hm : B.m + 1 = A.m) :
    ∃ a, A.Adjacent (a, false) (a, true) ∧ A.IsDeletion {a} B := by
  rcases h with h | h | ⟨a, b, hab, -, -, -, h⟩ | ⟨x, f, -, h⟩
  · have := h.m_add_card
    rw [Finset.card_empty] at this
    omega
  · exact h
  · have := h.m_add_card
    rw [Finset.card_pair hab] at this
    omega
  · have : B.m = A.m := by rw [h]
    omega

/-- A step that removes two arrows is a second move: the arrows have opposite signs, adjacent
tails and adjacent heads. -/
theorem Move.of_m_add_two {A B : LinkGaussDiagram} (h : A.Move B) (hm : B.m + 2 = A.m) :
    ∃ a b, a ≠ b ∧ A.sign b = -A.sign a ∧ A.Adjacent (a, false) (b, false) ∧
      A.Adjacent (a, true) (b, true) ∧ A.IsDeletion {a, b} B := by
  rcases h with h | ⟨a, -, h⟩ | h | ⟨x, f, -, h⟩
  · have := h.m_add_card
    rw [Finset.card_empty] at this
    omega
  · have := h.m_add_card
    rw [Finset.card_singleton] at this
    omega
  · exact h
  · have : B.m = A.m := by rw [h]
    omega

/-- First move: a kink, with a crossing of either sign, is removed. -/
theorem move_kink (s : ℤˣ) : (kink s).Move (unlink 1) :=
  Or.inr (Or.inl ⟨0, by unfold Adjacent; decide +revert, isDeletion_kink s⟩)

/-- First move on a larger diagram: a kink on the trefoil is removed, whatever its sign and
whether its tail or its head comes first along the knot. -/
theorem move_kinkedTrefoil (s t : ℤˣ) (d : Bool) : (kinkedTrefoil s t d).Move (trefoil s) :=
  Or.inr (Or.inl ⟨3, by unfold Adjacent; decide +revert,
    isDeletion_of_steps ⟨![0, 1, 2], by decide +revert⟩ (fun p => if p = (2, true) then 3 else 1)
      (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
      (by decide +revert) ((numCircles_trefoil s).trans (numCircles_kinkedTrefoil s t d).symm)⟩)

/-- The first move needs the two ends of the arrow to be adjacent: no single step leads from the
trefoil diagram to a diagram with two arrows. -/
theorem not_move_trefoil (s : ℤˣ) (B : LinkGaussDiagram) (hB : B.m = 2) :
    ¬ (trefoil s).Move B := by
  intro h
  obtain ⟨a, ha, -⟩ := h.of_m_add_one (by rw [hB])
  exact not_adjacent_trefoil s a ha

/-- Second move: two arrows of opposite signs side by side are removed. -/
theorem move_bigon (s : ℤˣ) : (bigon s (-s)).Move (unlink 1) :=
  Or.inr (Or.inr (Or.inl ⟨0, 1, by decide +revert, by decide +revert,
    by unfold Adjacent; decide +revert, by unfold Adjacent; decide +revert,
    isDeletion_of_steps ⟨fun b => b.elim0, fun b => b.elim0⟩ (fun _ => 1) (by decide +revert)
      (fun b => b.elim0) (fun _ => Nat.one_pos) (fun p => p.1.elim0) (fun p => p.1.elim0)
      ((numCircles_unlink 1).trans (numCircles_bigon s (-s)).symm)⟩))

/-- Second move with the heads in the other order: two crossing arrows of opposite signs are
removed as well. -/
theorem move_crossed (s : ℤˣ) : (crossed s (-s)).Move (unlink 1) :=
  Or.inr (Or.inr (Or.inl ⟨0, 1, by decide +revert, by decide +revert,
    by unfold Adjacent; decide +revert, by unfold Adjacent; decide +revert,
    isDeletion_of_steps ⟨fun b => b.elim0, fun b => b.elim0⟩ (fun _ => 1) (by decide +revert)
      (fun b => b.elim0) (fun _ => Nat.one_pos) (fun p => p.1.elim0) (fun p => p.1.elim0)
      ((numCircles_unlink 1).trans (numCircles_crossed s (-s)).symm)⟩))

/-- Second move between two circles: one circle pushed over another is pulled back. -/
theorem move_overlap (s : ℤˣ) : (overlap s (-s)).Move (unlink 2) :=
  Or.inr (Or.inr (Or.inl ⟨0, 1, by decide +revert, by decide +revert,
    by unfold Adjacent; decide +revert, by unfold Adjacent; decide +revert,
    isDeletion_of_steps ⟨fun b => b.elim0, fun b => b.elim0⟩ (fun _ => 1) (by decide +revert)
      (fun b => b.elim0) (fun _ => Nat.one_pos) (fun p => p.1.elim0) (fun p => p.1.elim0)
      ((numCircles_unlink 2).trans (numCircles_overlap s (-s)).symm)⟩))

/-- The second move needs opposite signs: two arrows of one sign side by side are not removed
in one step. -/
theorem not_move_bigon (s : ℤˣ) (n : ℕ) : ¬ (bigon s s).Move (unlink n) := by
  intro h
  obtain ⟨a, b, hab, hs, -⟩ := h.of_m_add_two rfl
  clear h n
  revert hs hab a b
  decide +revert

/-- The second move needs adjacent tails and adjacent heads: two kinks are not removed in one
step, whatever their signs. -/
theorem not_move_twoKinks (s t : ℤˣ) (n : ℕ) : ¬ (twoKinks s t).Move (unlink n) := by
  intro h
  obtain ⟨a, b, hab, -, h1, -⟩ := h.of_m_add_two rfl
  unfold Adjacent at h1
  clear h n
  revert h1 hab a b
  decide +revert

/-- The two arrows of the Hopf diagram are not removed in one step: the tails lie on different
circles. -/
theorem not_move_hopf (s : ℤˣ) (n : ℕ) : ¬ (hopf s).Move (unlink n) := by
  intro h
  obtain ⟨a, b, hab, -, h1, -⟩ := h.of_m_add_two rfl
  unfold Adjacent at h1
  clear h n
  revert h1 hab a b
  decide +revert

/-! ### The third move -/

/-- The exchange of ends in a third move on the arrows `x`: on each of the three strands the two
ends change places. -/
abbrev triangleSwap {m : ℕ} (x : Fin 3 → Fin m) : Perm (Fin m × Bool) :=
  Equiv.swap (x 2, false) (x 1, false) * Equiv.swap (x 0, false) (x 2, true) *
    Equiv.swap (x 1, true) (x 0, true)

/-- The diagram after a third move on the arrows `x`: every end is carried along by the
exchange, so the ends on each of the three strands appear in the opposite order, and nothing else
changes. -/
abbrev triangleMove (A : LinkGaussDiagram) (x : Fin 3 → Fin A.m) : LinkGaussDiagram :=
  ⟨A.m, triangleSwap x * A.next * (triangleSwap x)⁻¹, A.sign, A.free⟩

/-- A step is a renumbering, a first move, a second move, or a third move, which is the
exchange `triangleMove` on a triangle. -/
theorem move_iff (A B : LinkGaussDiagram) :
    A.Move B ↔ A.IsDeletion ∅ B ∨ (∃ a, A.Adjacent (a, false) (a, true) ∧ A.IsDeletion {a} B) ∨
      (∃ a b, a ≠ b ∧ A.sign b = -A.sign a ∧ A.Adjacent (a, false) (b, false) ∧
        A.Adjacent (a, true) (b, true) ∧ A.IsDeletion {a, b} B) ∨
      ∃ x f, A.IsTriangle x f ∧ B = A.triangleMove x :=
  Iff.rfl

/-- A triangle allows the third move. -/
theorem IsTriangle.move {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m} {f : Fin 3 → ℤˣ}
    (h : A.IsTriangle x f) : A.Move (A.triangleMove x) :=
  (move_iff _ _).2 (Or.inr (Or.inr (Or.inr ⟨x, f, h, rfl⟩)))

/-- The exchange of a third move on the six ends of its arrows. -/
theorem triangleSwap_apply {m : ℕ} {x : Fin 3 → Fin m} (hx : Function.Injective x) :
    triangleSwap x (x 2, false) = (x 1, false) ∧ triangleSwap x (x 1, false) = (x 2, false) ∧
      triangleSwap x (x 0, false) = (x 2, true) ∧ triangleSwap x (x 2, true) = (x 0, false) ∧
      triangleSwap x (x 1, true) = (x 0, true) ∧ triangleSwap x (x 0, true) = (x 1, true) := by
  simp [triangleSwap, Equiv.swap_apply_def, hx.eq_iff]

/-- Exchanging the ends twice changes nothing. -/
theorem triangleSwap_mul_self {m : ℕ} {x : Fin 3 → Fin m} (hx : Function.Injective x) :
    triangleSwap x * triangleSwap x = 1 := by
  have h12 : Commute (Equiv.swap (x 2, false) (x 1, false)) (Equiv.swap (x 0, false) (x 2, true)) :=
    (Perm.disjoint_swap_swap (by simp [hx.eq_iff])).commute
  have h13 : Commute (Equiv.swap (x 2, false) (x 1, false)) (Equiv.swap (x 1, true) (x 0, true)) :=
    (Perm.disjoint_swap_swap (by simp [hx.eq_iff])).commute
  have h23 : Commute (Equiv.swap (x 0, false) (x 2, true)) (Equiv.swap (x 1, true) (x 0, true)) :=
    (Perm.disjoint_swap_swap (by simp [hx.eq_iff])).commute
  unfold triangleSwap
  rw [← pow_two, (h13.mul_left h23).mul_pow, h12.mul_pow, pow_two, pow_two, pow_two,
    Equiv.swap_mul_self, Equiv.swap_mul_self, Equiv.swap_mul_self, mul_one, mul_one]

/-- The third move can be undone: after it the same three arrows form a triangle with all three
orders reversed, and the move on this triangle gives the first diagram back. -/
theorem IsTriangle.triangleMove {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m} {f : Fin 3 → ℤˣ}
    (h : A.IsTriangle x f) :
    (A.triangleMove x).IsTriangle x (-f) ∧ (A.triangleMove x).triangleMove x = A := by
  obtain ⟨hx, a1, a2, b1, b2, c1, c2, ε, e1, e2, e3⟩ := (isTriangle_iff A x f).1 h
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := triangleSwap_apply hx
  have hinv : (triangleSwap x)⁻¹ = triangleSwap x := inv_eq_of_mul_eq_one_left (triangleSwap_mul_self hx)
  have key : ∀ u v, triangleSwap x u = v → A.next v = u → (A.triangleMove x).next u = v := by
    intro u v huv hvu
    show triangleSwap x (A.next ((triangleSwap x)⁻¹ u)) = v
    rw [hinv, huv, hvu, huv]
  constructor
  · refine (isTriangle_iff (A.triangleMove x) x (-f)).2 ⟨hx, fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_,
      fun hf => ?_, fun hf => ?_, ε, ?_, ?_, ?_⟩
    · exact key _ _ t1 (a2 (neg_eq_iff_eq_neg.1 hf))
    · exact key _ _ t2 (a1 (neg_injective hf))
    · exact key _ _ t3 (b2 (neg_eq_iff_eq_neg.1 hf))
    · exact key _ _ t4 (b1 (neg_injective hf))
    · exact key _ _ t5 (c2 (neg_eq_iff_eq_neg.1 hf))
    · exact key _ _ t6 (c1 (neg_injective hf))
    · show A.sign (x 2) = -ε * -f 0 * -f 1
      rw [e1]; simp
    · show A.sign (x 1) = ε * -f 0 * -f 2
      rw [e2]; simp
    · show A.sign (x 0) = -ε * -f 1 * -f 2
      rw [e3]; simp
  · have h2 : triangleSwap x * (triangleSwap x * A.next * (triangleSwap x)⁻¹) * (triangleSwap x)⁻¹ =
        A.next := by
      rw [hinv]
      calc triangleSwap x * (triangleSwap x * A.next * triangleSwap x) * triangleSwap x
          = (triangleSwap x * triangleSwap x) * A.next * (triangleSwap x * triangleSwap x) := by
            simp only [mul_assoc]
        _ = A.next := by rw [triangleSwap_mul_self hx, one_mul, mul_one]
    show (⟨A.m, triangleSwap x * (triangleSwap x * A.next * (triangleSwap x)⁻¹) * (triangleSwap x)⁻¹,
      A.sign, A.free⟩ : LinkGaussDiagram) = A
    rw [h2]

/-- The third move on the closure of `σ₁σ₂σ₁` gives the closure of `σ₂σ₁σ₂`. -/
theorem triangleMove_braid121 (s : Fin 3 → ℤˣ) :
    (braid121 s).triangleMove ![2, 1, 0] = braid212 s := by
  have h : triangleSwap ![2, 1, 0] * (braid121 s).next * (triangleSwap ![2, 1, 0])⁻¹ =
      (braid212 s).next := by
    decide +revert
  show (⟨3, _, s, 0⟩ : LinkGaussDiagram) = ⟨3, _, s, 0⟩
  rw [h]

/-- The braid relation `σ₁σ₂σ₁ = σ₂σ₁σ₂` on closed braids is one step. -/
theorem move_braid121_braid212 (s : ℤˣ) : (braid121 fun _ => s).Move (braid212 fun _ => s) := by
  rw [← triangleMove_braid121]
  exact (isTriangle_braid121 s).move

/-- After the move the three arrows form a triangle with the opposite orders. -/
theorem isTriangle_braid212 (s : ℤˣ) :
    (braid212 fun _ => s).IsTriangle ![2, 1, 0] ![-1, 1, -1] := by
  simp only [IsTriangle]
  decide +revert

/-- The third move on the closure of `σ₂σ₁σ₂` gives the closure of `σ₁σ₂σ₁` back. -/
theorem triangleMove_braid212 (s : Fin 3 → ℤˣ) :
    (braid212 s).triangleMove ![2, 1, 0] = braid121 s := by
  have h : triangleSwap ![2, 1, 0] * (braid212 s).next * (triangleSwap ![2, 1, 0])⁻¹ =
      (braid121 s).next := by
    decide +revert
  show (⟨3, _, s, 0⟩ : LinkGaussDiagram) = ⟨3, _, s, 0⟩
  rw [h]

/-- The same step backwards. -/
theorem move_braid212_braid121 (s : ℤˣ) : (braid212 fun _ => s).Move (braid121 fun _ => s) := by
  rw [← triangleMove_braid212]
  exact (isTriangle_braid212 s).move

/-- With a sign pattern that no picture in the plane has, the exchange of ends on the closed
braid is not a step. -/
theorem not_move_braid121_of_sign (s : ℤˣ) :
    ¬ (braid121 ![s, s, -s]).Move (braid212 ![s, s, -s]) := by
  intro h
  rcases h with h | ⟨a, -, h⟩ | ⟨a, b, -, -, -, -, h⟩ | ⟨x, f, h, -⟩
  · obtain ⟨σ, hsign, hσ, -⟩ := isDeletion_empty_iff.1 h
    clear h
    revert hsign hσ σ
    decide +revert
  · have := h.m_add_card
    rw [Finset.card_singleton] at this
    exact absurd this (show ¬ (3 + 1 = 3) by decide)
  · have := h.m_add_card
    have h3 : (braid212 ![s, s, -s]).m = 3 := rfl
    have h4 : (braid121 ![s, s, -s]).m = 3 := rfl
    have := Finset.card_pos.2 ⟨a, Finset.mem_insert_self a {b}⟩
    omega
  · exact not_isTriangle_braid121_of_sign s x f h

/-! ### Invariants of the moves -/

/-- Every step keeps the number of circles. -/
theorem Move.numCircles_eq {A B : LinkGaussDiagram} (h : A.Move B) :
    B.numCircles = A.numCircles := by
  rcases (move_iff A B).1 h with ⟨_, _, _, _, h⟩ | ⟨a, -, _, _, _, _, h⟩ |
    ⟨a, b, -, -, -, -, _, _, _, _, h⟩ | ⟨x, f, -, rfl⟩
  · exact h
  · exact h
  · exact h
  · unfold numCircles
    congr 1
    exact (Perm.card_cycles_eq_of_equiv (triangleSwap x) (f := A.next)
      (g := triangleSwap x * A.next * (triangleSwap x)⁻¹) fun a => by simp).symm

/-- The third move does not change which ends lie on one circle. -/
theorem IsTriangle.sameCycle_triangleMove {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m}
    {f : Fin 3 → ℤˣ} (h : A.IsTriangle x f) (p q : Fin A.m × Bool) :
    (A.triangleMove x).next.SameCycle p q ↔ A.next.SameCycle p q := by
  obtain ⟨hx, a1, a2, b1, b2, c1, c2, -⟩ := (isTriangle_iff A x f).1 h
  have hadj : ∀ i : Fin 3, f i = 1 ∨ f i = -1 := fun i => Int.units_eq_one_or (f i)
  have hswap : ∀ u v : Fin A.m × Bool, A.next.SameCycle u v →
      ∀ r, A.next.SameCycle (Equiv.swap u v r) r := by
    intro u v huv r
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact huv.symm
    · rw [h2]; exact huv
    · exact Perm.SameCycle.refl _ _
  have s0 : A.next.SameCycle (x 2, false) (x 1, false) := by
    rcases hadj 0 with h0 | h0
    · exact Adjacent.sameCycle (Or.inl (a1 h0))
    · exact Adjacent.sameCycle (Or.inr (a2 h0))
  have s1 : A.next.SameCycle (x 0, false) (x 2, true) := by
    rcases hadj 1 with h0 | h0
    · exact Adjacent.sameCycle (Or.inl (b1 h0))
    · exact Adjacent.sameCycle (Or.inr (b2 h0))
  have s2 : A.next.SameCycle (x 1, true) (x 0, true) := by
    rcases hadj 2 with h0 | h0
    · exact Adjacent.sameCycle (Or.inl (c1 h0))
    · exact Adjacent.sameCycle (Or.inr (c2 h0))
  have hτ : ∀ r, A.next.SameCycle (triangleSwap x r) r := fun r =>
    ((hswap _ _ s0 _).trans (hswap _ _ s1 _)).trans (hswap _ _ s2 r)
  have hinv : (triangleSwap x)⁻¹ = triangleSwap x :=
    inv_eq_of_mul_eq_one_left (triangleSwap_mul_self hx)
  have hc := Perm.sameCycle_equiv_iff (triangleSwap x) (f := A.next)
    (g := triangleSwap x * A.next * (triangleSwap x)⁻¹) (fun a => by simp)
    (triangleSwap x p) (triangleSwap x q)
  rw [← Perm.mul_apply, ← Perm.mul_apply, triangleSwap_mul_self hx, Perm.one_apply,
    Perm.one_apply] at hc
  rw [show (A.triangleMove x).next = triangleSwap x * A.next * (triangleSwap x)⁻¹ from rfl, hc]
  exact ⟨fun hpq => ((hτ p).symm.trans hpq).trans (hτ q),
    fun hpq => ((hτ p).trans hpq).trans (hτ q).symm⟩

/-- The sum of the signs of the arrows whose two ends lie on different circles.  For a diagram
on two circles this is the sum of the two linking numbers of a virtual link: the signed count of
the crossings where the first component passes over the second, and the same count with the two
components exchanged. -/
def mixedWrithe (A : LinkGaussDiagram) : ℤ :=
  ∑ a, if A.next.SameCycle (a, false) (a, true) then 0 else (A.sign a : ℤ)

/-- A deletion takes the deleted arrows out of the mixed writhe. -/
theorem IsDeletion.mixedWrithe_add {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) :
    B.mixedWrithe +
        ∑ a ∈ S, (if A.next.SameCycle (a, false) (a, true) then 0 else (A.sign a : ℤ)) =
      A.mixedWrithe := by
  obtain ⟨e, hrange, hsign, hsc⟩ := h.exists_sameCycle_iff
  have h1 : Finset.univ.map e = Sᶜ := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, hrange]
  have h2 : B.mixedWrithe =
      ∑ a ∈ Sᶜ, (if A.next.SameCycle (a, false) (a, true) then 0 else (A.sign a : ℤ)) := by
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsign]
    exact if_congr (hsc (b, false) (b, true)) rfl rfl
  rw [h2, add_comm]
  exact Finset.sum_add_sum_compl S _

/-- Every step keeps the mixed writhe: the first move removes an arrow with both ends on one
circle, the second two arrows of opposite signs between the same circles, and the third keeps
the circle of every end. -/
theorem Move.mixedWrithe_eq {A B : LinkGaussDiagram} (h : A.Move B) :
    B.mixedWrithe = A.mixedWrithe := by
  rcases (move_iff A B).1 h with h | ⟨a, ha, h⟩ | ⟨a, b, hab, hs, ht, hh, h⟩ | ⟨x, f, hT, rfl⟩
  · have := h.mixedWrithe_add
    rwa [Finset.sum_empty, add_zero] at this
  · have := h.mixedWrithe_add
    rwa [Finset.sum_singleton, if_pos ha.sameCycle, add_zero] at this
  · have := h.mixedWrithe_add
    rw [Finset.sum_pair hab] at this
    have hiff : A.next.SameCycle (a, false) (a, true) ↔ A.next.SameCycle (b, false) (b, true) :=
      ⟨fun h1 => (ht.sameCycle.symm.trans h1).trans hh.sameCycle,
        fun h1 => (ht.sameCycle.trans h1).trans hh.sameCycle.symm⟩
    by_cases hc : A.next.SameCycle (a, false) (a, true)
    · rwa [if_pos hc, if_pos (hiff.1 hc), add_zero, add_zero] at this
    · rw [if_neg hc, if_neg (fun h1 => hc (hiff.2 h1)), hs, Units.val_neg, add_neg_cancel,
        add_zero] at this
      exact this
  · unfold mixedWrithe
    exact Finset.sum_congr rfl fun a _ => if_congr (hT.sameCycle_triangleMove _ _) rfl rfl

theorem mixedWrithe_unlink (n : ℕ) : (unlink n).mixedWrithe = 0 := rfl

/-- The Hopf link: two crossings of sign `s` between the two components. -/
theorem mixedWrithe_hopf (s : ℤˣ) : (hopf s).mixedWrithe = 2 * s := by
  unfold mixedWrithe
  decide +revert

/-- One arrow between two circles: an odd value, which no diagram in the plane gives. -/
theorem mixedWrithe_virtualHopf (s : ℤˣ) : (virtualHopf s).mixedWrithe = s := by
  unfold mixedWrithe
  decide +revert

/-- On one circle no arrow counts. -/
theorem mixedWrithe_trefoil (s : ℤˣ) : (trefoil s).mixedWrithe = 0 := by
  unfold mixedWrithe
  decide +revert

/-- In the closed braid the crossings with the middle strand count. -/
theorem mixedWrithe_braid121 (s : Fin 3 → ℤˣ) : (braid121 s).mixedWrithe = s 0 + s 2 := by
  unfold mixedWrithe
  decide +revert

theorem mixedWrithe_overlap (s t : ℤˣ) : (overlap s t).mixedWrithe = s + t := by
  unfold mixedWrithe
  decide +revert

/-- A second kink on a circle is removed like the first. -/
theorem move_twoKinks (s t : ℤˣ) : (twoKinks s t).Move (kink t) :=
  Or.inr (Or.inl ⟨0, by unfold Adjacent; decide +revert,
    isDeletion_of_steps ⟨![1], by decide +revert⟩ (fun p => if p = (0, true) then 3 else 1)
      (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
      (by decide +revert) ((numCircles_kink t).trans (numCircles_twoKinks s t).symm)⟩)

/-- In the closure of `σ₁σ₂σ₁` the crossing of the first and third strands is a kink; removing
it leaves the Hopf diagram. -/
theorem move_braid121_hopf (s : ℤˣ) : (braid121 fun _ => s).Move (hopf s) :=
  Or.inr (Or.inl ⟨1, by unfold Adjacent; decide +revert,
    isDeletion_of_steps ⟨![0, 2], by decide +revert⟩ (fun p => if p = (0, false) then 3 else 1)
      (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert)
      (by decide +revert) ((numCircles_hopf s).trans (numCircles_braid121 _).symm)⟩)

/-! ### The odd writhe -/

/-- The arrow `a` is odd: an even number of steps along the circle leads from its tail to its
head and no odd number does, so that on either side an odd number of other ends lies between
its two ends.  Here `next ^ 2` takes two steps at a time. -/
abbrev IsOddArrow (A : LinkGaussDiagram) (a : Fin A.m) : Prop :=
  (A.next ^ 2).SameCycle (a, false) (a, true) ∧
    ¬ (A.next ^ 2).SameCycle (A.next (a, false)) (a, true)

/-- The odd writhe of a Gauss diagram: the sum of the signs of its odd arrows.  For a diagram on
one circle this is the odd writhe of a virtual knot. -/
def oddWrithe (A : LinkGaussDiagram) : ℤ :=
  ∑ a, if A.IsOddArrow a then (A.sign a : ℤ) else 0

/-- An arrow is odd exactly if some even number of steps leads from its tail to its head and no
odd number does. -/
theorem isOddArrow_iff (A : LinkGaussDiagram) (a : Fin A.m) :
    A.IsOddArrow a ↔ (∃ n, Even n ∧ (A.next ^ n) (a, false) = (a, true)) ∧
      ¬ ∃ n, Odd n ∧ (A.next ^ n) (a, false) = (a, true) := by
  unfold IsOddArrow
  rw [Perm.sameCycle_sq_iff, Perm.sameCycle_sq_apply_iff]
  simp only [Nat.even_iff, Nat.odd_iff]

/-- Deleting arrows whose ends are paired into neighbours by `σ` keeps the parity of the number
of steps between two ends that stay: the ends passed on the way go in pairs. -/
theorem IsDeletion.exists_sameCycle_sq_iff {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) (σ : Fin A.m × Bool → Fin A.m × Bool)
    (hσ : ∀ u : Fin A.m × Bool, u.1 ∈ S →
      (σ u).1 ∈ S ∧ σ (σ u) = u ∧ (A.next u = σ u ∨ A.next (σ u) = u)) :
    ∃ e : Fin B.m ↪ Fin A.m, Set.range e = ↑Sᶜ ∧ (∀ b, B.sign b = A.sign (e b)) ∧
      ∀ p q, ((B.next ^ 2).SameCycle p q ↔
          (A.next ^ 2).SameCycle (Prod.map e id p) (Prod.map e id q)) ∧
        ((B.next ^ 2).SameCycle (B.next p) q ↔
          (A.next ^ 2).SameCycle (A.next (Prod.map e id p)) (Prod.map e id q)) := by
  obtain ⟨e, hrange, hsign, hnext, -⟩ := h
  have hnotS : ∀ r : Fin B.m × Bool, (Prod.map e id r).1 ∉ S := by
    intro r hr
    have : e r.1 ∈ Set.range e := ⟨r.1, rfl⟩
    rw [hrange] at this
    exact Finset.mem_compl.1 (Finset.mem_coe.1 this) hr
  refine ⟨e, hrange, hsign, fun p q => ?_⟩
  refine Perm.sameCycle_sq_firstReturn_iff
    (Function.Injective.prodMap e.injective Function.injective_id) (fun b => ?_) p q
  obtain ⟨k, hk0, hk, hmid⟩ := (hnext b (B.next b)).1 rfl
  refine ⟨k, ?_, hk, fun j hj hjk hr => ?_⟩
  · refine Perm.odd_of_paired (f := A.next) (D := {u : Fin A.m × Bool | u.1 ∈ S}) (σ := σ) hσ k
      (Prod.map e id b)
      (fun h1 h2 => hnotS b ?_) hk0 ?_ hmid
    · rw [← h2]
      exact (hσ _ h1).1
    · rw [hk]
      exact hnotS _
  · obtain ⟨r, hr⟩ := hr
    exact hnotS r (hr ▸ hmid j hj hjk)

/-- Such a deletion takes the deleted arrows out of the odd writhe. -/
theorem IsDeletion.oddWrithe_add {A B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) (σ : Fin A.m × Bool → Fin A.m × Bool)
    (hσ : ∀ u : Fin A.m × Bool, u.1 ∈ S →
      (σ u).1 ∈ S ∧ σ (σ u) = u ∧ (A.next u = σ u ∨ A.next (σ u) = u)) :
    B.oddWrithe + ∑ a ∈ S, (if A.IsOddArrow a then (A.sign a : ℤ) else 0) = A.oddWrithe := by
  obtain ⟨e, hrange, hsign, hsc⟩ := h.exists_sameCycle_sq_iff σ hσ
  have h1 : Finset.univ.map e = Sᶜ := by
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, hrange]
  have h2 : B.oddWrithe = ∑ a ∈ Sᶜ, (if A.IsOddArrow a then (A.sign a : ℤ) else 0) := by
    rw [← h1, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsign]
    exact if_congr (and_congr (hsc (b, false) (b, true)).1 (not_congr (hsc (b, false) (b, true)).2))
      rfl rfl
  rw [h2, add_comm]
  exact Finset.sum_add_sum_compl S _

/-- Moving both ends to neighbouring ends keeps the parity of the number of steps between
them. -/
theorem Adjacent.sameCycle_sq_iff {A : LinkGaussDiagram} {p p' q q' : Fin A.m × Bool}
    (hp : A.Adjacent p p') (hq : A.Adjacent q q') :
    (A.next ^ 2).SameCycle p q ↔ (A.next ^ 2).SameCycle p' q' :=
  Perm.sameCycle_sq_of_neighbours A.next hp hq

/-- An arrow whose two ends are adjacent is not odd. -/
theorem not_isOddArrow_of_adjacent {A : LinkGaussDiagram} {a : Fin A.m}
    (h : A.Adjacent (a, false) (a, true)) : ¬ A.IsOddArrow a := by
  rintro ⟨-, h2⟩
  apply h2
  rcases h with h | h
  · rw [h]
  · rw [← h, ← Perm.mul_apply, ← sq]
    exact Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _)

/-- One step along the circle carries adjacent ends to adjacent ends. -/
theorem Adjacent.next {A : LinkGaussDiagram} {p q : Fin A.m × Bool} (h : A.Adjacent p q) :
    A.Adjacent (A.next p) (A.next q) :=
  h.imp (congrArg _) (congrArg _)

/-- The third move keeps the odd arrows: each end of one of its three arrows moves to a
neighbouring end, and every other end stays. -/
theorem IsTriangle.isOddArrow_triangleMove {A : LinkGaussDiagram} {x : Fin 3 → Fin A.m}
    {f : Fin 3 → ℤˣ} (h : A.IsTriangle x f) (a : Fin A.m) :
    (A.triangleMove x).IsOddArrow a ↔ A.IsOddArrow a := by
  obtain ⟨hx, a1, a2, b1, b2, c1, c2, -⟩ := (isTriangle_iff A x f).1 h
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := triangleSwap_apply hx
  have hadj : ∀ i : Fin 3, f i = 1 ∨ f i = -1 := fun i => Int.units_eq_one_or (f i)
  have adj0 : A.Adjacent (x 2, false) (x 1, false) := (hadj 0).imp a1 a2
  have adj1 : A.Adjacent (x 0, false) (x 2, true) := (hadj 1).imp b1 b2
  have adj2 : A.Adjacent (x 1, true) (x 0, true) := (hadj 2).imp c1 c2
  have hττ : ∀ r, triangleSwap x (triangleSwap x r) = r := fun r => by
    rw [← Perm.mul_apply, triangleSwap_mul_self hx, Perm.one_apply]
  have hinv : (triangleSwap x)⁻¹ = triangleSwap x :=
    inv_eq_of_mul_eq_one_left (triangleSwap_mul_self hx)
  have hnext : ∀ r, (A.triangleMove x).next r = triangleSwap x (A.next (triangleSwap x r)) :=
    fun r => by
      show triangleSwap x (A.next ((triangleSwap x)⁻¹ r)) = _
      rw [hinv]
  have hsq : (A.triangleMove x).next ^ 2 = triangleSwap x * A.next ^ 2 * (triangleSwap x)⁻¹ :=
    conj_pow
  have key : ∀ p q, ((A.triangleMove x).next ^ 2).SameCycle p q ↔
      (A.next ^ 2).SameCycle (triangleSwap x p) (triangleSwap x q) := by
    intro p q
    have hc := Perm.sameCycle_equiv_iff (triangleSwap x) (f := A.next ^ 2)
      (g := (A.triangleMove x).next ^ 2)
      (fun r => by
        rw [hsq]
        show _ = triangleSwap x ((A.next ^ 2) ((triangleSwap x)⁻¹ (triangleSwap x r)))
        rw [hinv, hττ])
      (triangleSwap x p) (triangleSwap x q)
    rwa [hττ, hττ] at hc
  have hcase : (triangleSwap x (a, false) = (a, false) ∧ triangleSwap x (a, true) = (a, true)) ∨
      (A.Adjacent (a, false) (triangleSwap x (a, false)) ∧
        A.Adjacent (a, true) (triangleSwap x (a, true))) := by
    by_cases h0 : a = x 0
    · subst h0
      exact Or.inr ⟨t3 ▸ adj1, t6 ▸ adj2.symm⟩
    by_cases h1 : a = x 1
    · subst h1
      exact Or.inr ⟨t2 ▸ adj0.symm, t5 ▸ adj2⟩
    by_cases h2 : a = x 2
    · subst h2
      exact Or.inr ⟨t1 ▸ adj0, t4 ▸ adj1.symm⟩
    · exact Or.inl (by simp [triangleSwap, Equiv.swap_apply_def, h0, h1, h2])
  unfold IsOddArrow
  rw [key, key, hnext, hττ]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [← Adjacent.sameCycle_sq_iff h1 h2, ← Adjacent.sameCycle_sq_iff h1.next h2]

/-- Every step keeps the odd writhe: the first move removes an arrow that is not odd, the second
two arrows of opposite signs that are both odd or both not, and the third keeps the odd
arrows. -/
theorem Move.oddWrithe_eq {A B : LinkGaussDiagram} (h : A.Move B) :
    B.oddWrithe = A.oddWrithe := by
  rcases (move_iff A B).1 h with h | ⟨a, ha, h⟩ | ⟨a, b, hab, hs, ht, hh, h⟩ | ⟨x, f, hT, rfl⟩
  · have := h.oddWrithe_add id fun u hu => absurd hu (Finset.notMem_empty _)
    rwa [Finset.sum_empty, add_zero] at this
  · have := h.oddWrithe_add (fun u => (u.1, !u.2)) fun u hu => by
      obtain ⟨u1, u2⟩ := u
      obtain rfl : u1 = a := Finset.mem_singleton.1 hu
      refine ⟨Finset.mem_singleton_self _, by simp, ?_⟩
      cases u2
      · exact ha
      · exact ha.symm
    rwa [Finset.sum_singleton, if_neg (not_isOddArrow_of_adjacent ha), add_zero] at this
  · have := h.oddWrithe_add (fun u => (Equiv.swap a b u.1, u.2)) fun u hu => by
      obtain ⟨u1, u2⟩ := u
      rcases Finset.mem_insert.1 hu with rfl | hu
      · refine ⟨by simp, by simp, ?_⟩
        cases u2
        · simpa [Adjacent] using ht
        · simpa [Adjacent] using hh
      · obtain rfl : u1 = b := Finset.mem_singleton.1 hu
        refine ⟨by simp, by simp, ?_⟩
        cases u2
        · simpa [Adjacent] using ht.symm
        · simpa [Adjacent] using hh.symm
    rw [Finset.sum_pair hab] at this
    have hiff : A.IsOddArrow a ↔ A.IsOddArrow b :=
      and_congr (Adjacent.sameCycle_sq_iff ht hh) (not_congr (Adjacent.sameCycle_sq_iff ht.next hh))
    by_cases hc : A.IsOddArrow a
    · rw [if_pos hc, if_pos (hiff.1 hc), hs, Units.val_neg, add_neg_cancel, add_zero] at this
      exact this
    · rwa [if_neg hc, if_neg (fun h1 => hc (hiff.2 h1)), add_zero, add_zero] at this
  · unfold oddWrithe
    exact Finset.sum_congr rfl fun a _ => if_congr (hT.isOddArrow_triangleMove a) rfl rfl

theorem oddWrithe_unlink (n : ℕ) : (unlink n).oddWrithe = 0 := rfl

/-- The two arrows of the virtual trefoil diagram cross each other, and both are odd. -/
theorem oddWrithe_crossed (s t : ℤˣ) : (crossed s t).oddWrithe = s + t := by
  unfold oddWrithe
  decide +revert

/-- In the trefoil diagram two ends lie between the ends of each arrow: no arrow is odd. -/
theorem oddWrithe_trefoil (s : ℤˣ) : (trefoil s).oddWrithe = 0 := by
  unfold oddWrithe
  decide +revert

/-- Two arrows side by side are not odd. -/
theorem oddWrithe_bigon (s t : ℤˣ) : (bigon s t).oddWrithe = 0 := by
  unfold oddWrithe
  decide +revert

/-- Arrows between different circles are not odd. -/
theorem oddWrithe_hopf (s : ℤˣ) : (hopf s).oddWrithe = 0 := by
  unfold oddWrithe
  decide +revert

end LinkGaussDiagram

/-! ### Virtual links -/

namespace VirtualLink

open LinkGaussDiagram

/-- The virtual link of a Gauss diagram. -/
abbrev ofDiagram (A : LinkGaussDiagram) : VirtualLink := Quot.mk _ A

/-- The number of components of a virtual link: the number of circles of its Gauss diagrams. -/
noncomputable def numCircles : VirtualLink → ℕ :=
  Quot.lift LinkGaussDiagram.numCircles fun _ _ h => h.numCircles_eq.symm

/-- The mixed writhe of a virtual link: the mixed writhe of its Gauss diagrams. -/
def mixedWrithe : VirtualLink → ℤ :=
  Quot.lift LinkGaussDiagram.mixedWrithe fun _ _ h => h.mixedWrithe_eq.symm

/-- The odd writhe of a virtual link: the odd writhe of its Gauss diagrams. -/
def oddWrithe : VirtualLink → ℤ :=
  Quot.lift LinkGaussDiagram.oddWrithe fun _ _ h => h.oddWrithe_eq.symm

/-- Every virtual link has a Gauss diagram. -/
theorem exists_ofDiagram (V : VirtualLink) : ∃ A, ofDiagram A = V :=
  Quot.exists_rep V

/-- Two Gauss diagrams give the same virtual link exactly if a chain of steps, each taken
forwards or backwards, joins them. -/
theorem ofDiagram_eq_iff (A B : LinkGaussDiagram) :
    ofDiagram A = ofDiagram B ↔ Relation.EqvGen LinkGaussDiagram.Move A B :=
  Quot.eq

/-- A function on Gauss diagrams that no step changes is an invariant of virtual links. -/
theorem exists_invariant {α : Type*} (F : LinkGaussDiagram → α)
    (hF : ∀ A B, A.Move B → F A = F B) : ∃ G : VirtualLink → α, ∀ A, G (ofDiagram A) = F A :=
  ⟨Quot.lift F hF, fun _ => rfl⟩

/-- A virtual link with a kink is the unknot. -/
theorem ofDiagram_kink (s : ℤˣ) : ofDiagram (kink s) = ofDiagram (unlink 1) :=
  Quot.sound (move_kink s)

/-- Two kinks are removed in two steps. -/
theorem ofDiagram_twoKinks (s t : ℤˣ) : ofDiagram (twoKinks s t) = ofDiagram (unlink 1) :=
  (Quot.sound (move_twoKinks s t)).trans (ofDiagram_kink t)

theorem ofDiagram_kinkedTrefoil (s t : ℤˣ) (d : Bool) :
    ofDiagram (kinkedTrefoil s t d) = ofDiagram (trefoil s) :=
  Quot.sound (move_kinkedTrefoil s t d)

theorem ofDiagram_bigon (s : ℤˣ) : ofDiagram (bigon s (-s)) = ofDiagram (unlink 1) :=
  Quot.sound (move_bigon s)

/-- Two crossing arrows of opposite signs give the unknot; with equal signs they are the diagram
of the virtual trefoil. -/
theorem ofDiagram_crossed (s : ℤˣ) : ofDiagram (crossed s (-s)) = ofDiagram (unlink 1) :=
  Quot.sound (move_crossed s)

theorem ofDiagram_overlap (s : ℤˣ) : ofDiagram (overlap s (-s)) = ofDiagram (unlink 2) :=
  Quot.sound (move_overlap s)

/-- The closures of `σ₁σ₂σ₁` and of `σ₂σ₁σ₂` are the same virtual link, the Hopf link. -/
theorem ofDiagram_braid (s : ℤˣ) :
    ofDiagram (braid212 fun _ => s) = ofDiagram (braid121 fun _ => s) ∧
      ofDiagram (braid121 fun _ => s) = ofDiagram (hopf s) :=
  ⟨Quot.sound (move_braid212_braid121 s), Quot.sound (move_braid121_hopf s)⟩

theorem numCircles_ofDiagram (A : LinkGaussDiagram) : (ofDiagram A).numCircles = A.numCircles :=
  rfl

theorem mixedWrithe_ofDiagram (A : LinkGaussDiagram) : (ofDiagram A).mixedWrithe = A.mixedWrithe :=
  rfl

theorem oddWrithe_ofDiagram (A : LinkGaussDiagram) : (ofDiagram A).oddWrithe = A.oddWrithe :=
  rfl

/-- The trefoil is a virtual knot and the Hopf link a virtual link of two components. -/
theorem numCircles_examples (s : ℤˣ) :
    (ofDiagram (trefoil s)).numCircles = 1 ∧ (ofDiagram (hopf s)).numCircles = 2 ∧
      (ofDiagram (unlink 0)).numCircles = 0 :=
  ⟨numCircles_trefoil s, numCircles_hopf s, numCircles_unlink 0⟩

/-- Unlinks with different numbers of components are different virtual links; in particular
the empty virtual link is not the unknot. -/
theorem ofDiagram_unlink_injective : Function.Injective fun n => ofDiagram (unlink n) := by
  intro n n' h
  have h1 := congrArg numCircles h
  rwa [numCircles_ofDiagram, numCircles_ofDiagram, numCircles_unlink, numCircles_unlink] at h1

/-- The Hopf link is not an unlink. -/
theorem ofDiagram_hopf_ne_unlink (s : ℤˣ) (n : ℕ) : ofDiagram (hopf s) ≠ ofDiagram (unlink n) := by
  intro h
  have h1 := congrArg mixedWrithe h
  rw [mixedWrithe_ofDiagram, mixedWrithe_ofDiagram, mixedWrithe_hopf, mixedWrithe_unlink] at h1
  have h2 := Int.isUnit_iff.1 s.isUnit
  omega

/-- The Hopf links with positive and with negative crossings are different virtual links. -/
theorem ofDiagram_hopf_injective : Function.Injective fun s => ofDiagram (hopf s) := by
  intro s t h
  have h1 := congrArg mixedWrithe h
  rw [mixedWrithe_ofDiagram, mixedWrithe_ofDiagram, mixedWrithe_hopf, mixedWrithe_hopf] at h1
  exact Units.ext (by omega)

/-- One arrow between two circles is a virtual link that is neither an unlink nor a Hopf link:
its mixed writhe is odd. -/
theorem ofDiagram_virtualHopf_ne (s t : ℤˣ) (n : ℕ) :
    ofDiagram (virtualHopf s) ≠ ofDiagram (unlink n) ∧
      ofDiagram (virtualHopf s) ≠ ofDiagram (hopf t) := by
  have h2 := Int.isUnit_iff.1 s.isUnit
  constructor
  · intro h
    have h1 := congrArg mixedWrithe h
    rw [mixedWrithe_ofDiagram, mixedWrithe_ofDiagram, mixedWrithe_virtualHopf,
      mixedWrithe_unlink] at h1
    omega
  · intro h
    have h1 := congrArg mixedWrithe h
    rw [mixedWrithe_ofDiagram, mixedWrithe_ofDiagram, mixedWrithe_virtualHopf,
      mixedWrithe_hopf] at h1
    omega

/-- The virtual trefoil, a virtual link of one component, is not the unknot, nor any unlink, nor
the trefoil of either handedness: its odd writhe is not zero. -/
theorem ofDiagram_crossed_ne (s t : ℤˣ) (n : ℕ) :
    ofDiagram (crossed s s) ≠ ofDiagram (unlink n) ∧
      ofDiagram (crossed s s) ≠ ofDiagram (trefoil t) := by
  have h2 := Int.isUnit_iff.1 s.isUnit
  constructor
  · intro h
    have h1 := congrArg oddWrithe h
    rw [oddWrithe_ofDiagram, oddWrithe_ofDiagram, oddWrithe_crossed, oddWrithe_unlink] at h1
    omega
  · intro h
    have h1 := congrArg oddWrithe h
    rw [oddWrithe_ofDiagram, oddWrithe_ofDiagram, oddWrithe_crossed, oddWrithe_trefoil] at h1
    omega

/-- The virtual trefoils with positive and with negative crossings are different virtual
links. -/
theorem ofDiagram_crossed_injective : Function.Injective fun s => ofDiagram (crossed s s) := by
  intro s t h
  have h1 := congrArg oddWrithe h
  rw [oddWrithe_ofDiagram, oddWrithe_ofDiagram, oddWrithe_crossed, oddWrithe_crossed] at h1
  exact Units.ext (by omega)

/-- The plane diagram without components has one virtual link, the empty one. -/
theorem isOfPlaneDiagram_empty :
    ∃ D : Khovanov.PlaneDiagram, D.n = 0 ∧
      ∀ V : VirtualLink, V.IsOfPlaneDiagram D ↔ V = ofDiagram (unlink 0) := by
  obtain ⟨D, hn, hD, hall⟩ := EmptyGaussDiagramExample.empty_planeDiagram_gaussDiagram_no_circle
  refine ⟨D, hn, fun V => ⟨?_, ?_⟩⟩
  · rintro ⟨A, hA, rfl⟩
    rw [(numCircles_eq_zero_iff A).1 (hall A hA)]
  · rintro rfl
    exact ⟨unlink 0, hD, rfl⟩

/-! ### Gauss diagrams on numbered circles

The library has a second type of Gauss diagrams, `GaussDiagramB n`: the diagrams on `n` numbered
circles, each circle stored as the cyclic word of the arrow ends on it, with the virtual links
`Virtual.VirtualLink n` built on them.  Forgetting the numbers of the circles turns such a diagram
into a `LinkGaussDiagram` (`GaussDiagramB.toLinkGauss`).  The tests below compare the two. -/

/-- The Hopf link as a Gauss diagram on two numbered circles, given by their cyclic words. -/
abbrev numberedHopf (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(([((0 : Fin 2), false), (1, true)] : List (Fin 2 × Bool)) : Cycle (Fin 2 × Bool)),
    (([((0 : Fin 2), true), (1, false)] : List (Fin 2 × Bool)) : Cycle (Fin 2 × Bool))]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => s

/-- Two numbered circles without arrows. -/
abbrev numberedUnlink : GaussDiagramB 2 where
  arrows := 0
  circle := fun _ => Cycle.nil
  nodup := by decide
  mem_iff := fun e => e.1.elim0
  sign := fun a => a.elim0

/-- Forgetting the numbers of the circles turns the Hopf diagram on two numbered circles into
the Hopf diagram `hopf s`. -/
theorem toLinkGauss_numberedHopf (s : ℤˣ) : (numberedHopf s).toLinkGauss = hopf s := by
  rfl

/-- Forgetting the numbers of the circles turns two numbered circles without arrows into
`unlink 2`. -/
theorem toLinkGauss_numberedUnlink : numberedUnlink.toLinkGauss = unlink 2 := by
  rfl

/-- A Gauss diagram on `n` numbered circles has `n` circles. -/
theorem numCircles_of_numbered {n : ℕ} (D : GaussDiagramB n) : D.toLinkGauss.numCircles = n :=
  D.numCircles_toLinkGauss

/-- The two notions of neighbouring ends agree. -/
theorem adjacent_of_numbered {n : ℕ} (D : GaussDiagramB n) (p q : Fin D.arrows × Bool) :
    D.toLinkGauss.Adjacent p q ↔ D.Adjacent p q :=
  Iff.rfl

/-- A renumbering of the circles and of the arrows of a diagram on numbered circles is a
renumbering of the arrows, the deletion of no arrow. -/
theorem isDeletion_of_iso {n : ℕ} {D D' : GaussDiagramB n} (h : D.Iso D') :
    D'.toLinkGauss.IsDeletion ∅ D.toLinkGauss :=
  GaussDiagramB.toLinkGauss_isDeletion_of_iso h

/-- If `D` is the diagram that `D'` induces on the arrows in the range of `ι`, where each circle
of `D` is the cyclic word of `D'` without the ends of the other arrows, then `D` is `D'` with the
other arrows deleted: the first-return rule of `IsDeletion` gives the same diagram as striking
letters from the cyclic words. -/
theorem isDeletion_of_isSubdiagram {n : ℕ} {D D' : GaussDiagramB n}
    {ι : Fin D.arrows → Fin D'.arrows} (h : GaussDiagramB.IsSubdiagram D D' ι)
    {S : Finset (Fin D'.arrows)} (hS : ∀ x, x ∈ S ↔ ¬ ∃ y, ι y = x) :
    D'.toLinkGauss.IsDeletion S D.toLinkGauss :=
  GaussDiagramB.toLinkGauss_isDeletion_of_isSubdiagram h hS

/-- The three arrows of a third move on a diagram on numbered circles, where `a` runs from the
top to the middle strand, `b` from the top to the bottom strand and `c` from the middle to the
bottom strand, and the orders on the three arcs are given by `o` and the signs, form a triangle:
the two ways of writing the rule of signs of three strands in the plane agree. -/
theorem isTriangle_of_follows {n : ℕ} {D : GaussDiagramB n} {a b c : Fin D.arrows} {o : ℤˣ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : D.Follows (o * D.sign a * D.sign c) (GaussDiagramB.tail a) (GaussDiagramB.tail b))
    (h₂ : D.Follows (o * D.sign a * D.sign b) (GaussDiagramB.head a) (GaussDiagramB.tail c))
    (h₃ : D.Follows o (GaussDiagramB.head b) (GaussDiagramB.head c)) :
    D.toLinkGauss.IsTriangle ![c, b, a]
      ![o * D.sign a * D.sign c, -(o * D.sign a * D.sign b), o] :=
  GaussDiagramB.toLinkGauss_isTriangle hab hac hbc h₁ h₂ h₃

/-- A first move on diagrams on numbered circles is a first move here, read from the diagram
with more arrows to the one with fewer. -/
theorem move_of_isOmega1Move {n : ℕ} {D D' : GaussDiagramB n}
    (h : GaussDiagramB.VirtualEquiv.IsOmega1Move D D') : D'.toLinkGauss.Move D.toLinkGauss :=
  GaussDiagramB.toLinkGauss_move_of_isOmega1Move h

/-- A second move on diagrams on numbered circles is a second move here, read from the
diagram with more arrows to the one with fewer. -/
theorem move_of_isOmega2Move {n : ℕ} {D D' : GaussDiagramB n}
    (h : GaussDiagramB.VirtualEquiv.IsOmega2Move D D') : D'.toLinkGauss.Move D.toLinkGauss :=
  GaussDiagramB.toLinkGauss_move_of_isOmega2Move h

/-- Two Gauss diagrams on `n` numbered circles that are joined by a chain of renumberings and
moves of such diagrams give the same virtual link. -/
theorem ofDiagram_eq_of_virtualEquiv {n : ℕ} {D D' : GaussDiagramB n} (h : D.VirtualEquiv D') :
    ofDiagram D.toLinkGauss = ofDiagram D'.toLinkGauss :=
  GaussDiagramB.quot_toLinkGauss_eq_of_virtualEquiv h

/-- A virtual link with `n` components, given as a class of Gauss diagrams on `n` numbered
circles, gives one virtual link here: the class of any of its diagrams. -/
theorem existsUnique_of_virtualLink {n : ℕ} (V : Virtual.VirtualLink n) :
    ∃! W : VirtualLink, ∀ G ∈ V.diagrams, ofDiagram G.toLinkGauss = W := by
  obtain ⟨G₀, h₀⟩ := V.nonempty
  refine ⟨ofDiagram G₀.toLinkGauss, fun G hG => ?_, fun W hW => (hW G₀ h₀).symm⟩
  exact (ofDiagram_eq_of_virtualEquiv ((V.mem_iff G₀ h₀ G).1 hG)).symm

/-- The virtual link of a Gauss diagram on `n` numbered circles has `n` circles. -/
theorem numCircles_ofDiagram_of_numbered {n : ℕ} (D : GaussDiagramB n) :
    (ofDiagram D.toLinkGauss).numCircles = n := by
  rw [numCircles_ofDiagram, numCircles_of_numbered]

/-- The comparison carries the invariants over: the Hopf diagram on two numbered circles is
not joined to the two circles without arrows by renumberings and moves of diagrams on numbered
circles, because the virtual links here differ. -/
theorem not_virtualEquiv_numberedHopf (s : ℤˣ) :
    ¬ (numberedHopf s).VirtualEquiv numberedUnlink := by
  intro h
  have := ofDiagram_eq_of_virtualEquiv h
  rw [toLinkGauss_numberedHopf, toLinkGauss_numberedUnlink] at this
  exact ofDiagram_hopf_ne_unlink s 2 this

end VirtualLink
