/-
Tests of crossing codes and Heegaard diagrams.
-/
import Canon.Published3.Kuperberg.CrossingCode
import Canon.Lemmas.Links3.Combinatorics.GenusZero
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Tests of crossing codes

* The base points, the directions and the names of the circles do not matter.
* Diagrams of the 3-sphere, one of them with redundant circles, of a lens space and of Poincaré's
  homology sphere; codes of circles that form no Heegaard diagram.
-/

namespace Published3.CrossingCode.Sanity

open Equiv Equiv.Perm

variable {m n : ℕ} {X : Type*} [DecidableEq X]

instance [Fintype X] (C : CrossingCode m n X) : Decidable C.IsHandlebodyDiagram :=
  decidable_of_iff _ (isGenusZero_iff_numPieces C.nextEnd C.otherEnd).symm

instance [Fintype X] (C : CrossingCode m n X) : Decidable C.IsHeegaardDiagram :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ### Base points, directions and names of the circles -/

omit [DecidableEq X] in
/-- The circles of one family have no common crossing. -/
theorem eq_of_mem_lower (C : CrossingCode m n X) {i k : Fin m} {x : X} (hi : x ∈ C.lower i)
    (hk : x ∈ C.lower k) : i = k := by
  have h := List.pairwise_ofFn.1 (List.nodup_flatten.1 C.nodup_lower).2
  rcases lt_trichotomy i k with hik | hik | hik
  exacts [(h hik hi hk).elim, hik, (h hik hk hi).elim]

omit [DecidableEq X] in
/-- **Every crossing is on one lower circle.** -/
theorem existsUnique_lower (C : CrossingCode m n X) (x : X) : ∃! i, x ∈ C.lower i :=
  existsUnique_of_exists_of_unique (C.exists_lower x) fun _ _ => eq_of_mem_lower C

omit [DecidableEq X] in
/-- **Every crossing is on one upper circle.** -/
theorem existsUnique_upper (C : CrossingCode m n X) (x : X) : ∃! j, x ∈ C.upper j :=
  existsUnique_lower C.swap x

/-- Of permutations that move no common point only one acts on a point. -/
theorem prod_ofFn_apply {α : Type*} (f : Fin m → Perm α) (i : Fin m) (x : α)
    (h : ∀ k, k ≠ i → f k x = x ∧ f k (f i x) = f i x) : (List.ofFn f).prod x = f i x := by
  have h0 : ∀ {m : ℕ} (f : Fin m → Perm α), (∀ k, f k x = x) → (List.ofFn f).prod x = x := by
    intro m
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih =>
      intro f h
      rw [List.ofFn_succ, List.prod_cons, Perm.mul_apply, ih _ fun k => h k.succ, h 0]
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Perm.mul_apply]
    cases i using Fin.cases with
    | zero => rw [h0 _ fun k => (h k.succ (Fin.succ_ne_zero k)).1]
    | succ i =>
      rw [ih (fun k => f k.succ) i fun k hk => h k.succ fun e => hk (Fin.succ_injective _ e)]
      exact (h 0 (Fin.succ_ne_zero i).symm).2

/-- The crossings follow one another on each lower circle in circular order. -/
theorem nextLower_apply (C : CrossingCode m n X) {i : Fin m} {x : X} (hx : x ∈ C.lower i) :
    C.nextLower x = (C.lower i).formPerm x := by
  refine prod_ofFn_apply (fun i => (C.lower i).formPerm) i x fun k hk => ?_
  exact ⟨List.formPerm_apply_of_notMem fun h => hk (eq_of_mem_lower C h hx),
    List.formPerm_apply_of_notMem fun h =>
      hk (eq_of_mem_lower C h (List.formPerm_apply_mem_of_mem hx))⟩

/-- The crossing that follows another one is the next of the list, and the first one follows the
last. -/
theorem nextLower_eq_next (C : CrossingCode m n X) {i : Fin m} {x : X} (hx : x ∈ C.lower i) :
    C.nextLower x = (C.lower i).next x hx := by
  rw [nextLower_apply C hx, List.formPerm_apply_mem_eq_next]
  exact (List.nodup_flatten.1 C.nodup_lower).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- The crossings of a lower circle, passed forwards or backwards. -/
theorem nextLower_zpow_apply (C : CrossingCode m n X) {i : Fin m} {x : X} (hx : x ∈ C.lower i)
    (s : ℤˣ) : (C.nextLower ^ (s : ℤ)) x = ((C.lower i).formPerm ^ (s : ℤ)) x ∧
      (C.nextLower ^ (s : ℤ)) x ∈ C.lower i := by
  have h : (C.lower i).formPerm⁻¹ x ∈ C.lower i := by
    rw [← List.formPerm_mem_iff_mem, ← Perm.mul_apply, mul_inv_cancel]
    exact hx
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [nextLower_apply C hx] using hx
  · have : C.nextLower⁻¹ x = (C.lower i).formPerm⁻¹ x := by
      rw [Perm.inv_eq_iff_eq, nextLower_apply C h, ← Perm.mul_apply, mul_inv_cancel]
      rfl
    simpa [this] using h

/-- **The base points do not matter.** -/
theorem isHandlebodyDiagram_of_isRotated {C D : CrossingCode m n X}
    (h1 : ∀ i, C.lower i ~r D.lower i) (h2 : ∀ j, C.upper j ~r D.upper j) (h3 : C.sign = D.sign) :
    C.IsHandlebodyDiagram ↔ D.IsHandlebodyDiagram := by
  have key : ∀ {m n : ℕ} {C D : CrossingCode m n X}, (∀ i, C.lower i ~r D.lower i) →
      C.nextLower = D.nextLower := fun {m n C D} h => by
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
    exact List.formPerm_eq_of_isRotated
      ((List.nodup_flatten.1 C.nodup_lower).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)) (h i)
  have k1 := key h1
  have k2 : C.swap.nextLower = D.swap.nextLower := key h2
  refine isGenusZero_congr (Equiv.refl _) (fun h => ?_) fun h => ?_
  · simp [nextEnd, k1]
  · simp [otherEnd, k2, h3]

/-- When the circle number `i` is turned, its crossings are passed in the opposite order. -/
theorem nextLower_reverse_zpow_apply {n' : ℕ} {C : CrossingCode m n X} {D : CrossingCode m n' X}
    (i : Fin m) (h : D.lower = Function.update C.lower i (C.lower i).reverse) (x : X) (s : ℤˣ) :
    (D.nextLower ^ (((if x ∈ C.lower i then -s else s) : ℤˣ) : ℤ)) x =
      (C.nextLower ^ (s : ℤ)) x := by
  obtain ⟨k, hk⟩ := C.exists_lower x
  by_cases hx : x ∈ C.lower i
  · have hD : x ∈ D.lower i := by simpa [h] using hx
    rw [if_pos hx, (nextLower_zpow_apply C hx _).1, (nextLower_zpow_apply D hD _).1, h,
      Function.update_self, List.formPerm_reverse, Units.val_neg, zpow_neg, inv_zpow, inv_inv]
  · have hki : k ≠ i := fun e => hx (e ▸ hk)
    have hD : x ∈ D.lower k := by simpa [h, hki] using hk
    rw [if_neg hx, (nextLower_zpow_apply C hk _).1, (nextLower_zpow_apply D hD _).1, h,
      Function.update_of_ne hki]

/-- The next crossing is on the same circle. -/
theorem nextLower_zpow_mem_iff (C : CrossingCode m n X) (i : Fin m) (x : X) (s : ℤˣ) :
    (C.nextLower ^ (s : ℤ)) x ∈ C.lower i ↔ x ∈ C.lower i := by
  obtain ⟨k, hk⟩ := C.exists_lower x
  have h := (nextLower_zpow_apply C hk s).2
  exact ⟨fun h' => eq_of_mem_lower C h h' ▸ hk, fun h' => eq_of_mem_lower C hk h' ▸ h⟩

/-- **The direction of a lower circle does not matter**: when it is turned, the circle meets its
crossings in the opposite order and their signs change. -/
theorem isHandlebodyDiagram_reverse_lower {C D : CrossingCode m n X} (i : Fin m)
    (h1 : D.lower = Function.update C.lower i (C.lower i).reverse) (h2 : D.upper = C.upper)
    (h3 : ∀ x, D.sign x = if x ∈ C.lower i then -C.sign x else C.sign x) :
    C.IsHandlebodyDiagram ↔ D.IsHandlebodyDiagram := by
  have hf : Function.Involutive fun h : X × ℤˣ => (h.1, if h.1 ∈ C.lower i then -h.2 else h.2) :=
    fun h => by by_cases hx : h.1 ∈ C.lower i <;> simp [hx]
  have hs : D.swap.nextLower = C.swap.nextLower :=
    congrArg (fun L : Fin n → List X => (List.ofFn fun i => (L i).formPerm).prod) h2
  refine isGenusZero_congr hf.toPerm (fun ⟨x, s⟩ => ?_) fun ⟨x, s⟩ => ?_
  · refine Prod.ext (nextLower_reverse_zpow_apply i h1 x s) ?_
    exact (if_congr (nextLower_zpow_mem_iff C i x s) rfl rfl).symm
  · have h4 : (if x ∈ C.lower i then -s else s) * D.sign x = s * C.sign x := by
      rw [h3]
      split_ifs <;> simp
    have h5 : (D.swap.nextLower ^ (((if x ∈ C.lower i then -s else s) * D.sign x : ℤˣ) : ℤ)) x =
        (C.swap.nextLower ^ ((s * C.sign x : ℤˣ) : ℤ)) x := by rw [h4, hs]
    refine Prod.ext h5 ?_
    change -((if x ∈ C.lower i then -s else s) * D.sign x * D.sign
        ((D.swap.nextLower ^ (((if x ∈ C.lower i then -s else s) * D.sign x : ℤˣ) : ℤ)) x)) =
      if (C.swap.nextLower ^ ((s * C.sign x : ℤˣ) : ℤ)) x ∈ C.lower i then
        - -(s * C.sign x * C.sign ((C.swap.nextLower ^ ((s * C.sign x : ℤˣ) : ℤ)) x)) else
        -(s * C.sign x * C.sign ((C.swap.nextLower ^ ((s * C.sign x : ℤˣ) : ℤ)) x))
    rw [h5, h4, h3]
    split_ifs <;> simp

/-- **The direction of an upper circle does not matter.** -/
theorem isHandlebodyDiagram_reverse_upper {C D : CrossingCode m n X} (j : Fin n)
    (h1 : D.lower = C.lower) (h2 : D.upper = Function.update C.upper j (C.upper j).reverse)
    (h3 : ∀ x, D.sign x = if x ∈ C.upper j then -C.sign x else C.sign x) :
    C.IsHandlebodyDiagram ↔ D.IsHandlebodyDiagram := by
  have hs : D.nextLower = C.nextLower :=
    congrArg (fun L : Fin m → List X => (List.ofFn fun i => (L i).formPerm).prod) h1
  refine isGenusZero_congr (Equiv.refl _) (fun ⟨x, s⟩ => ?_) fun ⟨x, s⟩ => ?_
  · simp [nextEnd, hs]
  · have h4 : s * D.sign x = if x ∈ C.upper j then -(s * C.sign x) else s * C.sign x := by
      rw [h3]
      split_ifs <;> simp
    have h5 : (D.swap.nextLower ^ ((s * D.sign x : ℤˣ) : ℤ)) x =
        (C.swap.nextLower ^ ((s * C.sign x : ℤˣ) : ℤ)) x := by
      rw [h4]
      exact nextLower_reverse_zpow_apply (C := C.swap) (D := D.swap) j h2 x _
    have h6 := nextLower_zpow_mem_iff C.swap j x (s * C.sign x)
    refine Prod.ext h5 ?_
    change -(s * D.sign x * D.sign ((D.swap.nextLower ^ ((s * D.sign x : ℤˣ) : ℤ)) x)) =
      -(s * C.sign x * C.sign ((C.swap.nextLower ^ ((s * C.sign x : ℤˣ) : ℤ)) x))
    rw [h5, h4, h3]
    change _ ∈ C.upper j ↔ x ∈ C.upper j at h6
    by_cases hx : x ∈ C.upper j
    · rw [if_pos hx, if_pos (h6.2 hx), neg_mul_neg]
    · rw [if_neg hx, if_neg (h6.not.2 hx)]

/-! ### The names of the families -/

omit [DecidableEq X] in
theorem swap_swap (C : CrossingCode m n X) : C.swap.swap = C := rfl

/-- **The families have the same role.** -/
theorem isHeegaardDiagram_swap (C : CrossingCode m n X) :
    C.swap.IsHeegaardDiagram ↔ C.IsHeegaardDiagram := and_comm

/-! ### Examples -/

/-- The 3-sphere: a meridian and a longitude of a torus. -/
def sphere : CrossingCode 1 1 (Fin 1) where
  lower := ![[0]]
  upper := ![[0]]
  sign _ := 1

theorem isHeegaardDiagram_sphere : sphere.IsHeegaardDiagram := by decide +kernel

/-- The lens space `L(5, 2)`. -/
def lens : CrossingCode 1 1 (Fin 5) where
  lower := ![[0, 1, 2, 3, 4]]
  upper := ![[0, 2, 4, 1, 3]]
  sign _ := 1

theorem isHeegaardDiagram_lens : lens.IsHeegaardDiagram := by decide +kernel

/-- Poincaré's homology sphere: two circles in each family on a surface of genus two.  Read along
the upper circles, the lower circles `a` and `b` give the relators `a ^ 4 b a⁻¹ b` and
`b⁻² a⁻¹ b a⁻¹`. -/
def poincare : CrossingCode 2 2 (Fin 12) where
  lower := ![[0, 1, 2, 3, 9, 5, 11], [4, 8, 7, 6, 10]]
  upper := ![[0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]]
  sign := ![1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1]

/-- A function of the ends of the arcs, given by its values on the two sides. -/
def onSides {α : Type*} (l r : Fin 12 → α) (h : Fin 12 × ℤˣ) : α := if h.2 = 1 then l h.1 else r h.1

theorem isHeegaardDiagram_poincare : poincare.IsHeegaardDiagram := by
  constructor
  · refine isGenusZero_of_labels _ _ (a := 4) (b := 12) (c := 10)
      (onSides ![0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 0] ![1, 1, 1, 1, 3, 1, 3, 3, 3, 1, 3, 1])
      (onSides ![0, 2, 3, 4, 5, 5, 1, 7, 8, 9, 11, 11] ![1, 0, 2, 3, 4, 6, 6, 8, 9, 10, 10, 7])
      (onSides ![0, 1, 2, 3, 4, 6, 8, 7, 6, 5, 0, 4] ![0, 1, 2, 3, 5, 7, 9, 7, 6, 9, 3, 8])
      (onSides ![0, 3, 4, 4, 3, 2, 3, 4, 5, 3, 2, 1] ![4, 1, 2, 3, 5, 5, 6, 5, 4, 4, 5, 5])
      (0, 1) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
  · refine isGenusZero_of_labels _ _ (a := 4) (b := 12) (c := 10)
      (onSides ![0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2] ![1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3])
      (onSides ![0, 2, 3, 4, 5, 7, 9, 11, 5, 4, 6, 8] ![1, 0, 2, 3, 6, 8, 10, 10, 11, 7, 9, 1])
      (onSides ![0, 1, 2, 3, 4, 6, 8, 7, 6, 4, 3, 5] ![0, 1, 2, 3, 5, 7, 9, 7, 6, 8, 0, 9])
      (onSides ![0, 3, 4, 4, 3, 2, 1, 5, 4, 5, 5, 6] ![4, 1, 2, 3, 4, 5, 5, 4, 5, 3, 2, 3])
      (0, 1) ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

/-- The 3-sphere with two lower circles too many: the first one bounds a disc, across which the
upper circle passes, and the last one has no crossing. -/
def redundant : CrossingCode 3 1 (Fin 3) where
  lower := ![[0, 1], [2], []]
  upper := ![[2, 0, 1]]
  sign := ![1, -1, 1]

/-- **A diagram may have more circles than the genus**, and then the circles of a family cut the
surface into several pieces. -/
theorem isHeegaardDiagram_redundant : redundant.IsHeegaardDiagram := by decide +kernel

/-- One circle in each family, with four crossings in the orders `0 1 2 3` and `0 2 1 3`. -/
def crossed (s : Fin 4 → ℤˣ) : CrossingCode 1 1 (Fin 4) where
  lower := ![[0, 1, 2, 3]]
  upper := ![[0, 2, 1, 3]]
  sign := s

/-- The signs matter: with equal signs the surface has genus two, and neither circle is enough for
it; with two opposite signs it is a torus, on which one of the circles bounds a disc. -/
theorem not_isHeegaardDiagram_crossed :
    (¬ (crossed ![1, 1, 1, 1]).IsHandlebodyDiagram ∧
      ¬ (crossed ![1, 1, 1, 1]).swap.IsHandlebodyDiagram) ∧
    (¬ (crossed ![1, 1, -1, -1]).IsHandlebodyDiagram ∧
      (crossed ![1, 1, -1, -1]).swap.IsHandlebodyDiagram) ∧
    (crossed ![1, -1, 1, -1]).IsHandlebodyDiagram ∧
      ¬ (crossed ![1, -1, 1, -1]).swap.IsHandlebodyDiagram := by decide +kernel

/-- The two upper circles form a handlebody diagram, the lower circle does not. -/
def half : CrossingCode 1 2 (Fin 3) where
  lower := ![[0, 1, 2]]
  upper := ![[0], [2, 1]]
  sign _ := 1

theorem not_isHeegaardDiagram_half : ¬ half.IsHandlebodyDiagram ∧
    half.swap.IsHandlebodyDiagram ∧ ¬ half.IsHeegaardDiagram := by decide +kernel

end Published3.CrossingCode.Sanity
