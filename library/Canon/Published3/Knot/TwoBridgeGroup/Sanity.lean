/-
Tests of the relation and of the words of two-bridge knot groups.
-/
import Canon.Published3.Knot.TwoBridgeGroup
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Tests of two-bridge knot groups

* The words of the unknot, of the trefoil and of the figure-eight knot, and those of the torus knots
  `b(2 d + 1, 1)`, which are the powers of `a b`.
* The word of a knot stays the same when it is read from right to left with `a` and `b` exchanged.
* The pairs with the relation `w x = y w` are the homomorphisms from the group with this relation.
  Over an abelian group the relation says `x = y`.  For the trefoil it is `x y x = y x y`, and two
  transpositions satisfy it; for two involutions `x` and `y` and the knot `b(p, m)` it says that the
  order of `x y` divides `p`.
-/

namespace Published3.TwoBridgeGroupSanity

open FreeGroup (of)

variable {G H : Type*} [Group G] [Group H]

/-! ### The words -/

/-- The word of the unknot `b(1, 1)` is empty. -/
theorem twoBridgeWord_one (m : ℕ) : twoBridgeWord 1 m = 1 := rfl

/-- The word of the trefoil knot `b(3, 1)`. -/
theorem twoBridgeWord_three_one : twoBridgeWord 3 1 = of 0 * of 1 := rfl

/-- The word of the figure-eight knot `b(5, 3)`. -/
theorem twoBridgeWord_five_three : twoBridgeWord 5 3 = of 0 * (of 1)⁻¹ * (of 0)⁻¹ * of 1 := rfl

/-- The word of the knot `b(7, 3)`. -/
theorem twoBridgeWord_seven_three :
    twoBridgeWord 7 3 = of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ * of 0 * of 1 := rfl

/-- The word of the torus knot `b(2 d + 1, 1)` is the power `(a b)^d`. -/
theorem twoBridgeWord_torus (d : ℕ) : twoBridgeWord (2 * d + 1) 1 = (of 0 * of 1) ^ d := by
  have key : ∀ p e : ℕ, 2 * e < p → FreeGroup.mk ((List.range (2 * e)).map fun i =>
      ((if Even i then 0 else 1 : Fin 2), decide (Even ((i + 1) * 1 / p)))) =
        (of 0 * of 1) ^ e := by
    intro p e
    induction e with
    | zero => exact fun _ => rfl
    | succ e ih =>
      intro h
      rw [pow_succ, ← ih (by omega), show 2 * (e + 1) = 2 * e + 1 + 1 by ring, List.range_succ,
        List.range_succ]
      have h1 : (2 * e + 1) * 1 / p = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : (2 * e + 1 + 1) * 1 / p = 0 := Nat.div_eq_of_lt (by omega)
      simp only [List.map_append, List.map_cons, List.map_nil, h1, h2, List.append_assoc]
      simp [← FreeGroup.mul_mk]
      rfl
  exact key (2 * d + 1) d (by omega)

/-- Reading a word from right to left with the two letters exchanged. -/
def turn (w : FreeGroup (Fin 2)) : FreeGroup (Fin 2) :=
  (FreeGroup.lift ![(of 1)⁻¹, (of 0)⁻¹] w)⁻¹

theorem turn_mk (L : List (Fin 2 × Bool)) :
    turn (FreeGroup.mk L) = FreeGroup.mk (L.map fun x => (x.1 + 1, x.2)).reverse := by
  induction L with
  | nil => exact inv_one
  | cons x L ih =>
    rw [List.map_cons, List.reverse_cons, ← FreeGroup.mul_mk, ← ih, turn, turn,
      show FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L from rfl,
      map_mul, mul_inv_rev]
    congr 1
    obtain ⟨i, b⟩ := x
    fin_cases i <;> cases b <;> rfl

/-- The sign of a letter is that of the letter at the same distance from the other end. -/
theorem even_div_iff {p m j : ℕ} (hm : Odd m) (h : p.Coprime m) (hj : 0 < j) (hjp : j < p) :
    Even ((p - j) * m / p) ↔ Even (j * m / p) := by
  have hr : j * m % p ≠ 0 := fun h0 =>
    absurd (Nat.le_of_dvd hj (h.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))) (by omega)
  have h1 : (p - j) * m / p + j * m / p + 1 = m := by
    have hq : j * m / p < m := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hjp hm.pos)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt hq
    have h2 : (p - j) * m = p - j * m % p + p * t := by
      have h3 := Nat.div_add_mod (j * m) p
      have h4 := Nat.mod_lt (j * m) (by omega : 0 < p)
      have h5 : p * m = p * (j * m / p) + p * t + p := by
        conv_lhs => rw [ht]
        ring
      rw [Nat.sub_mul]
      omega
    rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega
  have h2 : Even ((p - j) * m / p + j * m / p) := by
    rw [← Nat.not_odd_iff_even]
    intro h3
    exact absurd (h1 ▸ h3.add_one) (Nat.not_even_iff_odd.2 hm)
  exact (Nat.even_add.1 h2)

/-- The word of a two-bridge knot stays the same when it is read from right to left with `a` and `b`
exchanged. -/
theorem turn_twoBridgeWord {p m : ℕ} (hp : Odd p) (hm : Odd m) (h : p.Coprime m) :
    turn (twoBridgeWord p m) = twoBridgeWord p m := by
  rw [twoBridgeWord, turn_mk]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at h1
  obtain ⟨k, hk⟩ := hp
  rw [List.getElem_reverse]
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  have h3 := even_div_iff hm h (Nat.succ_pos i) (by omega : i + 1 < p)
  rw [show p - 1 - 1 - i + 1 = p - (i + 1) by omega]
  refine Prod.ext ?_ (decide_eq_decide.2 h3)
  have h4 : Even (p - 1 - 1 - i) ↔ ¬ Even i := by
    rw [Nat.even_iff, Nat.even_iff]
    omega
  by_cases hi : Even i <;> simp [h4, hi]

/-! ### The relation -/

/-- For the unknot the relation says that the two meridians agree. -/
theorem twoBridgeRelation_unknot_iff (m : ℕ) (x y : G) :
    TwoBridgeRelation (twoBridgeWord 1 m) x y ↔ x = y := by
  rw [twoBridgeWord_one, TwoBridgeRelation, map_one, one_mul, mul_one]

/-- For the trefoil the relation is that of the braid group on three strands. -/
theorem twoBridgeRelation_trefoil_iff (x y : G) :
    TwoBridgeRelation (twoBridgeWord 3 1) x y ↔ x * y * x = y * x * y := by
  simp [twoBridgeWord_three_one, TwoBridgeRelation, mul_assoc]

/-- For the figure-eight knot the relation is the usual one, `x v = v y` with `v = y⁻¹ x y x⁻¹`. -/
theorem twoBridgeRelation_figureEight_iff (x y : G) :
    TwoBridgeRelation (twoBridgeWord 5 3) x y ↔
      x * (y⁻¹ * x * y * x⁻¹) = y⁻¹ * x * y * x⁻¹ * y := by
  have h : FreeGroup.lift ![x, y] (twoBridgeWord 5 3) = (y⁻¹ * x * y * x⁻¹)⁻¹ := by
    simp [twoBridgeWord_five_three, mul_assoc]
  rw [TwoBridgeRelation, h, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]

private theorem lift_relator (w : FreeGroup (Fin 2)) (x y : G) :
    FreeGroup.lift ![x, y] (w * of 0 * (of 1 * w)⁻¹) = 1 ↔ TwoBridgeRelation w x y := by
  rw [map_mul, map_inv, map_mul, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    mul_inv_eq_one]
  rfl

/-- The pairs that satisfy the relation are the homomorphisms from the group with two generators and
this relation. -/
theorem twoBridgeRelation_iff_exists_hom (w : FreeGroup (Fin 2)) (x y : G) :
    TwoBridgeRelation w x y ↔
      ∃ φ : PresentedGroup {w * of 0 * (of 1 * w)⁻¹} →* G,
        φ (PresentedGroup.of 0) = x ∧ φ (PresentedGroup.of 1) = y := by
  constructor
  · intro h
    refine ⟨PresentedGroup.toGroup (f := ![x, y]) ?_, ?_, ?_⟩
    · rintro r rfl
      exact (lift_relator w x y).2 h
    · exact PresentedGroup.toGroup.of _
    · exact PresentedGroup.toGroup.of _
  · rintro ⟨φ, rfl, rfl⟩
    have h1 : (PresentedGroup.mk {w * of 0 * (of 1 * w)⁻¹}) (w * of 0 * (of 1 * w)⁻¹) = 1 :=
      PresentedGroup.one_of_mem rfl
    have h2 : φ.comp (PresentedGroup.mk {w * of 0 * (of 1 * w)⁻¹}) =
        FreeGroup.lift ![φ (PresentedGroup.of 0), φ (PresentedGroup.of 1)] := by
      ext i
      fin_cases i <;> simp [PresentedGroup.of]
    have h3 := congrArg φ h1
    rw [map_one, ← MonoidHom.comp_apply, h2] at h3
    exact (lift_relator w _ _).1 h3

/-- Homomorphisms to abelian groups send both meridians to the same element. -/
theorem twoBridgeRelation_comm_iff {A : Type*} [CommGroup A] (w : FreeGroup (Fin 2)) (x y : A) :
    TwoBridgeRelation w x y ↔ x = y := by
  rw [TwoBridgeRelation, mul_comm, mul_left_inj]

/-- The dihedral representations: for two involutions `x` and `y` the relation of `b(p, m)` says
that the order of `x y` divides the determinant `p` of the knot. -/
theorem twoBridgeRelation_involution_iff (d m : ℕ) {x y : G} (hx : x * x = 1) (hy : y * y = 1) :
    TwoBridgeRelation (twoBridgeWord (2 * d + 1) m) x y ↔ (x * y) ^ (2 * d + 1) = 1 := by
  have hx' : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have hy' : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have key : ∀ p e : ℕ, FreeGroup.lift ![x, y] (FreeGroup.mk ((List.range (2 * e)).map fun i =>
      ((if Even i then 0 else 1 : Fin 2), decide (Even ((i + 1) * m / p))))) = (x * y) ^ e := by
    intro p e
    induction e with
    | zero => exact (map_one _).trans (pow_zero _).symm
    | succ e ih =>
      rw [pow_succ, ← ih, show 2 * (e + 1) = 2 * e + 1 + 1 by ring, List.range_succ,
        List.range_succ]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        ← FreeGroup.mul_mk, map_mul]
      congr 1
      have h1 : ¬ Even (2 * e + 1) := by simp
      cases decide (Even ((2 * e + 1) * m / p)) <;>
        cases decide (Even ((2 * e + 1 + 1) * m / p)) <;> simp [h1, hx', hy']
  rw [TwoBridgeRelation, twoBridgeWord, show 2 * d + 1 - 1 = 2 * d by omega, key]
  rw [← mul_pow_mul y x d, show y * x = (x * y)⁻¹ by rw [mul_inv_rev, hx', hy'], inv_pow,
    eq_inv_mul_iff_mul_eq, pow_succ, two_mul, pow_add, ← mul_assoc, ← mul_assoc,
    mul_eq_one_iff_eq_inv, hy']

/-- Two transpositions of three letters that do not commute satisfy the relation of the trefoil. -/
theorem twoBridgeRelation_perm :
    TwoBridgeRelation (of 0 * of 1) (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2) := by
  rw [TwoBridgeRelation, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  decide

/-- They do not satisfy the relation of the unknot. -/
theorem not_twoBridgeRelation_perm :
    ¬ TwoBridgeRelation 1 (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2) := by
  rw [TwoBridgeRelation, map_one]
  decide

end Published3.TwoBridgeGroupSanity
