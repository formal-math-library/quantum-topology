/-
The exchange of the first and the third curve of the chain.
-/
import Canon.Surface.Wajnryb.Proofs.Algebra.Lantern
import Canon.Surface.Wajnryb.Proofs.Push.Groups
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# The swap of two curves

The half twist `q` of the chain `c 1, c 2, c 3` exchanges `c 1` and `c 3`. In a group with
Wajnryb's relations its square fixes `c 1`, the triangle of `c 1, c 3, c 5` closes in the group of
`c 1`, and together with that group it generates everything.

## Main definitions

* `Surface.Wajnryb.swapWord`: the element `q`.
* `Surface.Wajnryb.swapGroup`: the elements of the group of the first curve that remain in it when
  pulled back by `q`.

## Main statements

* `Surface.Wajnryb.Relations.swapWord_mul_self_mem`, `Surface.Wajnryb.Relations.triangle_mem`.
* `Surface.Wajnryb.Relations.twistSet_subset`: the twists about curves disjoint from both curves
  lie in `swapGroup`.
-/

open Braid

namespace Surface.Wajnryb

variable {G : Type*} [Group G] (g : ℕ) (x : ℕ → G)

/-- The half twist of the first three members, exchanging the first and the third. -/
def swapWord : G := x 1 * x 2 * x 3 * x 1 * x 2 * x 1

/-- The words fixing the first curve that still fix it pulled back by the swap. -/
def swapGroup : Subgroup G :=
  curveGroup g x ⊓ (curveGroup g x).map (MulAut.conj (swapWord x)).toMonoidHom

variable {g x}

/-- Membership in the group of the pair. -/
theorem mem_swapGroup {u : G} :
    u ∈ swapGroup g x ↔
      u ∈ curveGroup g x ∧ (swapWord x)⁻¹ * u * swapWord x ∈ curveGroup g x := by
  rw [swapGroup, Subgroup.mem_inf, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

private theorem braid_swap :
    let S : Fin 5 → BraidGroup 6 := fun i => BraidGroup.σ i
    let q := S 0 * S 1 * S 2 * S 0 * S 1 * S 0
    let w := S 3 * S 4 * S 2 * S 3
    let f := S 1 * S 0 * S 0 * S 1
    q * S 0 = S 2 * q ∧ q * S 2 = S 0 * q ∧ q * q = (S 0 * S 1 * S 2) ^ 4 ∧
      q = S 1 * S 2 * S 0 * S 1 * (S 2 * S 0) ∧ S 4 * q = q * S 4 ∧
      q * w * q = w * q * (S 3 * S 2 * S 4 * S 3 * (S 2 * S 2)) ∧
      S 1 = q * (S 0)⁻¹ * S 3 * q * f⁻¹ * (S 2)⁻¹ * (S 3)⁻¹ * q⁻¹ * S 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

namespace Relations

variable (R : Relations g x)
include R

/-- The identities of the swap, in the group. -/
theorem swapWord_identities :
    swapWord x * x 1 = x 3 * swapWord x ∧ swapWord x * x 3 = x 1 * swapWord x ∧
      swapWord x * swapWord x = (x 1 * x 2 * x 3) ^ 4 ∧
      swapWord x = x 2 * x 3 * x 1 * x 2 * (x 3 * x 1) ∧ x 5 * swapWord x = swapWord x * x 5 ∧
      swapWord x * skipMover x * swapWord x =
        skipMover x * swapWord x * (x 4 * x 3 * x 5 * x 4 * (x 3 * x 3)) ∧
      x 2 = swapWord x * (x 1)⁻¹ * x 4 * swapWord x * (flipWord x)⁻¹ * (x 3)⁻¹ * (x 4)⁻¹ *
        (swapWord x)⁻¹ * x 4 := by
  have := R.three_le
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := braid_swap
  set φ := R.chainHom 0 5 (by omega)
  have hφ : ∀ i : Fin 5, φ (BraidGroup.σ i) = x (i.val + 1) := fun i =>
    (R.chainHom_σ 0 5 (by omega) i).trans (by rw [Nat.zero_add, add_comm])
  have e1 := congrArg φ h1
  have e2 := congrArg φ h2
  have e3 := congrArg φ h3
  have e4 := congrArg φ h4
  have e5 := congrArg φ h5
  have e6 := congrArg φ h6
  have e7 := congrArg φ h7
  simp only [map_mul, map_inv, map_pow, hφ] at e1 e2 e3 e4 e5 e6 e7
  exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

/-- The swap carries the first curve to the third. -/
theorem swapWord_conj_one : swapWord x * x 1 * (swapWord x)⁻¹ = x 3 := by
  rw [R.swapWord_identities.1, mul_inv_cancel_right]

/-- The swap carries the third curve to the first. -/
theorem swapWord_conj_three : swapWord x * x 3 * (swapWord x)⁻¹ = x 1 := by
  rw [R.swapWord_identities.2.1, mul_inv_cancel_right]

/-- The swap fixes the circle. -/
theorem commute_zero_swapWord : Commute (x 0) (swapWord x) := by
  have := R.three_le
  have h : ∀ i, 1 ≤ i → i ≤ 3 → Commute (x 0) (x i) := fun i hi hi' =>
    R.comm_zero i hi (by omega) (by omega)
  exact (((((h 1 le_rfl (by omega)).mul_right (h 2 (by omega) (by omega))).mul_right
    (h 3 (by omega) le_rfl)).mul_right (h 1 le_rfl (by omega))).mul_right
    (h 2 (by omega) (by omega))).mul_right (h 1 le_rfl (by omega))

/-- The swap fixes the later curves. -/
theorem commute_swapWord {i : ℕ} (hi : 5 ≤ i) (hig : i ≤ 2 * g) :
    Commute (x i) (swapWord x) := by
  have h : ∀ j, 1 ≤ j → j ≤ 3 → Commute (x i) (x j) := fun j hj hj' =>
    R.commute (by omega) hig hj (by omega) (by omega) (by omega)
  exact (((((h 1 le_rfl (by omega)).mul_right (h 2 (by omega) (by omega))).mul_right
    (h 3 (by omega) le_rfl)).mul_right (h 1 le_rfl (by omega))).mul_right
    (h 2 (by omega) (by omega))).mul_right (h 1 le_rfl (by omega))

/-- The square of the swap is the product of the two circles. -/
theorem swapWord_mul_self : swapWord x * swapWord x = x 0 * otherWord x :=
  R.swapWord_identities.2.2.1.trans R.chain

/-- The square of the swap fixes the first curve. -/
theorem swapWord_mul_self_mem : swapWord x * swapWord x ∈ keepGroup g x := by
  rw [R.swapWord_mul_self]
  exact mul_mem zero_mem_keepGroup otherWord_mem_keepGroup

omit R in
/-- The mover of the skip twist fixes the first curve. -/
theorem skipMover_mem (hg : 3 ≤ g) : skipMover x ∈ keepGroup g x :=
  have h : ∀ i, 3 ≤ i → i ≤ 5 → x i ∈ keepGroup g x := fun i hi hi' =>
    mem_keepGroup hi (by omega)
  mul_mem (mul_mem (mul_mem (h 4 (by omega) (by omega)) (h 5 (by omega) le_rfl))
    (h 3 le_rfl (by omega))) (h 4 (by omega) (by omega))

/-- The triangle of neighbours round `c 1, c 3, c 5` closes in the group of the first curve. -/
theorem triangle_mem :
    (skipMover x * swapWord x)⁻¹ * (swapWord x * skipMover x * swapWord x) ∈
      keepGroup g x := by
  have := R.three_le
  have h : ∀ i, 3 ≤ i → i ≤ 5 → x i ∈ keepGroup g x := fun i hi hi' =>
    mem_keepGroup hi (by omega)
  rw [R.swapWord_identities.2.2.2.2.2.1, inv_mul_cancel_left]
  exact mul_mem (mul_mem (mul_mem (mul_mem (h 4 (by omega) (by omega)) (h 3 le_rfl (by omega)))
    (h 5 (by omega) le_rfl)) (h 4 (by omega) (by omega)))
    (mul_mem (h 3 le_rfl (by omega)) (h 3 le_rfl (by omega)))

/-- Pulled back by the swap, the twist round `c 3, c 5` is the one round `c 1, c 5`. -/
theorem swapWord_conj_shift :
    (swapWord x)⁻¹ * lanternWord x 0 * swapWord x = lanternWord x 1 := by
  have := R.three_le
  have h : Commute (x 3 * x 1) (lanternWord x 1) :=
    (R.commute_skip (by omega) (by omega)).mul_left (R.commute_skip (by omega) (by omega))
  rw [shift_eq_conj_skip, R.swapWord_identities.2.2.2.1]
  calc _ = (x 3 * x 1)⁻¹ * (lanternWord x 1 * (x 3 * x 1)) := by group
    _ = lanternWord x 1 := by rw [← h.eq, inv_mul_cancel_left]

/-- Pulled back by the swap, the twist round `c 1, c 5` is that round `c 3, c 5` moved by the
square of the swap. -/
theorem swapWord_conj_skip :
    (swapWord x)⁻¹ * lanternWord x 1 * swapWord x =
      (swapWord x * swapWord x)⁻¹ * lanternWord x 0 * (swapWord x * swapWord x) := by
  rw [← R.swapWord_conj_shift]
  group

/-- The twists about the curves disjoint from `c 1` and `c 3` lie in the group of the pair. -/
theorem twistSet_subset {u : G}
    (hu : u ∈ ({x 0, x 1, x 3, otherWord x, lanternWord x 0, lanternWord x 1} : Set G) ∪
      x '' Set.Icc 5 (2 * g)) : u ∈ swapGroup g x := by
  have := R.three_le
  have hk : ∀ {a}, a ∈ keepGroup g x → a ∈ curveGroup g x := fun h => keepGroup_le_curveGroup h
  have fixed : ∀ {a}, a ∈ keepGroup g x → Commute a (swapWord x) → a ∈ swapGroup g x :=
    fun {a} ha hc => mem_swapGroup.2
      ⟨hk ha, by rw [mul_assoc, hc.eq, inv_mul_cancel_left]; exact hk ha⟩
  have hsq := hk R.swapWord_mul_self_mem
  rcases hu with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, ⟨hi, hig⟩, rfl⟩
  · exact fixed zero_mem_keepGroup R.commute_zero_swapWord
  · refine mem_swapGroup.2 ⟨hk one_mem_keepGroup, ?_⟩
    rw [← R.swapWord_conj_three, show (swapWord x)⁻¹ * (swapWord x * x 3 * (swapWord x)⁻¹) *
      swapWord x = x 3 by group]
    exact hk (mem_keepGroup le_rfl (by omega))
  · refine mem_swapGroup.2 ⟨hk (mem_keepGroup le_rfl (by omega)), ?_⟩
    rw [← R.swapWord_conj_one, show (swapWord x)⁻¹ * (swapWord x * x 1 * (swapWord x)⁻¹) *
      swapWord x = x 1 by group]
    exact hk one_mem_keepGroup
  · refine fixed otherWord_mem_keepGroup ?_
    have h := Commute.refl (swapWord x)
    rw [show otherWord x = (x 0)⁻¹ * (swapWord x * swapWord x) by
      rw [R.swapWord_mul_self, inv_mul_cancel_left]]
    exact R.commute_zero_swapWord.inv_left.mul_left (h.mul_left h)
  · refine mem_swapGroup.2 ⟨hk lanternWord_zero_mem_keepGroup, ?_⟩
    rw [R.swapWord_conj_shift]
    exact hk (lanternWord_one_mem_keepGroup R.three_le)
  · refine mem_swapGroup.2 ⟨hk (lanternWord_one_mem_keepGroup R.three_le), ?_⟩
    rw [R.swapWord_conj_skip]
    exact mul_mem (mul_mem (inv_mem hsq) (hk lanternWord_zero_mem_keepGroup)) hsq
  · exact fixed (mem_keepGroup (by omega) hig) (R.commute_swapWord hi hig)

end Relations

end Surface.Wajnryb
