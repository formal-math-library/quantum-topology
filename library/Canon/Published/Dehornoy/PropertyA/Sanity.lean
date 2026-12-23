import Canon.Published.Dehornoy.PropertyA
import Canon.Lemmas.Braid.Dehornoy.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement

/-!
# Tests for Property A of the braid generators

* The Artin generators of the braid group have Property A, and so have the free generators of a free
  group. The images of the Artin generators under a homomorphism `f` have it exactly when `f` sends
  no `σ`-positive braid to `1`, and exactly when `f` is injective.
* One element of a group has Property A exactly when it has infinite order; a family with two equal
  members never has it, and neither has a family in a finite group.
* For the Artin generators Property A says that no braid is smaller than itself in the Dehornoy
  ordering.
* The order of the elements matters: in the group of the Klein bottle a pair has Property A, and the
  same pair in the other order does not.
-/

namespace Published.Dehornoy

open Braid Braid.BraidGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- The Artin generators of the braid group have Property A. -/
theorem hasPropertyA_sigma (n : ℕ) : HasPropertyA (σ : Fin (n - 1) → BraidGroup n) := by
  intro i w hw
  rw [← mk_eq_lift]
  exact mk_mk_ne_one_of_pos hw.2.2 hw.1 hw.2.1

/-- The value of a word in the images of the Artin generators is the image of its braid. -/
theorem lift_comp_sigma (f : BraidGroup n →* G) (w : FreeGroup (Fin (n - 1))) :
    FreeGroup.lift (fun i => f (σ i)) w = f (mk n w) := by
  have h : FreeGroup.lift (fun i => f (σ i)) = f.comp (mk n) :=
    FreeGroup.ext_hom _ _ fun i => by simp
  rw [h]
  rfl

/-- The images of the Artin generators under a homomorphism have Property A exactly when no
`σ`-positive braid is sent to `1`. -/
theorem hasPropertyA_hom_iff (f : BraidGroup n →* G) :
    HasPropertyA (fun i => f (σ i)) ↔ ∀ β : BraidGroup n, β.IsSigmaPositive → f β ≠ 1 := by
  constructor
  · intro h β hβ
    obtain ⟨i, w, hw, rfl⟩ := isSigmaPositive_iff_exists_mk.1 hβ
    rw [← lift_comp_sigma]
    exact h i w hw
  · intro h i w hw
    rw [lift_comp_sigma]
    exact h _ (isSigmaPositive_iff_exists_mk.2 ⟨i, w, hw, rfl⟩)

/-- The images of the Artin generators under a homomorphism have Property A exactly when the
homomorphism is injective. -/
theorem hasPropertyA_hom_iff_injective (f : BraidGroup n →* G) :
    HasPropertyA (fun i => f (σ i)) ↔ Function.Injective f := by
  rw [hasPropertyA_hom_iff, injective_iff_map_eq_one]
  constructor
  · intro h β hβ
    rcases isSigmaPositive_or_isSigmaNegative_or_eq_one β with h1 | h1 | h1
    · exact absurd hβ (h β h1)
    · exact absurd (by rw [map_inv, hβ, inv_one]) (h β⁻¹ h1)
    · exact h1
  · exact fun h β hβ h1 => hβ.ne_one (h β h1)

/-- Property A of the Artin generators says that the Dehornoy ordering is irreflexive. -/
theorem hasPropertyA_sigma_iff_irrefl :
    HasPropertyA (σ : Fin (n - 1) → BraidGroup n) ↔ ∀ β : BraidGroup n, ¬DehornoyLT β β := by
  refine (hasPropertyA_hom_iff (MonoidHom.id (BraidGroup n))).trans ?_
  simp only [DehornoyLT, inv_mul_cancel, MonoidHom.id_apply]
  exact ⟨fun h _ h1 => h 1 h1 rfl, fun h β hβ h1 => h β (h1 ▸ hβ)⟩

/-- One element `a` of a group, as the image of the generator of the braid group on two strands, has
Property A exactly when no power of `a` with positive exponent is `1`. -/
theorem hasPropertyA_two_iff (a : G) :
    HasPropertyA (n := 2) (fun _ => a) ↔ ∀ k : ℕ, a ^ (k + 1) ≠ 1 := by
  have hval : ∀ k : ℕ, FreeGroup.lift (fun _ : Fin (2 - 1) => a)
      (FreeGroup.mk (List.replicate k ((0 : Fin (2 - 1)), true))) = a ^ k := fun k => by
    simp [FreeGroup.lift_mk]
  constructor
  · intro h k hk
    refine h 0 (List.replicate (k + 1) (0, true)) ⟨by simp, by simp, fun p _ => by omega⟩ ?_
    rw [hval, hk]
  · intro h i w hw
    have h0 : ∀ p ∈ w, p = ((0 : Fin (2 - 1)), true) := by
      rintro ⟨j, b⟩ hp
      obtain rfl : j = i := by omega
      obtain rfl : j = 0 := by omega
      cases b
      · exact absurd hp hw.2.1
      · rfl
    obtain ⟨k, rfl⟩ : ∃ k, w = List.replicate k ((0 : Fin (2 - 1)), true) :=
      ⟨w.length, List.eq_replicate_of_mem h0⟩
    cases k with
    | zero => exact absurd hw.1 (by simp)
    | succ k =>
      rw [hval]
      exact h k

/-- A family with two equal members does not have Property A: for `i < j` and `s i = s j` the word
`σ_i σ_j⁻¹` has the value `1`. -/
theorem not_hasPropertyA_of_eq {s : Fin (n - 1) → G} {i j : Fin (n - 1)} (hij : i < j)
    (h : s i = s j) : ¬HasPropertyA s := fun hA =>
  hA i [(i, true), (j, false)] ⟨by simp, by simp [hij.ne], by simp [hij.le]⟩
    (by simp [FreeGroup.lift_mk, h])

/-- A family in a finite group does not have Property A, as soon as it has a member. -/
theorem not_hasPropertyA_of_finite [Finite G] (s : Fin (n - 1) → G) (i : Fin (n - 1)) :
    ¬HasPropertyA s := by
  intro h
  obtain ⟨k, hk, h1⟩ := (isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (s i)))
  refine h i (List.replicate k (i, true)) ⟨by simp [hk.ne'], by simp, ?_⟩ ?_
  · intro p hp
    rw [List.eq_of_mem_replicate hp]
  · simp [FreeGroup.lift_mk, h1]

/-- The order of the elements matters. The maps `a : (x, y) ↦ (x + 1, -y)` and `b : (x, y) ↦ (x, y +
1)` generate the group of the Klein bottle. The pair `a, b` has Property A, and the pair `b, a` does
not, because `a b a⁻¹ b = 1`. -/
theorem hasPropertyA_klein (s : Fin (3 - 1) → Equiv.Perm (ℤ × ℤ))
    (h0 : ∀ p, s 0 p = (p.1 + 1, -p.2)) (h1 : ∀ p, s 1 p = (p.1, p.2 + 1)) :
    HasPropertyA s ∧ ¬HasPropertyA (s ∘ Fin.rev) := by
  have hi : ∀ i : Fin (3 - 1), i = 0 ∨ i = 1 := by decide
  have h1' : ∀ p, (s 1)⁻¹ p = (p.1, p.2 - 1) := fun p => by
    rw [Equiv.Perm.inv_eq_iff_eq, h1]; simp
  constructor
  · have hx : ∀ w : List (Fin (3 - 1) × Bool), (0, false) ∉ w → ∀ p : ℤ × ℤ,
        (FreeGroup.lift s (FreeGroup.mk w) p).1 = p.1 + w.count (0, true) := fun w hw p => by
      rw [FreeGroup.lift_mk]
      induction w with
      | nil => simp
      | cons l w ih =>
        obtain ⟨j, c⟩ := l
        have h := ih fun h => hw (List.mem_cons_of_mem _ h)
        rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        obtain rfl | rfl := hi j
        · cases c
          · exact absurd List.mem_cons_self hw
          · simp [h0, h, add_assoc]
        · cases c <;> simp [h1, h1', h]
    have hy : ∀ (k : ℕ) (p : ℤ × ℤ), ((s 1 ^ k) p).2 = p.2 + k := fun k p => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]; push_cast; ring
    intro i w hw h2
    have h3 := List.count_pos_iff.2 hw.1
    obtain rfl | rfl := hi i
    · have h4 := hx w hw.2.1 0
      rw [h2] at h4
      simp at h4
      omega
    · have h4 : w = List.replicate w.length (1, true) := by
        refine List.eq_replicate_of_mem fun l hl => ?_
        obtain ⟨j, c⟩ := l
        obtain rfl | rfl := hi j
        · exact absurd (hw.2.2 _ hl) (show ¬(1 : Fin (3 - 1)) ≤ 0 by decide)
        · cases c
          · exact absurd hl hw.2.1
          · rfl
      have h5 := hy w.length 0
      rw [h4, FreeGroup.lift_mk, List.map_replicate, List.prod_replicate, cond_true] at h2
      rw [h2] at h5
      have h6 := List.length_pos_of_mem hw.1
      simp at h5
      omega
  · intro h
    have hab : s 0 * s 1 = (s 1)⁻¹ * s 0 :=
      eq_inv_mul_of_mul_eq (Equiv.ext fun p => by simp [h0, h1])
    refine h 0 [(1, true), (0, true), (1, false), (0, true)] (by decide) ?_
    simp [FreeGroup.lift_mk, ← mul_assoc, hab]

/-- A family has Property A if its image under a homomorphism has it. -/
theorem HasPropertyA.of_map {H : Type*} [Group H] {s : Fin (n - 1) → G} (f : G →* H)
    (h : HasPropertyA fun i => f (s i)) : HasPropertyA s := by
  intro i w hw h1
  refine h i w hw ?_
  have h2 : FreeGroup.lift (fun i => f (s i)) = f.comp (FreeGroup.lift s) :=
    FreeGroup.ext_hom _ _ fun i => by simp
  rw [h2, MonoidHom.comp_apply, h1, map_one]

/-- The free generators of a free group have Property A. -/
theorem hasPropertyA_freeGroup_of : HasPropertyA (FreeGroup.of : Fin (n - 1) → _) :=
  HasPropertyA.of_map (mk n) (hasPropertyA_sigma n)

end Published.Dehornoy
