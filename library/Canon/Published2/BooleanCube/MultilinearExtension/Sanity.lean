import Canon.Published2.BooleanCube.MultilinearExtension
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Tests for the multilinear extension of a function on the Boolean cube

The multilinear extension is the only function which is affine in each variable and agrees with the
given one on the vertices.
-/

namespace Published2.BooleanCube.MultilinearExtensionSanity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The multilinear extension agrees with the function on the vertices. -/
theorem apply_vertex (f : (ι → Bool) → R) (b : ι → Bool) :
    multilinearExtension f (fun i => if b i then 1 else 0) = f b := by
  rw [multilinearExtension, Finset.sum_eq_single b]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    cases b i <;> simp
  · intro c _ hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    cases hb : b i <;> cases hc : c i <;> simp_all
  · simp

/-- The multilinear extension is affine in each variable. -/
theorem apply_update (f : (ι → Bool) → R) (x : ι → R) (i : ι) (t : R) :
    multilinearExtension f (Function.update x i t) =
      (1 - t) * multilinearExtension f (Function.update x i 0) +
        t * multilinearExtension f (Function.update x i 1) := by
  simp only [multilinearExtension, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (s : R) : (∏ j, if b j then Function.update x i s j else 1 - Function.update x i s j) =
      (if b i then s else 1 - s) * ∏ j ∈ Finset.univ.erase i, if b j then x j else 1 - x j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, h, h]
  cases b i <;> simp <;> ring

/-- **Uniqueness.**  A function which is affine in each variable is the multilinear extension of its
values at the vertices. -/
theorem eq_multilinearExtension (g : (ι → R) → R) (hg : ∀ x i t, g (Function.update x i t) =
    (1 - t) * g (Function.update x i 0) + t * g (Function.update x i 1)) :
    g = multilinearExtension fun b => g fun i => if b i then 1 else 0 := by
  have h (s : Finset ι) : ∀ x : ι → R, (∀ i ∉ s, x i = 0 ∨ x i = 1) →
      g x = multilinearExtension (fun b => g fun i => if b i then 1 else 0) x := by
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      choose b hb using fun i => show ∃ b : Bool, x i = if b then 1 else 0 from
        (hx i (by simp)).elim (fun h => ⟨false, by simpa using h⟩) fun h => ⟨true, by simpa using h⟩
      rw [funext hb, apply_vertex]
    | insert i s _ ih =>
      intro x hx
      rw [← Function.update_eq_self i x, hg, apply_update, ih, ih]
      all_goals
        intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simpa [hji] using hx j (by simp [hji, hj])
  exact funext fun x => h Finset.univ x (by simp)

/-- The conjunction of two bits extends to the product. -/
theorem apply_and (x y : R) :
    multilinearExtension (fun b : Fin 2 → Bool => if b 0 && b 1 then 1 else 0) ![x, y] =
      x * y := by
  rw [multilinearExtension, ← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type]

/-- The exclusive disjunction of two bits extends to `x + y - 2 x y`. -/
theorem apply_xor (x y : R) :
    multilinearExtension (fun b : Fin 2 → Bool => if xor (b 0) (b 1) then 1 else 0) ![x, y] =
      x + y - 2 * x * y := by
  rw [multilinearExtension, ← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type]
  ring

end Published2.BooleanCube.MultilinearExtensionSanity
