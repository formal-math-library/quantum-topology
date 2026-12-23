/-
Tests of the summands of the arc algebra.
-/
import Canon.Lemmas.Links3.Khovanov.SummandProduct
import Canon.Published3.ArcAlgebra.Summand

/-!
# The summands `_b(Hⁿ)_a`, tested

* The arc algebra is the direct sum of its summands.
* The product carries `_d(Hⁿ)_c × _c(Hⁿ)_a` into `_d(Hⁿ)_a`, and it is zero on
  `_d(Hⁿ)_c × _b(Hⁿ)_a` for `c ≠ b`.
* On two points there is one summand, the whole of `H¹`; on four points the unit of `H²` lies in
  none of the four summands.
-/

namespace Published3.ArcAlgebra.SummandSanity

open KhovanovArc

variable {n : ℕ}

/-- A coordinate of a sum of elements of the arc algebra. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ArcAlgebra n)
    (v : Generator (vertical n) (verticalState n)) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- The arc algebra is the direct sum of the summands `_b(Hⁿ)_a`: every element is in exactly one
way a sum of elements of them. -/
theorem existsUnique_sum (x : ArcAlgebra n) :
    ∃! y : ∀ p : Matching n × Matching n, summand p.2 p.1, ∑ p, (y p : ArcAlgebra n) = x := by
  have key : ∀ (y : ∀ p : Matching n × Matching n, summand p.2 p.1) v,
      (∑ p, (y p : ArcAlgebra n)) v = (y v.1 : ArcAlgebra n) v := fun y v => by
    refine (sum_apply _ _ v).trans (Fintype.sum_eq_single v.1 fun p hp => ?_)
    exact not_not.1 fun h => hp ((y p).2 v h).symm
  refine ⟨fun p => ⟨fun v => if v.1 = p then x v else 0, fun v hv => ?_⟩, funext fun v => ?_,
    fun y hy => funext fun p => Subtype.ext (funext fun v => ?_)⟩
  · exact of_not_not fun h => hv (if_neg h)
  · exact (key _ v).trans (if_pos rfl)
  · show (y p : ArcAlgebra n) v = if v.1 = p then x v else 0
    split_ifs with h
    · subst h
      rw [← hy, key]
    · exact not_not.1 fun h' => h ((y p).2 v h')

/-- The product of elements of `_d(Hⁿ)_c` and `_c(Hⁿ)_a` lies in `_d(Hⁿ)_a`. -/
theorem mul_mem (d c a : Matching n) (x y : ArcAlgebra n) (hx : x ∈ summand d c)
    (hy : y ∈ summand c a) : x * y ∈ summand d a :=
  mul_mem_summand hx hy

/-- The product of elements of `_d(Hⁿ)_c` and `_b(Hⁿ)_a` is zero when `c` and `b` differ. -/
theorem mul_eq_zero (n : ℕ) (d c b a : Matching n) (x y : ArcAlgebra n) (hx : x ∈ summand d c)
    (hy : y ∈ summand b a) (h : c ≠ b) : x * y = 0 :=
  mul_eq_zero_of_ne hx hy h

/-- There is one matching of two points, and its summand is all of `H¹`. -/
theorem summand_eq_top (a b : Matching 1) : summand b a = ⊤ := by
  have h : ∀ (a b : Matching 1) (v : Generator (vertical 1) (verticalState 1)), v.1 = (a, b) := by
    decide +kernel
  exact eq_top_iff.2 fun x _ v _ => h a b v

/-- The unit of `H²` lies in none of the summands. -/
theorem one_notMem_summand (a b : Matching 2) : (1 : ArcAlgebra 2) ∉ summand b a := by
  have h : ∀ a b : Matching 2, ∃ v : Generator (vertical 2) (verticalState 2),
      unitVector 2 v ≠ 0 ∧ v.1 ≠ (a, b) := by
    decide +kernel
  intro h1
  obtain ⟨v, hv, hne⟩ := h a b
  exact hne (h1 v hv)

end Published3.ArcAlgebra.SummandSanity
