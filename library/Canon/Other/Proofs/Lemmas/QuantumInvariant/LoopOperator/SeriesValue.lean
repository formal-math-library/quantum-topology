import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.SeriesTop
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Values of power series at a real number

A series has the value `x` at `t` if it converges there absolutely with sum `x`. Values multiply,
and the exponential series of an element has the exponential as value.
-/

noncomputable section

open PowerSeries Finset
open scoped Nat

namespace Canon.LoopOperator

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- The series converges absolutely at `t` with sum `x`. -/
def HasValue (F : B⟦X⟧) (t : ℝ) (x : B) : Prop :=
  Summable (fun d => ‖t ^ d • coeff d F‖) ∧ HasSum (fun d => t ^ d • coeff d F) x

namespace HasValue

variable {F F' : B⟦X⟧} {t : ℝ} {x x' : B}

omit [CompleteSpace B] in
/-- A constant series. -/
theorem const (t : ℝ) (b : B) : HasValue (C b) t b := by
  have e : (fun d : ℕ => t ^ d • coeff d (C b)) = fun d => if d = 0 then b else 0 :=
    funext fun d => by
    rcases d with _ | d <;> simp [coeff_C]
  refine ⟨?_, by rw [e]; exact hasSum_ite_eq 0 b⟩
  rw [show (fun d : ℕ => ‖t ^ d • coeff d (C b)‖) = fun d => if d = 0 then ‖b‖ else 0 from
    funext fun d => by rw [congrFun e d]; split <;> simp]
  exact (hasSum_ite_eq 0 ‖b‖).summable

omit [CompleteSpace B] in
/-- The value is unique. -/
theorem unique (h : HasValue F t x) (h' : HasValue F t x') : x = x' :=
  h.2.unique h'.2

omit [CompleteSpace B] in
/-- A sum has the sum of the values. -/
theorem add (h : HasValue F t x) (h' : HasValue F' t x') : HasValue (F + F') t (x + x') := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (h.1.add h'.1), ?_⟩
  · rw [map_add, smul_add]
    exact norm_add_le _ _
  · simpa [smul_add] using h.2.add h'.2

omit [CompleteSpace B] in
/-- A finite sum has the sum of the values. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → B⟦X⟧} {x : ι → B}
    (h : ∀ i ∈ s, HasValue (F i) t (x i)) : HasValue (∑ i ∈ s, F i) t (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const t (0 : B)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- A product has the product of the values. -/
theorem mul (h : HasValue F t x) (h' : HasValue F' t x') : HasValue (F * F') t (x * x') := by
  have e : ∀ d, t ^ d • coeff d (F * F') =
      ∑ p ∈ antidiagonal d, t ^ p.1 • coeff p.1 F * (t ^ p.2 • coeff p.2 F') := fun d => by
    rw [coeff_mul, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, mem_antidiagonal.1 hp]
  have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  refine ⟨hn.congr fun d => by rw [e d], ?_⟩
  simp only [e]
  rw [← h.2.tsum_eq, ← h'.2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1]
  exact hn.of_norm.hasSum

/-- The product of a list has the product of the values. -/
theorem list_prod {ι : Type*} {F : ι → B⟦X⟧} {x : ι → B} :
    ∀ {l : List ι}, (∀ i ∈ l, HasValue (F i) t (x i)) →
      HasValue (l.map F).prod t (l.map x).prod
  | [], _ => by simpa using const t (1 : B)
  | i :: l, h => by
    simpa using (h i (by simp)).mul (list_prod fun j hj => h j (by simp [hj]))

/-- A finite product has the product of the values. -/
theorem finset_prod {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {ι : Type*} (s : Finset ι) {F : ι → B⟦X⟧} {x : ι → B}
    (h : ∀ i ∈ s, HasValue (F i) t (x i)) : HasValue (∏ i ∈ s, F i) t (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const t (1 : B)
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

omit [CompleteSpace B] in
/-- A continuous linear map carries values to values. -/
theorem map {B' : Type*} [NormedRing B'] [NormedAlgebra ℝ B'] (L : B →L[ℝ] B')
    (h : HasValue F t x) : HasValue (mk fun d => L (coeff d F)) t (L x) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (h.1.mul_left ‖L‖),
    by simpa [Function.comp_def] using h.2.map L L.continuous⟩
  rw [coeff_mk, ← map_smul]
  exact L.le_opNorm _

end HasValue

/-- The exponential series has the exponential as value. -/
theorem hasValue_expSeries (t : ℝ) (x : B) :
    HasValue (expSeries x) t (NormedSpace.exp (t • x)) := by
  have e : ∀ d, t ^ d • coeff d (expSeries x) = ((d ! : ℝ))⁻¹ • (t • x) ^ d := fun d => by
    rw [expSeries, coeff_mk, _root_.smul_pow, smul_comm]
  exact ⟨(NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • x)).congr fun d => by rw [e d],
    by simpa only [e] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • x)⟩

end Canon.LoopOperator
