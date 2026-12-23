import Canon.RepresentationTheory.Modular.MomentGraph.BottSamelson
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

noncomputable section

open LaurentPolynomial

open scoped Classical

namespace CoxeterSystem.BottSamelsonSanity

variable {S : Type*} [CommRing S] (𝒜 : ℤ → AddSubgroup S)

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

lemma heckeOperator_single_one (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single 1 a) = Finsupp.single (cs.simple i) a := by
  simp [heckeOperator, cs.not_isLeftDescent_one i, Finsupp.smul_single]

lemma isLeftDescent_simple (i : B) : cs.IsLeftDescent (cs.simple i) i :=
  cs.isLeftDescent_iff_not_isLeftDescent_mul.mpr <| by
    rw [cs.simple_mul_simple_self]; exact cs.not_isLeftDescent_one i

lemma heckeOperator_single_simple (i : B) (a : ℤ[T;T⁻¹]) :
    cs.heckeOperator i (Finsupp.single (cs.simple i) a) =
      Finsupp.single 1 a + Finsupp.single (cs.simple i) (a * (T (-1) - T 1)) := by
  simp only [heckeOperator, Finsupp.linearCombination_single, isLeftDescent_simple cs i,
    ↓reduceIte, cs.simple_mul_simple_self]
  ext w
  simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> ring_nf

/-- `H̲_s (a δ_e + c δ_s) = (v a + c) δ_e + (a + v⁻¹ c) δ_s`. -/
lemma klGenerator_apply (i : B) (a c : ℤ[T;T⁻¹]) :
    (cs.klGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single 1 a + Finsupp.single (cs.simple i) c) =
      Finsupp.single 1 (T 1 * a + c) + Finsupp.single (cs.simple i) (a + c * T (-1)) := by
  have hs := simple_ne_one cs i
  simp only [klGenerator, Subalgebra.coe_add, Subalgebra.coe_algebraMap, LinearMap.add_apply,
    Module.algebraMap_end_apply, map_add, heckeGenerator, heckeOperator_single_one,
    heckeOperator_single_simple, Finsupp.smul_single, smul_eq_mul]
  ext w
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : (1 : W) = w <;> by_cases h2 : cs.simple i = w
  · exact absurd (h1.trans h2.symm) hs.symm
  all_goals simp only [h1, h2, if_true, if_false]; ring_nf

/-- `H̲_s δ_e = v δ_e + δ_s`. -/
lemma klGenerator_single_one (i : B) :
    (cs.klGenerator i : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single 1 (T 1) + Finsupp.single (cs.simple i) 1 := by
  have e : (Finsupp.single 1 1 : W →₀ ℤ[T;T⁻¹]) =
      Finsupp.single 1 1 + Finsupp.single (cs.simple i) 0 := by simp
  rw [e, klGenerator_apply]
  simp

/-- `H(s) = H̲_s`. -/
lemma klMonomial_singleton (i : B) : cs.klMonomial [i] = cs.klGenerator i := by
  simp [klMonomial]

/-- `rk S{−r} = v^r`: one generator in degree `r` (e.g. the costalk `B(s)[e] ≅ S{−2}`, `rk = v²`).
Catalogue: rt-not-graded-rank-rk-m. -/
theorem oppositeGradedRank_singleton (r : ℤ) :
    (⟨Module.Basis.singleton Unit S, fun _ => r, fun n x => by
        simp only [Module.Basis.singleton_repr, forall_const]⟩ :
      GradedBasis Unit 𝒜 (fun n => 𝒜 (n - r))).oppositeGradedRank = T r := by
  simp [GradedBasis.oppositeGradedRank]

/-- `rk M = invert (rk′ M)`: the opposite sign convention to `rk′` (Remark 3.11).
Catalogue: rt-not-graded-rank-rk-m. -/
theorem oppositeGradedRank_eq_invert {κ N : Type*} [Fintype κ] [AddCommGroup N] [Module S N]
    {𝓝 : ℤ → AddSubgroup N} (b : GradedBasis κ 𝒜 𝓝) :
    b.oppositeGradedRank = invert b.gradedRank := by
  simp [GradedBasis.oppositeGradedRank, GradedBasis.gradedRank, map_sum]

/-- Degenerate: the zero module (empty basis) has `rk = 0`.
Catalogue: rt-not-graded-rank-rk-m. -/
theorem oppositeGradedRank_empty {N : Type*} [AddCommGroup N] [Module S N]
    {𝓝 : ℤ → AddSubgroup N} (b : GradedBasis Empty 𝒜 𝓝) : b.oppositeGradedRank = 0 := by
  simp [GradedBasis.oppositeGradedRank]

/-- Degenerate: `H(∅) = H_e`, so `a_x = δ_{x,e}`.
Catalogue: rt-def-polynomials-x. -/
theorem bottSamelsonCoeff_nil (x : W) :
    cs.bottSamelsonCoeff [] x = if x = 1 then 1 else 0 := by
  simp [bottSamelsonCoeff, standardCoeff, klMonomial, Finsupp.single_apply, eq_comm]

/-- `H(s) = H_s + v H_e`: `a_e = v`.
Catalogue: rt-def-polynomials-x. -/
theorem bottSamelsonCoeff_singleton_one (i : B) : cs.bottSamelsonCoeff [i] 1 = T 1 := by
  rw [bottSamelsonCoeff, standardCoeff, klMonomial_singleton, klGenerator_single_one]
  simp [(simple_ne_one cs i).symm]

/-- `H(s) = H_s + v H_e`: `a_s = 1`.
Catalogue: rt-def-polynomials-x. -/
theorem bottSamelsonCoeff_singleton_simple (i : B) :
    cs.bottSamelsonCoeff [i] (cs.simple i) = 1 := by
  rw [bottSamelsonCoeff, standardCoeff, klMonomial_singleton, klGenerator_single_one]
  simp [simple_ne_one cs i]

/-- `H(s, s) = (v² + 1) H_e + (v + v⁻¹) H_s`: `a_s = v + v⁻¹`, whose `v⁻¹`-coefficient is `1`,
so `a_x ∉ ℤ[v]` in general.
Catalogue: rt-def-polynomials-x. -/
theorem bottSamelsonCoeff_pair_simple (i : B) :
    cs.bottSamelsonCoeff [i, i] (cs.simple i) = T 1 + T (-1) ∧
      (cs.bottSamelsonCoeff [i, i] (cs.simple i)).coeff (-1) = 1 := by
  have e : (Finsupp.single 1 1 : W →₀ ℤ[T;T⁻¹]) =
      Finsupp.single 1 1 + Finsupp.single (cs.simple i) 0 := by simp
  have key : cs.bottSamelsonCoeff [i, i] (cs.simple i) = T 1 + T (-1) := by
    simp only [bottSamelsonCoeff, standardCoeff, klMonomial, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, Subalgebra.coe_mul, Module.End.mul_apply]
    rw [e, klGenerator_apply, klGenerator_apply]
    simp [simple_ne_one cs i]
  refine ⟨key, ?_⟩
  rw [key]
  simp [T_apply]

end CoxeterSystem.BottSamelsonSanity
