import Canon.Lemmas.Links2.CuntzAlgebra.Nontrivial
import Canon.Published2.Haagerup.IzumiSystem
import Canon.Published2.KMSState.Sanity

/-!
# Tests for the Izumi system of the Haagerup subfactor

* The isometries generate the algebra freely: for every Cuntz family in a C*-algebra there is exactly one
  `*`-homomorphism that sends them to its members.
* The values of `ρ` at the generators on the range of `s`.
* For the gauge action with the weights `2` at `s` and `1` at the `t g` there is exactly one KMS state at the
  inverse temperature `log d`; its von Neumann algebra contains the Haagerup subfactor.
-/

namespace Published2.Haagerup.IzumiSystemSanity

open CuntzAlgebra

/-- The isometries generate the algebra freely. -/
theorem existsUnique_hom {𝔅 : Type*} [CStarAlgebra 𝔅] {v : Option (ZMod 3) → 𝔅} (hv : IsCuntzFamily v) :
    ∃! φ : CuntzAlgebra (Option (ZMod 3)) →⋆ₐ[ℂ] 𝔅,
      φ izumiSystem.s = v none ∧ ∀ g, φ (izumiSystem.t g) = v (some g) :=
  ⟨lift hv, ⟨lift_gen hv none, fun g => lift_gen hv (some g)⟩, fun φ hφ => hom_ext fun i =>
    (by cases i; exacts [hφ.1, hφ.2 _] : φ (gen i) = v i).trans (lift_gen hv i).symm⟩

/-- The values of the endomorphism at the generators, on the range of `s`. -/
theorem rho_gen_mul_s (g : ZMod 3) :
    izumiSystem.rho (gen (some g)) * izumiSystem.s = izumiSystem.t (-g) * izumiSystem.s := by
  refine Eq.trans (congrArg (· * _) (lift_gen ?_ (some g))) (Izumi.rho_t_mul_s isCuntzFamily_gen g)
  exact Izumi.isCuntzFamily_rhoFamily isCuntzFamily_gen isSolution_structureConstant

/-- The KMS state with which one passes to a von Neumann algebra. -/
theorem existsUnique_isKMSState : ∃! φ, IsKMSState (gaugeAction fun i : Option (ZMod 3) => i.elim 2 fun _ => 1)
    (Real.log (Izumi.dim (ZMod 3))) φ := by
  have h0 := Izumi.dim_pos (ZMod 3)
  have h1 := Izumi.dim_sq (ZMod 3)
  have h2 : Real.exp (-(Real.log (Izumi.dim (ZMod 3)) * 1)) = (Izumi.dim (ZMod 3))⁻¹ := by
    rw [mul_one, Real.exp_neg, Real.exp_log h0]
  have h3 : Real.exp (-(Real.log (Izumi.dim (ZMod 3)) * 2)) = (Izumi.dim (ZMod 3))⁻¹ ^ 2 := by
    rw [← h2, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (KMSStateSanity.existsUnique_isKMSState_iff _ _).2 ?_
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, h2, h3, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  linear_combination -h1

end Published2.Haagerup.IzumiSystemSanity
