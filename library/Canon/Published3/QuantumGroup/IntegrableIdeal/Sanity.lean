/-
Tests of the left ideal of `f` that presents an integrable highest weight module.
-/
import Canon.Published3.QuantumGroup.IntegrableIdeal
import Canon.Published3.QuantumGroup.LusztigCounit
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Canon.QuantumGroup.IntegrableModule

/-!
# The left ideal of an integrable highest weight module, tested

It is the sum of the left ideals of the powers and the annihilator in `f` of the highest weight
vector of `V(λ)`; of the powers of a generator it contains those beyond the label; for the weight
zero it is the kernel of the counit.
-/

namespace Published3.IntegrableIdealSanity

open _root_.QuantumGroup

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The left ideal is the sum of the left ideals `f θ_i ^ (n i + 1)`. -/
theorem integrableIdeal_eq_iSup :
    integrableIdeal C n = ⨆ i, Ideal.span {LusztigAlgebraB.theta C i ^ (n i + 1)} := by
  rw [integrableIdeal, IntegrableModule.relations, ← Set.iUnion_singleton_eq_range]
  exact Submodule.span_iUnion _

/-- A power `θ_i ^ k` lies in the left ideal exactly when `k > n i`. -/
theorem theta_pow_mem_iff (i : I) (k : ℕ) :
    LusztigAlgebraB.theta C i ^ k ∈ integrableIdeal C n ↔ n i < k := by
  constructor
  · intro h
    by_contra hk
    exact IntegrableModule.theta_pow_smul_vector_ne_zero C n i (not_lt.mp hk)
      ((IntegrableModule.smul_vector_eq_zero_iff C n _).mpr h)
  · intro hk
    rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hk), pow_add]
    exact Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The left ideal is proper. -/
theorem integrableIdeal_ne_top : integrableIdeal C n ≠ ⊤ := fun h =>
  IntegrableModule.vector_ne_zero C n (by
    rw [← one_smul (LusztigAlgebraB C) (IntegrableModule.Carrier.vector C n)]
    exact (IntegrableModule.smul_vector_eq_zero_iff C n 1).mpr
      ((Ideal.eq_top_iff_one (integrableIdeal C n)).mp h))

/-- For a dominant weight `λ` with labels `n i = ⟨h_i, λ⟩`, the elements of `f` that kill the
highest weight vector of the integrable highest weight module `V(λ)` form the left ideal. -/
theorem smul_vector_eq_zero_iff {P : Type*} [AddCommGroup P] {C : CartanDatum I}
    (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam) {n : I → ℕ}
    (hn : ∀ i, W.coroot i lam = n i) (x : LusztigAlgebraB C) :
    x • QuantumGroup.IntegrableModule.vector W lam hlam = 0 ↔ x ∈ integrableIdeal C n := by
  obtain rfl : n = IntegrableModule.labels W lam := funext fun i => by
    rw [IntegrableModule.labels, hn, Int.toNat_natCast]
  exact IntegrableModule.smul_vector_eq_zero_iff C _ x

/-- For the weight zero the left ideal is the kernel of the counit of `f`. -/
theorem integrableIdeal_zero : integrableIdeal C 0 = RingHom.ker (lusztigCounit C) := by
  have hθ (i : I) : LusztigAlgebraB.theta C i ∈ integrableIdeal C 0 := by
    rw [← pow_one (LusztigAlgebraB.theta C i), theta_pow_mem_iff]
    exact one_pos
  have hε (i : I) : lusztigCounit C (LusztigAlgebraB.theta C i) = 0 :=
    LusztigAlgebraB.counit_theta C i
  refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
  · rintro _ ⟨i, rfl⟩
    exact (map_pow (lusztigCounit C) _ _).trans (by rw [hε, Pi.zero_apply, zero_add, pow_one])
  · have key (x : LusztigAlgebraB C) :
        x - algebraMap _ _ (lusztigCounit C x) ∈ integrableIdeal C 0 := by
      induction x using LusztigAlgebraB.induction_on with
      | h a =>
        induction a using LusztigFree.induction_word with
        | hw w =>
          rcases w.eq_nil_or_concat with rfl | ⟨w, i, rfl⟩
          · rw [LusztigFree.word_nil, map_one, map_one, map_one, sub_self]
            exact zero_mem _
          · have h : LusztigAlgebraB.mk C (LusztigFree.word (w ++ [i])) =
                LusztigAlgebraB.mk C (LusztigFree.word w) * LusztigAlgebraB.theta C i := by
              rw [LusztigFree.word_append, LusztigFree.word_cons, LusztigFree.word_nil, mul_one,
                map_mul]
              rfl
            rw [List.concat_eq_append, h, map_mul, hε, mul_zero, map_zero, sub_zero]
            exact Ideal.mul_mem_left _ _ (hθ i)
        | hadd x y hx hy =>
          rw [map_add, map_add, map_add, add_sub_add_comm]
          exact add_mem hx hy
        | hsmul a x hx =>
          rw [map_smul, map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def, ← smul_sub,
            Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ hx
    have h := key x
    rwa [(RingHom.mem_ker).mp hx, map_zero, sub_zero] at h

end Published3.IntegrableIdealSanity
