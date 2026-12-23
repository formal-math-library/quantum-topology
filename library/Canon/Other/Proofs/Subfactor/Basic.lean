import Canon.Other.Proofs.Subfactor.FiniteVonNeumann

/-!
# Subfactors

A subfactor of a II₁ factor is a unital ⋆-subalgebra which is itself a II₁ factor for the
inherited C⋆-norm and trace.

## Main definitions

* `Canon.IsVonNeumannSubalgebra S`: the unit ball of `S` is complete for the metric of the trace.
* `Canon.Subfactor M`: the II₁ subfactors of `M`.
* `Canon.Subfactor.relativeCommutant N`: the algebra `N′ ∩ M`.
-/

open scoped ComplexOrder
open Filter Topology

universe u

namespace Canon

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- A unital ⋆-subalgebra is a von Neumann subalgebra if its closed unit ball is complete for the
metric of the trace of the ambient algebra.
-/
def IsVonNeumannSubalgebra (S : StarSubalgebra ℂ M) : Prop :=
  ∀ x : ℕ → M, (∀ n, x n ∈ S ∧ ‖x n‖ ≤ 1) →
    (∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      (tr (star (x m - x n) * (x m - x n))).re < ε) →
    ∃ a ∈ S, ‖a‖ ≤ 1 ∧ Tendsto (fun n => (tr (star (x n - a) * (x n - a))).re) atTop (𝓝 0)

theorem IsVonNeumannSubalgebra.isClosed {S : StarSubalgebra ℂ M}
    (hS : IsVonNeumannSubalgebra S) : IsClosed (S : Set M) := by
  refine IsSeqClosed.isClosed fun x a hx ha => ?_
  obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto x ha).exists_pos_norm_le
  obtain ⟨hr0, hr⟩ := hr
  let c : ℂ := (r⁻¹ : ℝ)
  have hy : Tendsto (fun n => c • x n) atTop (𝓝 (c • a)) := ha.const_smul c
  have hball : ∀ n, c • x n ∈ S ∧ ‖c • x n‖ ≤ 1 := fun n => by
    refine ⟨S.smul_mem (hx n) c, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0),
      inv_mul_le_one₀ hr0]
    exact hr _ ⟨n, rfl⟩
  have hcauchy : ∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      (tr (star (c • x m - c • x n) * (c • x m - c • x n))).re < ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.2 hε)
    refine ⟨K, fun m hm n hn => (tr_star_mul_self_re_le _).trans_lt ?_⟩
    have h := hK m hm n hn
    rw [dist_eq_norm] at h
    calc ‖c • x m - c • x n‖ ^ 2 < Real.sqrt ε ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt hε.le
  obtain ⟨b, hbS, -, hb⟩ := hS _ hball hcauchy
  have key : c • a = b := by
    refine sub_eq_zero.1 (eq_zero_of_trace_star_mul_self_re_le_zero ?_)
    have hn : Tendsto (fun n => ‖c • a - c • x n‖ ^ 2) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := c • a)).sub hy).norm.pow 2)
    have hlim : Tendsto (fun n => 2 * ‖c • a - c • x n‖ ^ 2 +
        2 * (tr (star (c • x n - b) * (c • x n - b))).re) atTop (𝓝 0) := by
      simpa using (hn.const_mul 2).add (hb.const_mul 2)
    refine ge_of_tendsto' hlim fun n => ?_
    have h1 := tr_star_mul_self_re_add_le (c • a - c • x n) (c • x n - b)
    have h2 := tr_star_mul_self_re_le (c • a - c • x n)
    rw [sub_add_sub_cancel] at h1
    linarith
  have : a = (r : ℂ) • b := by
    rw [← key, smul_smul]; simp [c, hr0.ne']
  rw [this]
  exact S.smul_mem hbS _

/-- A subfactor of a II₁ factor `M`: a unital ⋆-subalgebra which is a II₁ factor with the inherited
structure, that is, a von Neumann subalgebra with trivial centre and of infinite dimension.
-/
structure Subfactor (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
    extends StarSubalgebra ℂ M where
  /-- A subfactor is a von Neumann subalgebra. -/
  isVonNeumannSubalgebra : IsVonNeumannSubalgebra toStarSubalgebra
  /-- Only scalars commute with all of the subfactor and lie in it. -/
  center_eq' : Set.center toStarSubalgebra = Set.range (algebraMap ℂ toStarSubalgebra)
  /-- A subfactor is infinite dimensional over `ℂ`. -/
  not_finiteDimensional' : ¬ FiniteDimensional ℂ toStarSubalgebra

namespace Subfactor

variable [IIOneFactor M]

instance : SetLike (Subfactor M) M where
  coe N := N.toStarSubalgebra
  coe_injective N N' h := by cases N; cases N'; simp_all

instance : SubringClass (Subfactor M) M where
  add_mem {N} := N.toStarSubalgebra.add_mem
  mul_mem {N} := N.toStarSubalgebra.mul_mem
  zero_mem N := N.toStarSubalgebra.zero_mem
  one_mem N := N.toStarSubalgebra.one_mem
  neg_mem {N} _ h := neg_mem (s := N.toStarSubalgebra) h

instance : SMulMemClass (Subfactor M) ℂ M where
  smul_mem {N} c _ h := N.toStarSubalgebra.smul_mem h c

instance : StarMemClass (Subfactor M) M where
  star_mem {N} _ h := star_mem (s := N.toStarSubalgebra) h

instance isClosed (N : Subfactor M) : IsClosed (N : Set M) :=
  N.isVonNeumannSubalgebra.isClosed

/-- A subfactor is itself a finite von Neumann algebra, for the restricted trace and the
inherited norm.
-/
noncomputable instance instFiniteVonNeumannAlgebra (N : Subfactor M) :
    FiniteVonNeumannAlgebra N where
  tr := (tr (M := M)).comp (N.toStarSubalgebra.toSubalgebra.val.toLinearMap)
  tr_mul_comm a b := tr_mul_comm (a : M) (b : M)
  tr_one := tr_one (M := M)
  tr_star_mul_self_pos a ha := tr_star_mul_self_pos (a : M) fun h => ha (Subtype.ext h)
  complete_unitBall x hx hc := by
    obtain ⟨a, ha, ha', hlim⟩ :=
      N.isVonNeumannSubalgebra (fun n => (x n : M)) (fun n => ⟨(x n).2, hx n⟩) hc
    exact ⟨⟨a, ha⟩, ha', hlim⟩

/-- A subfactor is itself a II₁ factor. -/
instance instIIOneFactor (N : Subfactor M) : IIOneFactor N where
  center_eq := N.center_eq'
  not_finiteDimensional := N.not_finiteDimensional'

/-- The relative commutant `N′ ∩ M` of a subfactor: the elements of `M` commuting with all of `N`.
-/
def relativeCommutant (N : Subfactor M) : StarSubalgebra ℂ M :=
  StarSubalgebra.centralizer ℂ (N : Set M)

end Subfactor

end Canon
