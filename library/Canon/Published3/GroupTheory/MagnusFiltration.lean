/-
The filtration of the group of formal power series in noncommuting variables by the degree.
-/
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The Magnus filtration

The invertible formal power series in noncommuting variables that begin with `1` and have no other
terms of degree less than `n` form a group.  These groups are used to study the lower central series
of a free group, which the Magnus expansion `FreeGroup.magnus` embeds in the invertible series.

## Main definition

* `Published3.magnusFiltration 𝒜 n`: the `n`-th group, in the completion of a graded algebra.
-/

noncomputable section

namespace Published3

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The `n`-th term of the **Magnus filtration**: the group of the units `1 + a` of the completion
of a graded algebra for which all terms of `a` have degree at least `n`.  For the algebra of formal
power series in noncommuting variables this is the group of the series `1 + a` with `a` of order at
least `n`.

Original citation: Magnus, Karrass, Solitar, Combinatorial Group Theory.
See more: standard notion (Chapman, Efrat, Filtrations of free groups arising from the lower central series,
arXiv:1601.08006, Section 2, after Lemma 2.1, and (2.2))
Convention: for `n = 0` this is the group of all units; stated for the completion of any graded algebra, formal power series being that of the free algebra. -/
def magnusFiltration (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜] (n : ℕ) :
    Subgroup (GradedCompletion 𝒜)ˣ where
  carrier := {u | (u : GradedCompletion 𝒜) - 1 ∈ GradedCompletion.degreeGE 𝒜 n}
  mul_mem' {u v} hu hv := by
    have h : ((u : GradedCompletion 𝒜) - 1) * v ∈ GradedCompletion.degreeGE 𝒜 (n + 0) :=
      GradedCompletion.mul_mem_degreeGE hu (by simp [GradedCompletion.degreeGE_zero])
    have e : ((u * v : (GradedCompletion 𝒜)ˣ) : GradedCompletion 𝒜) - 1 =
        ((u : GradedCompletion 𝒜) - 1) * v + ((v : GradedCompletion 𝒜) - 1) := by
      rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
    rw [Set.mem_ofPred_eq, e]
    exact Submodule.add_mem _ h hv
  one_mem' := by simp
  inv_mem' {u} hu := by
    have h : ((u : GradedCompletion 𝒜) - 1) * (u⁻¹ : (GradedCompletion 𝒜)ˣ) ∈
        GradedCompletion.degreeGE 𝒜 (n + 0) :=
      GradedCompletion.mul_mem_degreeGE hu (by simp [GradedCompletion.degreeGE_zero])
    have e : ((u⁻¹ : (GradedCompletion 𝒜)ˣ) : GradedCompletion 𝒜) - 1 =
        -(((u : GradedCompletion 𝒜) - 1) * (u⁻¹ : (GradedCompletion 𝒜)ˣ)) := by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub]
    rw [Set.mem_ofPred_eq, e]
    exact Submodule.neg_mem _ h

end Published3

end
