/-
Tests for the Magnus filtration.
-/
import Canon.Published3.GroupTheory.MagnusFiltration
import Canon.GroupTheory.MagnusExpansion
import Mathlib.GroupTheory.Nilpotent

/-!
# Tests for the Magnus filtration

* The filtration begins with all units, decreases, and has only `1` in its intersection.
* Commutators of the terms `m` and `n` lie in the term `m + n`, so the Magnus expansion sends the
  lower central series of a free group into the filtration.
* The unit `1 + a` with `a` of degree one lies in the first term, and in the second for `a = 0`
  alone.
-/

namespace Published3.MagnusFiltrationSanity

open scoped commutatorElement

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [SetLike.GradedMonoid 𝒜]

/-- Property: the term of index `0` is the group of all units. -/
theorem magnusFiltration_zero : magnusFiltration 𝒜 0 = ⊤ :=
  eq_top_iff.2 fun u _ => by
    change (u : GradedCompletion 𝒜) - 1 ∈ GradedCompletion.degreeGE 𝒜 0
    rw [GradedCompletion.degreeGE_zero]
    trivial

/-- Property: the filtration decreases. -/
theorem magnusFiltration_antitone : Antitone (magnusFiltration 𝒜) := fun _ _ h _ hu =>
  GradedCompletion.degreeGE_antitone 𝒜 h hu

/-- Property: only `1` lies in all terms. -/
theorem iInf_magnusFiltration : ⨅ n, magnusFiltration 𝒜 n = ⊥ := by
  refine eq_bot_iff.2 fun u hu => ?_
  have h : (u : GradedCompletion 𝒜) - 1 ∈ ⨅ n, GradedCompletion.degreeGE 𝒜 n :=
    Submodule.mem_iInf _ |>.2 fun n => Subgroup.mem_iInf.1 hu n
  rw [GradedCompletion.iInf_degreeGE, Submodule.mem_bot, sub_eq_zero] at h
  exact Subgroup.mem_bot.2 (Units.ext h)

/-- Property: the commutators of the terms `m` and `n` lie in the term `m + n`. -/
theorem commutator_magnusFiltration_le (m n : ℕ) :
    ⁅magnusFiltration 𝒜 m, magnusFiltration 𝒜 n⁆ ≤ magnusFiltration 𝒜 (m + n) := by
  refine Subgroup.commutator_le.2 fun u hu v hv => ?_
  have h1 := GradedCompletion.mul_mem_degreeGE hu hv
  have h2 := GradedCompletion.mul_mem_degreeGE hv hu
  rw [add_comm] at h2
  have h3 : (((u : GradedCompletion 𝒜) - 1) * ((v : GradedCompletion 𝒜) - 1) -
      ((v : GradedCompletion 𝒜) - 1) * ((u : GradedCompletion 𝒜) - 1)) *
        ((v * u)⁻¹ : (GradedCompletion 𝒜)ˣ) ∈ GradedCompletion.degreeGE 𝒜 (m + n + 0) :=
    GradedCompletion.mul_mem_degreeGE (Submodule.sub_mem _ h1 h2)
      (by simp [GradedCompletion.degreeGE_zero])
  have e : ((⁅u, v⁆ : (GradedCompletion 𝒜)ˣ) : GradedCompletion 𝒜) - 1 =
      (((u : GradedCompletion 𝒜) - 1) * ((v : GradedCompletion 𝒜) - 1) -
        ((v : GradedCompletion 𝒜) - 1) * ((u : GradedCompletion 𝒜) - 1)) *
          ((v * u)⁻¹ : (GradedCompletion 𝒜)ˣ) := by
    have e1 : ((u : GradedCompletion 𝒜) - 1) * ((v : GradedCompletion 𝒜) - 1) -
        ((v : GradedCompletion 𝒜) - 1) * ((u : GradedCompletion 𝒜) - 1) =
          (u * v : (GradedCompletion 𝒜)ˣ) - (v * u : (GradedCompletion 𝒜)ˣ) := by
      simp only [Units.val_mul, sub_mul, mul_sub, one_mul, mul_one]
      abel
    rw [e1, sub_mul, Units.mul_inv, ← Units.val_mul, mul_inv_rev, commutatorElement_def, mul_assoc]
  change ((⁅u, v⁆ : (GradedCompletion 𝒜)ˣ) : GradedCompletion 𝒜) - 1 ∈
    GradedCompletion.degreeGE 𝒜 (m + n)
  rw [e]
  exact h3

/-- Value: the unit `1 + a` with `a` of degree one lies in the first term, and in the second for
`a = 0` alone. -/
theorem onePlus_mem (a : A) (ha : a ∈ 𝒜 1) :
    GradedCompletion.onePlus 𝒜 a ha ∈ magnusFiltration 𝒜 1 ∧
      (GradedCompletion.onePlus 𝒜 a ha ∈ magnusFiltration 𝒜 2 ↔ a = 0) := by
  have h : ∀ d, GradedCompletion.component 𝒜 d
      ((GradedCompletion.onePlus 𝒜 a ha : GradedCompletion 𝒜) - 1) = if d = 1 then a else 0 :=
    fun d => by
      rw [map_sub, GradedCompletion.component_apply, GradedCompletion.component_apply]
      simp [GradedCompletion.onePlus, PowerSeries.coeff_monomial]
  have h1 : ∀ n, GradedCompletion.onePlus 𝒜 a ha ∈ magnusFiltration 𝒜 n ↔
      ∀ d < n, (if d = 1 then a else 0) = 0 := fun n => by
    simp only [← h]
    exact GradedCompletion.mem_degreeGE
  refine ⟨(h1 1).2 fun d hd => if_neg (by omega), (h1 2).trans ⟨fun H => ?_, fun H d _ => ?_⟩⟩
  · simpa using H 1 (by omega)
  · rw [H, ite_self]

/-- Property: the Magnus expansion sends the lower central series of a free group into the
filtration. -/
theorem lowerCentralSeries_le_comap_magnus (R X : Type*) [CommRing R] (n : ℕ) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n ≤
      (magnusFiltration (FreeAlgebra.gradedPart R X) (n + 1)).comap (FreeGroup.magnus R X) := by
  have h1 : (⊤ : Subgroup (FreeGroup X)) ≤
      (magnusFiltration (FreeAlgebra.gradedPart R X) 1).comap (FreeGroup.magnus R X) := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, FreeGroup.magnus, FreeGroup.lift_apply_of]
    exact (onePlus_mem _ _ _).1
  induction n with
  | zero => exact h1
  | succ n ih =>
    refine Subgroup.commutator_le.2 fun x hx y hy => ?_
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact commutator_magnusFiltration_le _ _ _ (Subgroup.commutator_mem_commutator (ih hx) (h1 hy))

/-- Value: the series `1 + X` in one variable lies in the first term and not in the second. -/
theorem magnus_of_mem :
    FreeGroup.magnus ℤ Unit (FreeGroup.of ()) ∈ magnusFiltration (FreeAlgebra.gradedPart ℤ Unit) 1 ∧
      FreeGroup.magnus ℤ Unit (FreeGroup.of ()) ∉
        magnusFiltration (FreeAlgebra.gradedPart ℤ Unit) 2 := by
  rw [FreeGroup.magnus, FreeGroup.lift_apply_of]
  exact ⟨(onePlus_mem _ _ _).1, fun h => FreeAlgebra.ι_ne_zero () ((onePlus_mem _ _ _).2.1 h)⟩

end Published3.MagnusFiltrationSanity
