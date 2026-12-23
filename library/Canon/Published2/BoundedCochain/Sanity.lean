/-
Tests for the bounded cochains of a pair of spaces.
-/
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularSet.Basic
import Canon.Published2.BoundedCochain

/-!
# Tests for bounded cochains

They form a complex, they can be pulled back, and their value on a chain is bounded by the `ℓ¹`-norm
of the chain.  On the line, modulo the half-line of the negative numbers, the step function is a
bounded cochain and the positive part of a number is not.
-/

namespace Published2.BoundedCochain.Sanity

open AlgebraicTopology CategoryTheory Simplicial

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {n : ℕ}

/-- The coboundary of a bounded cochain is bounded. -/
theorem singularCoboundary_mem {φ : singularCochain X ℝ n} (h : φ ∈ cochains X S n) :
    singularCoboundary ℝ X ℝ n φ ∈ cochains X S (n + 1) := by
  obtain ⟨h, c, hc⟩ := h
  refine ⟨singularCoboundary_mem_relativeCochains_of_mem h, (n + 2) * c, fun σ => ?_⟩
  rw [singularCoboundary_apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => c)
    fun i _ => ?_).trans_eq (by simp))
  rw [abs_zsmul]
  simpa using hc _

/-- The pull-back of a bounded cochain along a map of pairs is bounded. -/
theorem singularCochainMap_mem {T : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f S T)
    {φ : singularCochain Y ℝ n} (h : φ ∈ cochains Y T n) :
    singularCochainMap ℝ ℝ n f φ ∈ cochains X S n := by
  obtain ⟨h, c, hc⟩ := h
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, c, fun σ => hc _⟩
  exact mem_relativeCochains_iff_forall.1 h _ fun s => hf (hσ s)

/-- The value of a bounded cochain on a real chain is at most a constant times the `ℓ¹`-norm. -/
theorem abs_linearCombination_le {φ : singularCochain X ℝ n} (h : φ ∈ cochains X S n) :
    ∃ c, ∀ z : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℝ,
      |Finsupp.linearCombination ℝ φ z| ≤ c * z.sum fun _ r => |r| := by
  obtain ⟨-, c, hc⟩ := h
  refine ⟨c, fun z => ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hc σ) (abs_nonneg _)

/-- The `0`-cochain of a function is bounded relative to `S` if the function is bounded and zero on
`S`. -/
theorem zeroCochain_mem_iff (f : X → ℝ) :
    (fun σ => f (TopCat.toSSetObj₀Equiv (X := TopCat.of X) σ)) ∈ cochains X S 0 ↔
      (∀ x ∈ S, f x = 0) ∧ ∃ c, ∀ x, |f x| ≤ c := by
  constructor
  · rintro ⟨h, c, hc⟩
    exact ⟨fun x hx => mem_relativeCochains_iff_forall.1 h (SingularSimplex.vertexAt x) fun _ => hx,
      c, fun x => hc (SingularSimplex.vertexAt x)⟩
  · rintro ⟨h, c, hc⟩
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, c, fun σ => hc _⟩
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    exact h x (hσ (stdSimplex.vertex 0))

/-- On the line, modulo the negative numbers, the step function is a bounded cochain; the constant
function one and the positive part of a number are not. -/
theorem step_mem :
    (fun σ => if TopCat.toSSetObj₀Equiv (X := TopCat.of ℝ) σ < (0 : ℝ) then 0 else 1) ∈
        cochains ℝ {x | x < 0} 0 ∧
      (fun _ => 1) ∉ cochains ℝ {x | x < 0} 0 ∧
      (fun σ => max (TopCat.toSSetObj₀Equiv (X := TopCat.of ℝ) σ) (0 : ℝ)) ∉
        cochains ℝ {x | x < 0} 0 := by
  have h1 := zeroCochain_mem_iff (S := {x | x < (0 : ℝ)}) fun x => if x < 0 then 0 else 1
  have h2 := zeroCochain_mem_iff (S := {x | x < (0 : ℝ)}) fun _ => 1
  have h3 := zeroCochain_mem_iff (S := {x | x < (0 : ℝ)}) fun x => max x 0
  refine ⟨h1.2 ⟨fun x hx => if_pos hx, 1, fun x => ?_⟩, fun h => ?_, fun h => ?_⟩
  · split_ifs <;> simp
  · exact one_ne_zero ((h2.1 h).1 (-1) (by simp))
  · obtain ⟨-, c, hc⟩ := h3.1 h
    have h := (le_max_left _ _).trans ((le_abs_self _).trans (hc (|c| + 1)))
    linarith [le_abs_self c]

end Published2.BoundedCochain.Sanity
