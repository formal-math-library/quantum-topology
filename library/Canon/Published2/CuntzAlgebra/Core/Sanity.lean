import Canon.Published2.CuntzAlgebra.Core
import Canon.Published2.CuntzAlgebra.Gauge.Sanity
import Canon.Published2.CuntzEndomorphism

/-!
# Tests for the core of the Cuntz algebra
-/

namespace Published2.CuntzCoreSanity

open CuntzAlgebra

universe u

variable {ι : Type u} [Fintype ι]

private theorem mem_core {w : ι → ℝ} {x : CuntzAlgebra ι} :
    x ∈ core w ↔ ∀ t, gaugeAction w t x = x := by
  simp [core, StarSubalgebra.mem_iInf]

/-- Link. The core is the spectral subspace of degree zero. -/
theorem mem_core_iff {w : ι → ℝ} {x : CuntzAlgebra ι} : x ∈ core w ↔ x ∈ spectralSubspace w 0 := by
  rw [mem_core]
  refine forall_congr' fun t => ?_
  rw [mul_zero, Circle.exp_zero, Circle.coe_one, one_smul]

/-- Property. The core is the closure of the span of the monomials of degree zero. -/
theorem coe_core (w : ι → ℝ) : (core w : Set (CuntzAlgebra ι)) = closure (monomialSpan ℂ gen w 0) :=
  (Set.ext fun _ => mem_core_iff).trans (closure_monomialSpan w 0).symm

/-- Example and non-example. The generator `s i` is in the core only if its weight is zero. -/
theorem gen_mem_core_iff (w : ι → ℝ) (i : ι) : gen i ∈ core w ↔ w i = 0 :=
  mem_core_iff.trans ((CuntzGaugeSanity.gen_mem_iff w 0 i).trans eq_comm)

/-- Example. For weights that are all one the core has the products `s μ * star (s ν)` for two words
`μ` and `ν` of equal length. -/
theorem monomial_mem_core (μ ν : List ι) (h : μ.length = ν.length) :
    (μ.map gen).prod * star (ν.map gen).prod ∈ core fun _ : ι => 1 := by
  rw [mem_core_iff]
  refine monomialSpan_le_spectralSubspace _ _ (Submodule.subset_span ⟨μ, ν, ?_, rfl⟩)
  simp [h]

/-- Property. The canonical endomorphism maps the core into itself. -/
theorem endomorphism_mem_core {w : ι → ℝ} {x : CuntzAlgebra ι} (hx : x ∈ core w) :
    isCuntzFamily_gen.endomorphism ℂ x ∈ core w := by
  rw [mem_core_iff] at hx ⊢
  refine Submodule.sum_mem _ fun i _ => ?_
  simpa using mul_mem_spectralSubspace (mul_mem_spectralSubspace (gen_mem_spectralSubspace w i) hx)
    (star_mem_spectralSubspace (gen_mem_spectralSubspace w i))

end Published2.CuntzCoreSanity
