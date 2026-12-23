import Canon.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.MarkovConstant

/-!
# The renormalised Jones projections

Let `T`, `e`, `tr` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, and let `δ` be the positive square root of the index `[M : N]`. The renormalised Jones
projections are the elements `δ • e i` of the tower. They are no longer idempotent, but the
relations between them have no other constant than `δ`.

## Main definitions

* `Subfactor.jonesDelta N M`: the square root of the Jones index of `N` in `M`.
* `Subfactor.renormalizedProjection h i`: the element `δ • e i` of the level `T (i + 1)` of the
  Jones tower `h`.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The nonnegative square root of the Jones index of `N` in `M`, as a real number. -/
noncomputable def jonesDelta (N M : VonNeumannAlgebra H) : ℝ :=
  Real.sqrt (VonNeumannAlgebra.jonesIndex N M).toReal

/-- The renormalised Jones projection of index `i` in a Jones tower `T`, `e`, `tr` of `N ⊆ M`:
the multiple `δ • e i` of the Jones projection `e i`, as an element of the level `T (i + 1)`,
where `δ = jonesDelta N M` is the square root of the index of `N` in `M`.

See more: jones-planar-algebras-i p.82
See more: jones-planar-algebras-i p.82
Convention: the level `T (i + 1)` is Jones's `M_i`, and `[M : N]` is `τ⁻¹` for `τ = tr (e 1)`, so `δ` is the positive number with `δ² τ = 1`; at `i = 0`, where the source has no projection, the value is `0`. -/
noncomputable def renormalizedProjection (h : IsJonesTower N M T e tr) (i : ℕ) : T (i + 1) :=
  ⟨(jonesDelta N M : ℂ) • e i, (T (i + 1)).smul_mem (h.isAlgebraic.e_mem_succ i) _⟩

end Subfactor
