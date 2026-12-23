/-
The trace of the commutator of an operator with a right inverse.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.FiniteRankTrace

/-!
# The trace of a commutator as an index

If `S T = 1`, then `S T - T S` is a projection whose kernel is the range of `T`, so its trace is the
codimension of this range.

## Main result

* `Published3.finiteRankTrace_commutator`: the trace is the codimension.
-/

namespace Published3

open LinearMap Module

/-- If `S T = 1` and the commutator of `S` and `T` has finite rank, then its trace is the
codimension of the range of `T`. -/
theorem finiteRankTrace_commutator {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {S T : End k V} (h : S * T = 1) (hfin : (S * T - T * S).HasFiniteRange) :
    (S * T - T * S).finiteRankTrace = finrank k (V ⧸ T.range) := by
  rw [h] at hfin ⊢
  have := Module.Finite.of_fg hfin
  have hT (v : V) : S (T v) = v := LinearMap.congr_fun h v
  have hker : (1 - T * S).ker = T.range := by
    ext v
    refine ⟨fun hv => ⟨S v, (sub_eq_zero.1 hv).symm⟩, ?_⟩
    rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, End.mul_apply, hT]
    exact sub_self _
  have h1 : ((1 : End k V) - T * S).restrict (fun v _ => LinearMap.mem_range_self _ v) =
      (1 : End k (1 - T * S).range) := by
    refine LinearMap.ext ?_
    rintro ⟨_, v, rfl⟩
    have h2 : S ((1 - T * S) v) = 0 := by simp [hT]
    refine Subtype.ext ?_
    change (1 - T * S) v - T (S ((1 - T * S) v)) = (1 - T * S) v
    rw [h2, map_zero, sub_zero]
  rw [← hker, finiteRankTrace, h1, trace_one, (quotKerEquivRange _).finrank_eq]

end Published3
