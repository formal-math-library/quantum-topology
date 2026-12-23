import Canon.RingTheory.Valuation.ValuedField
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Perfection

open scoped NNReal

universe u v

namespace Perfection

variable (M : Type u) [Pow M ℕ] [TopologicalSpace M] (p : ℕ)

/-- The inverse-limit topology on Fontaine's ring `R(M) = lim_{x ↦ xᵖ} M`: the topology of
`lim_n M_n` (`M_n = M`, transition maps `x ↦ xᵖ`), i.e. the subspace topology of the set of
`p`-power compatible sequences in the product `∏_{n ∈ ℕ} M`. The source takes `M = A` a topological
ring of characteristic `p`, and then `A` discrete.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.1.1, p. 68, prose.
Catalogue: nt-con-inverse-limit-topology. -/
instance instTopologicalSpace : TopologicalSpace (Perfection M p) :=
  inferInstanceAs (TopologicalSpace {f : ℕ → M // ∀ n, f (n + 1) ^ p = f n})

end Perfection

namespace PreTilt

variable {K : Type u} [Field K] (v : AddValuation K (WithTop ℝ)) {O : Type v} [CommRing O]
  [Algebra O K] (hv : v.expNeg.Integers O) (p : ℕ) [Fact p.Prime] [Fact (¬IsUnit (p : O))]

/-- Fontaine's valuation `v_R` on `R = R(O_C/pO_C)`: `v_R(x) = v(x⁽⁰⁾)`, where `x⁽⁰⁾ ∈ O_C` is
the `0`-th term of the sequence attached to `x` when `R` is described by `p`-power compatible
sequences of `O_C`, and `v_R(0) = +∞`. Here `v : C → ℝ ∪ {+∞}` is a valuation with ring of
integers `O = O_C`; the source takes `v = v_p` normalized by `v(p) = 1`. It is `-log` of
Mathlib's `PreTilt.val` for `e^{-v}`, so `v_R(x) = pⁿ · v(x̂_n)` for any `n` with `x_n ≠ 0` and
`x̂_n ∈ O` lifting `x_n ∈ O/p`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §4.1.2, p. 69, prose.
Catalogue: nt-def-valuation-on-the-tilt-induced-by-the-0-th-coordinate. -/
noncomputable def addVal : AddValuation (PreTilt O p) (WithTop ℝ) :=
  let w : Valuation (PreTilt O p) ℝ≥0 := PreTilt.val K v.expNeg O hv p
  AddValuation.of (fun x => if w x = 0 then ⊤ else ((-Real.log (w x) : ℝ) : WithTop ℝ))
    (by simp only [map_zero, ↓reduceIte])
    (by simp only [map_one, one_ne_zero, ↓reduceIte, NNReal.coe_one, Real.log_one, neg_zero,
      WithTop.coe_zero])
    (fun x y => by
      have hg : Antitone fun a : ℝ≥0 =>
          if a = 0 then (⊤ : WithTop ℝ) else ((-Real.log a : ℝ) : WithTop ℝ) := by
        intro a b hab
        by_cases hb : b = 0
        · have ha : a = 0 := le_antisymm (hb ▸ hab) zero_le
          simp only [hb, ↓reduceIte, ha, Std.le_refl]
        by_cases ha : a = 0
        · simp only [WithTop.LinearOrderedAddCommGroup.coe_neg, ha, ↓reduceIte, le_top]
        simp only [if_neg ha, if_neg hb, WithTop.coe_le_coe, neg_le_neg_iff]
        exact Real.log_le_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)) (NNReal.coe_le_coe.2 hab)
      exact hg.map_max.symm.trans_le (hg (w.map_add x y)))
    (fun x y => by
      simp only [map_mul]
      by_cases hx : w x = 0
      · simp only [hx, zero_mul, ↓reduceIte, WithTop.LinearOrderedAddCommGroup.coe_neg, top_add]
      by_cases hy : w y = 0
      · simp only [hy, mul_zero, ↓reduceIte, WithTop.LinearOrderedAddCommGroup.coe_neg, add_top]
      rw [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, NNReal.coe_mul,
        Real.log_mul (NNReal.coe_ne_zero.2 hx) (NNReal.coe_ne_zero.2 hy), neg_add,
        WithTop.coe_add])

end PreTilt
