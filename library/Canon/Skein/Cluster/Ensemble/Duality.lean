import Canon.Skein.Cluster.Ensemble.ModularGroup

/-!
# Duals of feeds with integer multipliers

* `ClusterAlgebra.Feed.chiralDual`: the exchange matrix negated.
* `ClusterAlgebra.Feed.integralLanglandsDual`: the exchange matrix transposed and negated, with the
  reciprocal multipliers rescaled to integers.
-/

noncomputable section

open AlgebraicGeometry

namespace ClusterAlgebra.Feed

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The chiral dual of a feed `(I, ε, d)`: the feed `(I, -ε, d)` on the same index set with the
exchange matrix negated and the same multipliers. -/
def chiralDual (i : Feed I) : Feed I where
  ε := -i.ε
  d := i.d
  d_pos := i.d_pos
  skew a b := by simp only [Matrix.neg_apply, neg_mul, i.skew a b]

/-- The Langlands dual of a feed with integer multipliers, rescaled so that its multipliers are
again integers: the exchange matrix is the negative transpose `-εᵀ` and the multiplier at `a` is
`D / d a` for the least common multiple `D` of all `d a`. The Langlands dual with the reciprocal
multipliers `1 / d a` is `Cluster.RationalFeed.langlandsDual`; this feed is obtained from it by
multiplying the multipliers by `D`. -/
def integralLanglandsDual (i : Feed I) : Feed I where
  ε := -i.ε.transpose
  d a := Finset.univ.lcm i.d / i.d a
  d_pos a := by
    refine Int.ediv_pos_of_pos_of_dvd (lt_of_le_of_ne
      (Int.nonneg_of_normalize_eq_self Finset.normalize_lcm) fun h => ?_) (i.d_pos a).le
      (Finset.dvd_lcm (Finset.mem_univ a))
    obtain ⟨b, -, hb⟩ := Finset.lcm_eq_zero_iff.1 h.symm
    exact (i.d_pos b).ne' hb
  skew a b := by
    obtain ⟨u, hu⟩ := Finset.dvd_lcm (f := i.d) (Finset.mem_univ a)
    obtain ⟨v, hv⟩ := Finset.dvd_lcm (f := i.d) (Finset.mem_univ b)
    have ha := (i.d_pos a).ne'
    have hb := (i.d_pos b).ne'
    have e1 : Finset.univ.lcm i.d / i.d a = u := by rw [hu, Int.mul_ediv_cancel_left u ha]
    have e2 : Finset.univ.lcm i.d / i.d b = v := by rw [hv, Int.mul_ediv_cancel_left v hb]
    simp only [Matrix.neg_apply, Matrix.transpose_apply, e1, e2]
    refine mul_left_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination (i.ε b a * i.d b) * hu + (i.ε a b * i.d a) * hv -
      Finset.univ.lcm i.d * i.skew a b

end ClusterAlgebra.Feed
