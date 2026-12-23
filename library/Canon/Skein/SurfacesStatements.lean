import Canon.Skein.Surfaces

namespace Canon.Skein

/-- [Frohman–Gelca, Lemma 1] For `p ≥ 3`, `0 < q < p`, `gcd(p, q) = 1`, there are integers
`u, v, w, z` with `u + w = p`, `v + z = q`, `det(u, v; w, z) = ±1`, `0 < w < p`, `0 < u < p - 1`,
and `0 < v`, `0 < z`. -/
theorem exists_diophantine_decomposition_of_coprime (p q : ℤ) (hp : 3 ≤ p) (hq0 : 0 < q)
    (hqp : q < p) (hgcd : Int.gcd p q = 1) :
    ∃ u v w z : ℤ, u + w = p ∧ v + z = q ∧ (det2 u v w z = 1 ∨ det2 u v w z = -1) ∧
      0 < w ∧ w < p ∧ 0 < u ∧ u < p - 1 ∧ 0 < v ∧ 0 < z := by
  sorry

end Canon.Skein
