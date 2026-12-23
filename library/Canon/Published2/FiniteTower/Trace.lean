import Canon.Lemmas.Links2.FiniteTower.Union
import Canon.Lemmas.Links2.GNS.FiniteDimensional
import Canon.Published2.GNS

/-!
# The trace on the union of a tower of finite-dimensional C*-algebras

The coherent traces of a tower of finite-dimensional C*-algebras are the restrictions of one trace
on the union of the algebras.

## Main definition

* `Published2.FiniteTower.unionTrace T`: the trace on the union.
-/

namespace Published2.FiniteTower

open scoped ComplexOrder

variable (T : FiniteTower)

private theorem nonneg (x : T.Union) : 0 ≤ liftLinear T.tr T.tr_incl (star x * x) := by
  obtain ⟨n, a, rfl⟩ := exists_toUnion x
  rw [← map_star, ← map_mul, liftLinear_toUnion]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact ((T.isFaithfulTracialState n).2.2.2 a ha).le

/-- The **trace on the union** of a tower of finite-dimensional C*-algebras `A n`: the tracial state
of the `*`-algebra `⋃ n, A n` whose restriction to each `A n` is the trace given there.

See more: jones-morrison-snyder-index-5 p.9
See more: chen-standard-lambda-lattices p.76 -/
noncomputable def unionTrace : TracialState T.Union where
  toLinearMap := liftLinear T.tr T.tr_incl
  nonneg := T.nonneg
  bounded x := by
    obtain ⟨n, a, rfl⟩ := exists_toUnion x
    obtain ⟨-, -, hs, hp⟩ := T.isFaithfulTracialState n
    obtain ⟨c, d, h⟩ := FiniteDimensionalStarAlgebra.exists_add_eq_smul_one hs hp a
    refine ⟨c, fun y => ?_⟩
    have h := congrArg (T.toUnion n) h
    rw [map_add, map_mul, map_mul, map_star, map_star, map_smul, map_one, ← eq_sub_iff_add_eq] at h
    have hd := T.nonneg (T.toUnion n d * y)
    rw [star_mul, mul_assoc, ← mul_assoc (star _) _ y] at hd ⊢
    rw [h, sub_mul, mul_sub, map_sub, smul_one_mul, mul_smul_comm, map_smul, smul_eq_mul]
    exact sub_le_self _ hd
  map_one := by
    rw [← map_one (T.toUnion 0), liftLinear_toUnion]
    exact (T.isFaithfulTracialState 0).1
  map_mul_comm x y := by
    obtain ⟨n, a, b, rfl, rfl⟩ := exists_toUnion₂ x y
    rw [← map_mul, ← map_mul, liftLinear_toUnion, liftLinear_toUnion]
    exact (T.isFaithfulTracialState n).2.1 a b

end Published2.FiniteTower
